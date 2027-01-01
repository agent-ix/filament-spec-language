// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-189 to FR-193 (TC-624, TC-625, TC-627, TC-628, TC-640): EN-4's
//! `check_statistical` over ADR-024 §7's models (see [`crate::prob_world`]):
//! FR-188's behaviours drawn from the subject, each read by the layer-5
//! evaluator.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Condvar, Mutex};
use std::{collections::HashMap, thread::ThreadId};

use crate::route::TestRoot;
use filament_checked::key::DeclarationKey;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_exact::{Cancel, Integer, Rational, StorageBox, Value};
use filament_semantic_value::catalog::UndefinedReason;
use filament_semantic_value::selection::DefinitionRef;
use fsl_analyze::statistical::{
    check_sampled, check_statistical, witness_reader, witness_reader_with_timed_sampling,
    BehaviourSampler, Drawn, QuantileComparison, RegenerationWalk, Sample, SampleHalt,
    SampledRequest, StatisticalClaim, StatisticalRequest, TestSubject, WalkStep,
    DEFAULT_MAX_WITNESSES,
};
use fsl_engine_statistical::statistical::Numbers;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::TransitionId;
use fsl_eval::simulation::model::{ExpansionLimits, TimedSystem};
use fsl_eval::simulation::{Draw, DrawValue, SampleEnd, SampledDisagreement};
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use fsl_replay::settle::{settle_statistical, settle_statistical_refusal};
use fsl_replay::statistical::SubjectLimits;
use fsl_replay::statistical::{
    replay_sampled_witness, Decision, MeasureValue, SampledParity, SampledWitnessReplay,
    StatisticalConfidence, StatisticalLimit, StatisticalLimits, StatisticalMethod,
    StatisticalOutcome, StatisticalRefusal, StatisticalStop, StatisticalUnsupported,
    StatisticalVerdict, WitnessReplay, WitnessValue,
};
use fsl_replay::SymmetryRefusal;
use fsl_replay::{ClaimPredicate, TerminalValue, UndefinedLocus};
use fsl_replay::{
    IncompleteCause, ModelCheckLimit, StatisticalRequestRefusal, UnavailabilityCause,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_route::reductions::SymmetryDeclaration;
use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{analyze as analyze_source, request_over, Workspace};
use crate::prob_world::{self, World};
use crate::statistical_witness_support::{copy_provenance, copy_witness, copy_witness_with_system};

fn cancellation_record() -> StopRecord {
    StopRecord {
        cause: StopCause::Cancelled,
        setting: None,
        bound: None,
        needed: None,
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    }
}

fn candidate_limit_record(bound: u64) -> StopRecord {
    StopRecord {
        cause: StopCause::SearchLimit,
        setting: Some(ModelCheckLimit::MaxCandidates.setting()),
        bound: Some(bound),
        needed: None,
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    }
}

fn cancellation_stop() -> StatisticalStop {
    StatisticalStop::Stopped(cancellation_record())
}

fn assert_incomplete_terminal_fields(actual: &TerminalValue, expected: &TerminalValue) {
    match (actual.incomplete_cause(), expected.incomplete_cause()) {
        (
            Some(IncompleteCause::Stopped { stop: actual }),
            Some(IncompleteCause::Stopped { stop: expected }),
        ) => {
            assert_eq!(actual.setting, expected.setting);
            assert_eq!(actual.bound, expected.bound);
            assert_eq!(actual.needed, expected.needed);
        }
        (
            Some(IncompleteCause::Stopped { stop: actual }),
            Some(IncompleteCause::Stopped { stop: expected }),
        ) => assert_eq!(actual, expected),
        (
            Some(IncompleteCause::Stopped { stop: actual }),
            Some(IncompleteCause::Stopped { stop: expected }),
        ) => assert_eq!(actual, expected),
        (
            Some(IncompleteCause::RouteUnavailableRegionMdp),
            Some(IncompleteCause::RouteUnavailableRegionMdp),
        ) => {}
        _ => panic!("the native incomplete cause and all its fields must match"),
    }
}

fn assert_statistical_outcome_fields(
    actual: &StatisticalOutcome,
    expected: &StatisticalOutcome,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    match (actual, expected) {
        (StatisticalOutcome::Completed(actual), StatisticalOutcome::Completed(expected)) => {
            assert_eq!(actual, expected)
        }
        (
            StatisticalOutcome::Stopped {
                stop: actual_stop,
                partial: actual_partial,
                provenance: actual_provenance,
            },
            StatisticalOutcome::Stopped {
                stop: expected_stop,
                partial: expected_partial,
                provenance: expected_provenance,
            },
        ) => {
            assert_statistical_stop_fields(actual_stop, expected_stop, owner);
            assert_eq!(actual_partial, expected_partial);
            assert_eq!(actual_provenance, expected_provenance);
        }
        (
            StatisticalOutcome::Unsupported {
                cause: actual_cause,
                provenance: actual_provenance,
            },
            StatisticalOutcome::Unsupported {
                cause: expected_cause,
                provenance: expected_provenance,
            },
        ) => {
            assert_eq!(actual_cause, expected_cause);
            assert_eq!(actual_provenance, expected_provenance);
        }
        _ => panic!("the statistical outcome variants must match"),
    }
}

fn assert_statistical_stop_fields(
    actual: &StatisticalStop,
    expected: &StatisticalStop,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    fn family(
        stop: &StatisticalStop,
    ) -> Option<&fsl_foundation::semantic_incomplete::SemanticIncomplete> {
        match stop {
            StatisticalStop::FamilyIncomplete(cause) => Some(cause.as_ref()),
            StatisticalStop::FamilyIncompleteShared(cause) => Some(cause.as_ref()),
            _ => None,
        }
    }
    if let (Some(actual), Some(expected)) = (family(actual), family(expected)) {
        assert!(
            fsl_foundation::runtime_value_path::semantic_incomplete_equal(
                actual,
                expected,
                fixture_bounds(),
                fixture_storage(),
                owner
            )
            .expect("the fixture owner funds native semantic cause comparison")
        );
        return;
    }
    match (actual, expected) {
        (
            StatisticalStop::IdleTailUndecided(actual),
            StatisticalStop::IdleTailUndecided(expected),
        ) => assert_eq!(actual, expected),
        (StatisticalStop::Stopped(actual), StatisticalStop::Stopped(expected)) => {
            assert_eq!(actual.setting, expected.setting);
            assert_eq!(actual.bound, expected.bound);
            assert_eq!(actual.needed, expected.needed);
        }
        (StatisticalStop::Expansion(actual), StatisticalStop::Expansion(expected)) => {
            assert_eq!(actual, expected)
        }
        _ => panic!("the statistical stop variants must match"),
    }
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fsl_replay_base::test_support::prelude::fixture_rational(numerator, denominator)
}

fn numbers() -> Numbers<'static> {
    Numbers::under(fixture_bounds(), fixture_storage())
}

fn held(value: Rational) -> StorageBox<Rational> {
    StorageBox::admitted(value, fixture_bounds(), fixture_storage())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn sampler() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("a valid DefinitionRef")
}

fn run(
    world: &World,
    claim: &str,
    method: StatisticalMethod,
    limits: StatisticalLimits,
    max_witnesses: u32,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    run_workers(world, claim, method, limits, max_witnesses, 1)
}

fn run_workers(
    world: &World,
    claim: &str,
    method: StatisticalMethod,
    limits: StatisticalLimits,
    max_witnesses: u32,
    workers: usize,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    check_statistical(
        StatisticalRequest {
            workers,
            subject: world.subject(),
            claim: world.claim(claim),
            method,
            seed: 7,
            sampler: sampler(),
            limits,
            max_witnesses,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    )
}

/// An unused walk for the synchronous `check_sampled` test seam.
struct UnusedWalk;

impl RegenerationWalk for UnusedWalk {
    fn step(&mut self) -> Result<WalkStep, SampleHalt> {
        panic!("the SPRT tests do not request a regenerative walk")
    }

    fn start_recurs(&mut self, _max_states: u64) -> Result<bool, SampleHalt> {
        Ok(true)
    }
}

struct CandidateStopSampler;

impl BehaviourSampler for CandidateStopSampler {
    type Walk = UnusedWalk;

    fn sample_batch_width(&self) -> usize {
        1
    }

    fn sample(
        &mut self,
        _test: &TestSubject,
        _seed: u64,
        _trace: u64,
    ) -> Result<Drawn, SampleHalt> {
        Err(SampleHalt::Expansion(
            fsl_eval::simulation::ExpansionFailure::Stopped(candidate_limit_record(1)),
        ))
    }

    fn sample_batch(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
    ) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
        traces
            .first()
            .copied()
            .map(|trace| (trace, self.sample(test, seed, trace)))
            .into_iter()
            .collect()
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> Self::Walk {
        UnusedWalk
    }
}

#[derive(Clone, Copy)]
enum TracePattern {
    /// Alternate the result for the first hundred trace indices, then hold.
    PrefixAroundBoundary,
    /// Every sample holds.
    AlwaysHolds,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RecordedSample {
    seed: u64,
    initial: u32,
    binding: Option<String>,
    trace: u64,
    holds: bool,
}

/// Deterministic seam test double. The first hundred samples remain inside
/// the SPRT indifference region, and the all-holding tail makes the default
/// run terminate shortly after the stopped prefix.
struct TraceSampler {
    pattern: TracePattern,
    draws: Vec<RecordedSample>,
    completed: Vec<u64>,
    cancel_on_trace: Option<(u64, Cancel)>,
}

impl TraceSampler {
    fn new(pattern: TracePattern) -> Self {
        Self {
            pattern,
            draws: Vec::new(),
            completed: Vec::new(),
            cancel_on_trace: None,
        }
    }

    fn draw(pattern: TracePattern, seed: u64, trace: u64) -> Drawn {
        let holds = match pattern {
            TracePattern::AlwaysHolds => true,
            TracePattern::PrefixAroundBoundary if trace >= 100 => true,
            TracePattern::PrefixAroundBoundary => trace.is_multiple_of(2) == (seed == 7),
        };
        Drawn {
            sample: Sample::Measured {
                holds,
                value: MeasureValue::Value(if holds { ratio(4, 1) } else { ratio(6, 1) }),
            },
            steps: Vec::new(),
            end: None,
        }
    }

    fn cancelling(mut self, trace: u64, cancel: Cancel) -> Self {
        self.cancel_on_trace = Some((trace, cancel));
        self
    }
}

impl BehaviourSampler for TraceSampler {
    type Walk = UnusedWalk;

    fn sample_batch_width(&self) -> usize {
        64
    }

    fn sample(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Drawn, SampleHalt> {
        let drawn = Self::draw(self.pattern, seed, trace);
        let Sample::Measured { holds, .. } = &drawn.sample else {
            unreachable!("the trace sampler always returns a measurement");
        };
        self.draws.push(RecordedSample {
            seed,
            initial: test.initial,
            binding: test.binding.as_ref().map(|instance| instance.key.clone()),
            trace,
            holds: *holds,
        });
        self.completed.push(trace);
        if let Some((cancel_at, cancel)) = &self.cancel_on_trace {
            if trace == *cancel_at {
                cancel.cancel(filament_exact::CancelCause::Requested);
            }
        }
        Ok(drawn)
    }

    fn sample_batch(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
    ) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
        if traces.len() == 1 {
            let trace = traces[0];
            return vec![(trace, self.sample(test, seed, trace))];
        }
        let barrier = Arc::new(Barrier::new(traces.len()));
        let released = Arc::new((Mutex::new(false), Condvar::new()));
        let completed = Arc::new(Mutex::new(Vec::with_capacity(traces.len())));
        let pattern = self.pattern;
        let initial = test.initial;
        let binding = test.binding.as_ref().map(|instance| instance.key.clone());
        let cancel_on_trace = self.cancel_on_trace.clone();
        let max_trace = *traces.iter().max().expect("a worker batch is nonempty");
        let mut joined = std::thread::scope(|scope| {
            traces
                .iter()
                .copied()
                .map(|trace| {
                    let barrier = Arc::clone(&barrier);
                    let released = Arc::clone(&released);
                    let completed = Arc::clone(&completed);
                    let binding = binding.clone();
                    let cancel_on_trace = cancel_on_trace.clone();
                    scope.spawn(move || {
                        barrier.wait();
                        let is_first = trace == max_trace;
                        if !is_first {
                            let (lock, wake) = &*released;
                            let mut first_finished = lock.lock().expect("completion lock");
                            while !*first_finished {
                                first_finished =
                                    wake.wait(first_finished).expect("completion wait");
                            }
                        }
                        let drawn = Self::draw(pattern, seed, trace);
                        let Sample::Measured { holds, .. } = &drawn.sample else {
                            unreachable!("the trace sampler always returns a measurement");
                        };
                        completed.lock().expect("completion record").push(trace);
                        if let Some((cancel_at, cancel)) = &cancel_on_trace {
                            if trace == *cancel_at {
                                cancel.cancel(filament_exact::CancelCause::Requested);
                            }
                        }
                        if is_first {
                            let (lock, wake) = &*released;
                            *lock.lock().expect("completion lock") = true;
                            wake.notify_all();
                        }
                        (
                            trace,
                            RecordedSample {
                                seed,
                                initial,
                                binding,
                                trace,
                                holds: *holds,
                            },
                            Ok(drawn),
                        )
                    })
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|handle| handle.join().expect("sample worker completes"))
                .collect::<Vec<_>>()
        });
        self.completed
            .extend(completed.lock().expect("completion record").iter().copied());
        self.draws
            .extend(joined.iter().map(|(_, record, _)| record.clone()));
        joined
            .drain(..)
            .map(|(trace, _, result)| (trace, result))
            .collect()
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> Self::Walk {
        UnusedWalk
    }
}

fn sampled_p95() -> StatisticalClaim {
    StatisticalClaim::quantile(
        held(ratio(1, 2)),
        QuantileComparison::AtMost,
        held(ratio(5, 1)),
        StatisticalConfidence::new(ratio(1, 10), ratio(1, 10), ratio(1, 10)).expect("confidence"),
        &numbers(),
    )
    .expect("a valid quantile claim")
}

fn sampled_request<'a>(
    claim: &'a StatisticalClaim,
    tests: &'a [TestSubject],
    sampler_identity: &'a DefinitionRef,
    method: StatisticalMethod,
    seed: u64,
    limits: StatisticalLimits,
) -> SampledRequest<'a> {
    SampledRequest {
        workers: 1,
        claim,
        tests,
        method,
        seed,
        sampler: sampler_identity,
        limits,
        max_witnesses: 0,
        timed_sampling: fsl_replay::statistical::TimedSampling::default(),
    }
}

/// A sampler's candidate stop and a cancelled request each settle incomplete
/// with their own cause.
#[trace("FR-120-AC-35", "FR-191-AC-8", "FR-192-AC-8")]
#[test]
fn a_candidate_stop_and_a_cancelled_request_settle_incomplete() {
    let limits = SubjectLimits {
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        meter: fixture_bounds().limits(),
    };
    let local_candidate_bound = 17;
    let local_claim = sampled_p95();
    let local_tests = [TestSubject {
        initial: 0,
        binding: None,
        reference: None,
    }];
    let sampler_identity = sampler();
    let local_candidate = check_sampled(
        sampled_request(
            &local_claim,
            &local_tests,
            &sampler_identity,
            StatisticalMethod::Sprt,
            7,
            StatisticalLimits::default(),
        ),
        &mut CandidateStopSampler,
        &numbers(),
    )
    .expect("the sampler's candidate stop is returned");
    assert!(matches!(
        &local_candidate,
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::Expansion(
                fsl_eval::simulation::ExpansionFailure::Stopped(record)
            ),
            ..
        } if record.setting == Some(ModelCheckLimit::MaxCandidates.setting())
    ));
    let local_limits = SubjectLimits {
        expansion: ExpansionLimits {
            max_candidates: local_candidate_bound,
        },
        meter: fixture_bounds().limits(),
    };
    let local_record = settle_statistical(
        local_candidate,
        local_limits,
        TestRoot::new().exec().route(),
    )
    .expect("the fixture native construction succeeds");
    assert_incomplete_terminal_fields(
        local_record.value(),
        &(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::MaxCandidates.stop_record(local_candidate_bound, None)),
        })),
    );
    let TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) = local_record.value() else {
        panic!(
            "the candidate stop remains incomplete: {:?}",
            local_record.value()
        );
    };
    assert_eq!(stop.setting, Some("expansion.max_candidates"));
    assert_eq!(local_record.measured(), None);
    assert!(local_record.diagnostic().is_none());

    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    let cancelled = check_sampled(
        sampled_request(
            &local_claim,
            &local_tests,
            &sampler_identity,
            StatisticalMethod::Sprt,
            7,
            StatisticalLimits::default(),
        ),
        &mut TraceSampler::new(TracePattern::AlwaysHolds),
        &Numbers::under(fixture.bounds(), fixture.storage()),
    )
    .expect("the cancelled request retains its cause");
    assert!(matches!(
        &cancelled,
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::Stopped(stop),
            ..
        } if stop.cause == StopCause::Cancelled
    ));
    let cancelled_record = settle_statistical(cancelled, limits, TestRoot::new().exec().route())
        .expect("the fixture native construction succeeds");
    assert_incomplete_terminal_fields(
        cancelled_record.value(),
        &(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(cancellation_record()),
        })),
    );
    assert_eq!(cancelled_record.measured(), None);
    assert!(cancelled_record.diagnostic().is_none());
}

/// FR-191-AC-3's sample-reproduction clauses through the public
/// `BehaviourSampler` seam: the stopped trace prefix and its default-limit
/// rerun have identical sample values; changing only the seed changes a
/// value while retaining the same checked statistical claim.
#[trace("TC-626", "FR-191-AC-3")]
#[test]
fn sampled_seven_reproduces_a_stopped_prefix_and_seed_eight_changes_it() {
    let comparison_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut comparison_owner =
        crate::analyze_cli_support::output_admission_for_limits(&comparison_limits);

    let claim = sampled_p95();
    let tests = [TestSubject {
        initial: 0,
        binding: None,
        reference: None,
    }];
    let sampler_identity = sampler();
    let default = sampled_request(
        &claim,
        &tests,
        &sampler_identity,
        StatisticalMethod::Sprt,
        7,
        StatisticalLimits::default(),
    );
    let mut first_sampler = TraceSampler::new(TracePattern::PrefixAroundBoundary);
    let first = check_sampled(default, &mut first_sampler, &numbers())
        .expect("the deterministic sampled run completes");
    let mut repeated_sampler = TraceSampler::new(TracePattern::PrefixAroundBoundary);
    let repeated = check_sampled(default, &mut repeated_sampler, &numbers())
        .expect("the repeated sampled run completes");
    assert_statistical_outcome_fields(&(first), &(repeated), &mut comparison_owner);
    assert_eq!(
        format!("{first:?}").as_bytes(),
        format!("{repeated:?}").as_bytes()
    );
    assert_eq!(first_sampler.draws, repeated_sampler.draws);

    let limited = StatisticalLimits {
        max_samples: 100,
        ..Default::default()
    };
    let stopped_request = sampled_request(
        &claim,
        &tests,
        &sampler_identity,
        StatisticalMethod::Sprt,
        7,
        limited,
    );
    let mut stopped_sampler = TraceSampler::new(TracePattern::PrefixAroundBoundary);
    let stopped = check_sampled(stopped_request, &mut stopped_sampler, &numbers())
        .expect("the requested sample limit is an outcome");
    let StatisticalOutcome::Stopped {
        stop: StatisticalStop::Stopped(stop),
        partial,
        provenance,
    } = stopped
    else {
        panic!("stopped at max_samples 100: {stopped:?}");
    };
    assert_eq!(
        stop.setting,
        Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples).setting())
    );
    assert_eq!(stop.bound, Some(100));
    assert_eq!((partial.samples, partial.draws), (100, 100));
    assert_eq!(provenance.seed, 7);
    assert_eq!(provenance.tests[0].traces.first, 0);
    assert_eq!(provenance.tests[0].traces.step, 1);
    assert_eq!(provenance.tests[0].traces.count, 100);
    assert_eq!(
        stopped_sampler
            .draws
            .iter()
            .map(|draw| draw.trace)
            .collect::<Vec<_>>(),
        (0..100).collect::<Vec<_>>()
    );

    let StatisticalOutcome::Completed(full) = first else {
        panic!("the default-limit rerun completes: {first:?}");
    };
    assert_eq!(full.provenance.seed, 7);
    assert_eq!(
        stopped_sampler.draws,
        repeated_sampler
            .draws
            .iter()
            .take(100)
            .cloned()
            .collect::<Vec<_>>()
    );

    let reseeded_request = sampled_request(
        &claim,
        &tests,
        &sampler_identity,
        StatisticalMethod::Sprt,
        8,
        StatisticalLimits::default(),
    );
    let mut reseeded_sampler = TraceSampler::new(TracePattern::PrefixAroundBoundary);
    let reseeded = check_sampled(reseeded_request, &mut reseeded_sampler, &numbers())
        .expect("seed 8 is the same claim under another seed");
    assert_eq!(claim.verdict_bound(), sampled_p95().verdict_bound());
    assert!(reseeded_sampler.draws.iter().any(|draw| {
        repeated_sampler
            .draws
            .iter()
            .find(|prior| prior.trace == draw.trace)
            .is_some_and(|prior| prior.holds != draw.holds)
    }));
    match reseeded {
        StatisticalOutcome::Completed(verdict) => assert_eq!(verdict.provenance.seed, 8),
        StatisticalOutcome::Stopped { provenance, .. }
        | StatisticalOutcome::Unsupported { provenance, .. } => {
            assert_eq!(provenance.seed, 8)
        }
    }
    // StatisticalOutcome exposes request provenance and the claim-bound, but
    // no obligation-identity field exists at this seam to compare by seed.
}

/// FR-191-AC-6 and AC-8: native model requests return the same results for
/// every supported worker count and preserve ordered cumulative model work.
#[trace("TC-1417", "FR-191-AC-6", "FR-191-AC-8")]
#[test]
fn worker_counts_preserve_model_results_and_cumulative_order() {
    let comparison_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut comparison_owner =
        crate::analyze_cli_support::output_admission_for_limits(&comparison_limits);

    let service = service();
    let limited = StatisticalLimits {
        max_samples: 100,
        ..StatisticalLimits::default()
    };
    let one_worker = run_workers(&service, "P95", StatisticalMethod::Sprt, limited, 0, 1)
        .expect("the one-worker P95 run");
    for workers in [2, 4, 64] {
        let parallel = run_workers(
            &service,
            "P95",
            StatisticalMethod::Sprt,
            limited,
            0,
            workers,
        )
        .expect("the requested worker count keeps the same model route");
        assert_statistical_outcome_fields(&(parallel), &(one_worker), &mut comparison_owner);
        assert_eq!(
            format!("{parallel:?}").as_bytes(),
            format!("{one_worker:?}").as_bytes(),
            "workers={workers}"
        );
    }
    let no_fault = World::new(&prob_world::no_fault(
        "probabilistic NoFault using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.0005 \
         { probability >= 0.999 [ always[0,1000] holds(n.healthy) ] }",
    ));
    let preflight = StatisticalLimits {
        max_samples: 1_000,
        ..StatisticalLimits::default()
    };
    let baseline = run_workers(
        &no_fault,
        "NoFault",
        StatisticalMethod::Okamoto,
        preflight,
        0,
        1,
    )
    .expect("the one-worker fixed-sample preflight");
    assert!(matches!(
        &baseline,
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::Stopped(stop),
            partial,
            ..
        } if partial.samples == 0 && partial.draws == 0
            && stop.setting == Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples).setting())
            && stop.bound == Some(1_000)
            && stop.needed == Some(StopNeeded {
                amount: filament_exact::Needed::Exact(9_210_341),
                unit: StopUnit::Count,
            })
    ));
    for workers in [2, 4, 64] {
        let parallel = run_workers(
            &no_fault,
            "NoFault",
            StatisticalMethod::Okamoto,
            preflight,
            0,
            workers,
        )
        .expect("the requested worker count keeps the same preflight");
        assert_statistical_outcome_fields(&(parallel), &(baseline), &mut comparison_owner);
        assert_eq!(
            format!("{parallel:?}").as_bytes(),
            format!("{baseline:?}").as_bytes(),
            "workers={workers}"
        );
    }

    let claim = sampled_p95();
    let tests = [TestSubject {
        initial: 0,
        binding: None,
        reference: None,
    }];
    let sampler_identity = sampler();
    let mut concurrent_request = sampled_request(
        &claim,
        &tests,
        &sampler_identity,
        StatisticalMethod::Sprt,
        7,
        limited,
    );
    concurrent_request.workers = 4;
    let mut concurrent_sampler = TraceSampler::new(TracePattern::PrefixAroundBoundary);
    let concurrent = check_sampled(concurrent_request, &mut concurrent_sampler, &numbers())
        .expect("the concurrent deterministic sampler completes");
    let mut serial_sampler = TraceSampler::new(TracePattern::PrefixAroundBoundary);
    let serial = check_sampled(
        SampledRequest {
            workers: 1,
            ..concurrent_request
        },
        &mut serial_sampler,
        &numbers(),
    )
    .expect("the serial deterministic sampler completes");
    assert_statistical_outcome_fields(&(concurrent), &(serial), &mut comparison_owner);
    assert_eq!(
        concurrent_sampler.draws, serial_sampler.draws,
        "only the merged trace prefix contributes samples"
    );
    let StatisticalOutcome::Stopped {
        stop: StatisticalStop::Stopped(stop),
        partial,
        provenance,
    } = &concurrent
    else {
        panic!("the parallel run stops at max_samples 100: {concurrent:?}");
    };
    assert_eq!(
        stop.setting,
        Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples).setting())
    );
    assert_eq!(stop.bound, Some(100));
    assert_eq!((partial.samples, partial.draws), (100, 100));
    assert_eq!(concurrent_sampler.draws.len(), 100);
    assert_eq!(
        concurrent_sampler
            .draws
            .iter()
            .map(|sample| sample.trace)
            .collect::<Vec<_>>(),
        (0..100).collect::<Vec<_>>(),
        "the merged and recorded trace prefix is exactly 0 through 99"
    );
    assert_eq!(provenance.tests[0].traces.first, 0);
    assert_eq!(provenance.tests[0].traces.count, 100);
    assert!(concurrent_sampler
        .completed
        .chunks(4)
        .all(|batch| batch[0] == *batch.iter().max().expect("nonempty batch")));
}

/// FR-191-AC-6: an error after the decision locus is discarded, even when
/// the discarded trace occupies the same physical batch as the decision.
#[trace("FR-191-AC-6")]
#[test]
fn a_worker_error_beyond_the_decision_is_discarded() {
    let world = service();
    let limits = StatisticalLimits {
        max_samples: 2_000,
        max_draws: 2_000,
        ..StatisticalLimits::default()
    };
    let sequential = completed(run_workers(
        &world,
        "P95",
        StatisticalMethod::Sprt,
        limits,
        DEFAULT_MAX_WITNESSES,
        1,
    ));
    assert!(!sequential.witnesses.is_empty());
    let decision_draws = sequential.basis.draws;
    assert!(decision_draws > 0);

    let available = std::thread::available_parallelism().map_or(1, |count| count.get());
    // The reversed-batch engine tests also exercise this ordering on hosts
    // without a physical worker width that straddles the decision.
    for width in (2..=available.min(16))
        .filter(|width| decision_draws % u64::try_from(*width).expect("small width") != 0)
    {
        let error_started = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let observed_error_started = Arc::clone(&error_started);
        let actual = completed(
            fsl_analyze::statistical::check_statistical_with_worker_observer(
                StatisticalRequest {
                    subject: world.subject(),
                    claim: world.claim("P95"),
                    method: StatisticalMethod::Sprt,
                    seed: 7,
                    workers: width,
                    sampler: sampler(),
                    limits,
                    max_witnesses: DEFAULT_MAX_WITNESSES,
                    symmetry: Vec::new(),
                    timed_sampling: fsl_replay::statistical::TimedSampling::default(),
                },
                &mut TestRoot::new().exec(),
                move |trace, event| {
                    if trace == decision_draws
                        && event == fsl_analyze::statistical::ModelSampleEvent::Started
                    {
                        observed_error_started.store(true, Ordering::Release);
                        panic!("injected speculative worker failure beyond the decision prefix");
                    }
                },
            ),
        );
        assert!(error_started.load(Ordering::Acquire));
        assert_eq!(actual, sequential, "workers={width}");
    }
}

/// FR-191-AC-6: samples with one or several successors, an undefined
/// observation, or a terminal position retain their result and provenance.
#[trace("FR-191-AC-6", "FR-191-AC-8")]
#[test]
fn sampled_positions_are_independent_of_physical_batch_width() {
    let compare_widths = |world: &World, claim: &str| {
        let limits = StatisticalLimits::default();
        let reference = run_workers(world, claim, StatisticalMethod::Okamoto, limits, 4, 1)
            .expect("the serial sample reference runs");
        for workers in [2, 4, 64] {
            let parallel =
                run_workers(world, claim, StatisticalMethod::Okamoto, limits, 4, workers)
                    .expect("the requested worker width runs the same sample route");
            assert_eq!(
                format!("{parallel:?}").as_bytes(),
                format!("{reference:?}").as_bytes(),
                "claim={claim}, workers={workers}"
            );
        }
    };

    let singleton = "probabilistic One using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.1, beta 0.1, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(n.healthy) ] }";
    compare_widths(
        &World::new(&prob_world::health(
            "self.healthy = pre(self.healthy)",
            "true: 1",
            false,
            singleton,
        )),
        "One",
    );

    let multiple = "probabilistic Multiple using ev on M over (c: M::Coin) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    compare_widths(&World::new(&prob_world::coin(multiple)), "Multiple");

    let terminal = "probabilistic Terminal using ev on M over (p: M::Proc) under Even on origin \
         with alpha 0.1, beta 0.1, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(p.done or not p.done) ] }";
    compare_widths(&World::new(&prob_world::process(terminal)), "Terminal");
}

/// FR-191-AC-8: hold the cold sample's completed result until the later
/// warm sample has finished reading the shared predicate cache.
#[trace("FR-191-AC-8")]
#[test]
fn warm_model_sample_finishes_while_earlier_result_is_held() {
    if std::thread::available_parallelism().map_or(1, |count| count.get()) < 2 {
        return;
    }
    let claim = "probabilistic One using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.2, beta 0.2, indifference 0.1 \
         { probability >= 0.5 [ always[0,0] holds(n.healthy) ] }";
    let world = World::new(&prob_world::health(
        "self.healthy = pre(self.healthy)",
        "false: 1",
        false,
        claim,
    ));
    #[derive(Default)]
    struct SampleOrder {
        cold_finished: bool,
        warm_finished: bool,
    }
    let order = Arc::new((Mutex::new(SampleOrder::default()), Condvar::new()));
    let observed_order = Arc::clone(&order);
    let outcome = fsl_analyze::statistical::check_statistical_with_worker_observer(
        StatisticalRequest {
            subject: world.subject(),
            claim: world.claim("One"),
            method: StatisticalMethod::Sprt,
            seed: 7,
            workers: 2,
            sampler: sampler(),
            limits: StatisticalLimits {
                max_samples: 2,
                max_draws: 2,
                ..StatisticalLimits::default()
            },
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut TestRoot::new().exec(),
        move |trace, event| {
            use fsl_analyze::statistical::ModelSampleEvent;
            let (order, changed) = &*observed_order;
            match (trace, event) {
                (1, ModelSampleEvent::Evaluating) => {
                    let order = order.lock().expect("sample-order lock");
                    let (order, _) = changed
                        .wait_timeout_while(order, std::time::Duration::from_secs(5), |state| {
                            !state.cold_finished
                        })
                        .expect("cold sample notification");
                    assert!(
                        order.cold_finished,
                        "the warm sample starts with a populated cache"
                    );
                }
                (0, ModelSampleEvent::Finished) => {
                    let mut order = order.lock().expect("sample-order lock");
                    order.cold_finished = true;
                    changed.notify_all();
                    let (order, _) = changed
                        .wait_timeout_while(order, std::time::Duration::from_secs(5), |state| {
                            !state.warm_finished
                        })
                        .expect("warm sample notification");
                    assert!(
                        order.warm_finished,
                        "warm sample must finish before the cold result is sent"
                    );
                }
                (1, ModelSampleEvent::Finished) => {
                    order.lock().expect("sample-order lock").warm_finished = true;
                    changed.notify_all();
                }
                _ => {}
            }
        },
    )
    .expect("the bounded two-sample run settles");
    let StatisticalOutcome::Stopped {
        stop: StatisticalStop::Stopped(stop),
        partial,
        provenance,
    } = outcome
    else {
        panic!("the two-sample fixture stops at its sample cap: {outcome:?}");
    };
    assert_eq!(
        stop.setting,
        Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples).setting())
    );
    assert_eq!(stop.bound, Some(2));
    assert_eq!((partial.samples, partial.draws), (2, 2));
    assert_eq!(provenance.tests[0].traces.count, 2);
}

/// FR-191: a cancellation newly requested before a warm predicate read
/// stops at the earlier completed trace, with the direct cancellation cause.
#[trace("FR-191-AC-7", "FR-191-AC-8")]
#[test]
fn warm_model_sample_observes_cancellation_before_its_cached_read() {
    use filament_exact::CancelCause;
    use fsl_analyze::statistical::ModelSampleEvent;

    let claim = "probabilistic One using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.2, beta 0.2, indifference 0.1 \
         { probability >= 0.5 [ always[0,0] holds(n.healthy) ] }";
    let world = World::new(&prob_world::health(
        "self.healthy = pre(self.healthy)",
        "false: 1",
        false,
        claim,
    ));
    let cancel = Cancel::new();
    let observed_cancel = cancel.clone();
    let outcome = fsl_analyze::statistical::check_statistical_with_worker_observer(
        StatisticalRequest {
            subject: world.subject(),
            claim: world.claim("One"),
            method: StatisticalMethod::Sprt,
            seed: 7,
            workers: 1,
            sampler: sampler(),
            limits: StatisticalLimits {
                max_samples: 8,
                max_draws: 8,
                ..StatisticalLimits::default()
            },
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut TestRoot::with_cancel(&cancel).exec(),
        move |trace, event| match (trace, event) {
            (1, ModelSampleEvent::Evaluating) => {
                // Trace 0 populated the predicate cache. The zero-horizon
                // trace 1 reads the same position without another expansion.
                assert_eq!(observed_cancel.cause(), None);
                observed_cancel.cancel(CancelCause::Requested);
            }
            (1, ModelSampleEvent::Finished) => {
                // The cache read must observe the request before delivering
                // its result to the merger, which may complete a decision.
                assert_eq!(observed_cancel.cause(), Some(CancelCause::Requested));
            }
            _ => {}
        },
    )
    .expect("the model run retains its cancellation prefix");
    let StatisticalOutcome::Stopped {
        stop: StatisticalStop::Stopped(stop),
        partial,
        provenance,
    } = outcome
    else {
        panic!("the warm cache read must report cancellation: {outcome:?}");
    };
    assert_eq!(stop.cause, StopCause::Cancelled);
    assert_eq!((partial.samples, partial.draws), (1, 1));
    assert_eq!(provenance.tests[0].traces.count, 1);
}

/// FR-191-AC-8: timed model samples use the same ordered work prefix at every
/// supported worker count.
#[trace("FR-191-AC-8", "TC-1417")]
#[test]
fn timed_model_worker_counts_preserve_the_ordered_work_prefix() {
    let comparison_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut comparison_owner =
        crate::analyze_cli_support::output_admission_for_limits(&comparison_limits);

    let world = timed_late_world(
        "delay M::Call::finish ~ discrete { 1 ms: 1 };",
        "probability >= 0.5",
        3,
    );
    let claim = crate::claims::claim_ref(world.package.checker_record(), "RareLate");
    let limits = StatisticalLimits {
        max_samples: 8,
        max_draws: 8,
        ..StatisticalLimits::default()
    };
    let run_with = |workers| {
        check_statistical(
            StatisticalRequest {
                workers,
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                method: StatisticalMethod::Sprt,
                seed: 7,
                sampler: sampler(),
                limits,
                max_witnesses: 0,
                symmetry: Vec::new(),
                timed_sampling: fsl_replay::statistical::TimedSampling::default(),
            },
            &mut crate::route::TestRoot::new().exec(),
        )
    };
    let baseline = run_with(1).expect("the one-worker timed model route runs");
    for workers in [2, 4, 64] {
        assert_statistical_outcome_fields(
            &(run_with(workers)).expect("the worker run succeeds"),
            &baseline,
            &mut comparison_owner,
        );
    }
}

/// The requested worker count is a ceiling, not a request to create an
/// unbounded number of OS threads.
#[trace("FR-191-AC-8", "TC-1417")]
#[test]
fn model_worker_request_is_capped_to_available_parallelism() {
    let world = service();
    let active_workers = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let peak_workers = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let observed_active = Arc::clone(&active_workers);
    let observed_peak = Arc::clone(&peak_workers);
    let outcome = fsl_analyze::statistical::check_statistical_with_worker_observer(
        StatisticalRequest {
            subject: world.subject(),
            claim: world.claim("P95"),
            method: StatisticalMethod::Sprt,
            seed: 7,
            workers: usize::MAX,
            sampler: sampler(),
            limits: StatisticalLimits {
                max_samples: 128,
                max_draws: 128,
                ..StatisticalLimits::default()
            },
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut TestRoot::new().exec(),
        move |_, event| match event {
            fsl_analyze::statistical::ModelSampleEvent::Started => {
                let active = observed_active.fetch_add(1, std::sync::atomic::Ordering::AcqRel) + 1;
                observed_peak.fetch_max(active, std::sync::atomic::Ordering::AcqRel);
            }
            fsl_analyze::statistical::ModelSampleEvent::Finished => {
                observed_active.fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
            }
            fsl_analyze::statistical::ModelSampleEvent::Evaluating => {}
        },
    )
    .expect("a huge worker ceiling is safely capped");
    assert!(matches!(
        outcome,
        StatisticalOutcome::Completed(_) | StatisticalOutcome::Stopped { .. }
    ));
    let available = std::thread::available_parallelism().map_or(1, |count| count.get());
    assert_eq!(active_workers.load(std::sync::atomic::Ordering::Acquire), 0);
    let peak = peak_workers.load(std::sync::atomic::Ordering::Acquire);
    assert!(peak > 0);
    assert!(
        peak <= available,
        "ran {peak} concurrent workers, ceiling {available}"
    );
}

/// FR-191-AC-8: all four owned model workers enter sample evaluation before
/// ordered candidate admission lets the first trace proceed.
#[trace("FR-191-AC-8", "TC-1417")]
#[test]
fn model_route_overlaps_four_owned_sample_evaluators() {
    let world = service();
    let active = Arc::new(AtomicUsize::new(0));
    let maximum = Arc::new(AtomicUsize::new(0));
    let evaluating = Arc::new(Barrier::new(4));
    let observed_active = Arc::clone(&active);
    let observed_maximum = Arc::clone(&maximum);
    let observed_evaluating = Arc::clone(&evaluating);
    let outcome = fsl_analyze::statistical::check_statistical_with_worker_observer(
        StatisticalRequest {
            subject: world.subject(),
            claim: world.claim("P95"),
            method: StatisticalMethod::Sprt,
            seed: 7,
            workers: 4,
            sampler: sampler(),
            limits: StatisticalLimits {
                max_samples: 4,
                max_draws: 4,
                ..StatisticalLimits::default()
            },
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut TestRoot::new().exec(),
        move |_, event| match event {
            fsl_analyze::statistical::ModelSampleEvent::Started => {
                let now = observed_active.fetch_add(1, Ordering::SeqCst) + 1;
                observed_maximum.fetch_max(now, Ordering::SeqCst);
            }
            fsl_analyze::statistical::ModelSampleEvent::Evaluating => {
                observed_evaluating.wait();
            }
            fsl_analyze::statistical::ModelSampleEvent::Finished => {
                observed_active.fetch_sub(1, Ordering::SeqCst);
            }
        },
    )
    .expect("the four-worker model run is admitted");

    assert!(matches!(
        outcome,
        StatisticalOutcome::Completed(_) | StatisticalOutcome::Stopped { .. }
    ));
    assert_eq!(
        maximum.load(Ordering::SeqCst),
        4,
        "all requested model workers overlap"
    );
}

/// FR-191-AC-8: parallel model workers are reused across ordered sample batches.
#[trace("FR-191-AC-8", "TC-1417")]
#[test]
fn parallel_model_workers_are_reused_across_sample_batches() {
    let world = service();
    let starts_by_worker = Arc::new(Mutex::new(HashMap::<ThreadId, usize>::new()));
    let observed_starts = Arc::clone(&starts_by_worker);
    let outcome = fsl_analyze::statistical::check_statistical_with_worker_observer(
        StatisticalRequest {
            subject: world.subject(),
            claim: world.claim("P95"),
            method: StatisticalMethod::Sprt,
            seed: 7,
            workers: 4,
            sampler: sampler(),
            limits: StatisticalLimits {
                max_samples: 100,
                ..StatisticalLimits::default()
            },
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut TestRoot::new().exec(),
        move |_, event| {
            if matches!(event, fsl_analyze::statistical::ModelSampleEvent::Started) {
                let mut starts = observed_starts.lock().expect("sample observer lock");
                *starts.entry(std::thread::current().id()).or_default() += 1;
            }
        },
    )
    .expect("the four-worker model run is admitted");

    assert!(matches!(
        outcome,
        StatisticalOutcome::Completed(_) | StatisticalOutcome::Stopped { .. }
    ));
    let starts = starts_by_worker.lock().expect("sample observer lock");
    assert_eq!(starts.len(), 4, "all four persistent workers sampled");
    assert!(
        starts.values().any(|count| *count > 1),
        "at least one worker must handle samples from multiple batches: {starts:?}"
    );
}

/// FR-191-AC-8: a worker panic disconnects only that worker and ends the
/// ordered batch instead of waiting for the remaining workers' senders.
#[trace("FR-191-AC-8", "TC-1417")]
#[test]
fn model_worker_panic_terminates_the_ordered_batch() {
    let (finished, result) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let world = service();
        let outcome = fsl_analyze::statistical::check_statistical_with_worker_observer(
            StatisticalRequest {
                subject: world.subject(),
                claim: world.claim("P95"),
                method: StatisticalMethod::Sprt,
                seed: 7,
                workers: 4,
                sampler: sampler(),
                limits: StatisticalLimits {
                    max_samples: 16,
                    ..StatisticalLimits::default()
                },
                max_witnesses: 0,
                symmetry: Vec::new(),
                timed_sampling: fsl_replay::statistical::TimedSampling::default(),
            },
            &mut TestRoot::new().exec(),
            |trace, event| {
                if trace == 0
                    && matches!(event, fsl_analyze::statistical::ModelSampleEvent::Started)
                {
                    panic!("injected model worker panic before result delivery");
                }
            },
        );
        let _ = finished.send(outcome);
    });

    let outcome = result
        .recv_timeout(std::time::Duration::from_secs(5))
        .expect("a panicked worker must not block ordered result collection");
    assert!(
        matches!(outcome, Ok(StatisticalOutcome::Stopped { .. })),
        "worker loss stops sampling with a result: {outcome:?}"
    );
}

/// FR-191-AC-8: losing a speculative worker in test 0 preserves its decision
/// and the earlier in-flight samples of the next binding test.
#[trace("FR-191-AC-6", "FR-191-AC-8")]
#[test]
fn late_worker_loss_preserves_the_prefix_and_stops_the_next_binding() {
    let model = prob_world::health(
        "self.healthy = pre(self.healthy)",
        "true: 1, false: 1",
        false,
        "probabilistic One using ev on M over (n: M::Node) under Steady on origin with alpha 0.2, beta 0.2, indifference 0.1 { probability >= 0.5 [ always[0,0] holds(n.healthy) ] }",
    );
    let world = World::with_objects(&model, &["a", "b"]);
    let limits = StatisticalLimits {
        max_samples: 64,
        max_draws: 64,
        ..StatisticalLimits::default()
    };
    let reference = completed(run_workers(
        &world,
        "One",
        StatisticalMethod::Sprt,
        limits,
        0,
        1,
    ));
    let decision_draws = reference.tests[0].draws;
    let available = std::thread::available_parallelism().map_or(1, |count| count.get());
    for width in 2..=available.min(16) {
        let width_u64 = u64::try_from(width).expect("small width");
        let before_loss = decision_draws % width_u64;
        if before_loss == 0 || before_loss >= reference.tests[1].draws {
            continue;
        }
        let worker_lost = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let observed_worker_lost = Arc::clone(&worker_lost);
        let outcome = fsl_analyze::statistical::check_statistical_with_worker_observer(
            StatisticalRequest {
                subject: world.subject(),
                claim: world.claim("One"),
                method: StatisticalMethod::Sprt,
                seed: 7,
                workers: width,
                sampler: sampler(),
                limits,
                max_witnesses: 0,
                symmetry: Vec::new(),
                timed_sampling: fsl_replay::statistical::TimedSampling::default(),
            },
            &mut TestRoot::new().exec(),
            move |trace, event| {
                if trace == decision_draws * 2
                    && event == fsl_analyze::statistical::ModelSampleEvent::Started
                {
                    observed_worker_lost.store(true, Ordering::Release);
                    panic!("injected physical worker loss beyond test 0's decision");
                }
            },
        )
        .expect("worker loss settles as a statistical stop");
        assert!(worker_lost.load(Ordering::Acquire));
        let StatisticalOutcome::Stopped {
            stop,
            partial,
            provenance,
        } = outcome
        else {
            panic!("physical worker loss must stop test 1: {outcome:?}");
        };
        assert!(matches!(stop, StatisticalStop::Expansion(_)));
        assert_eq!(partial.tests, 2);
        assert_eq!(partial.samples, reference.tests[0].samples + before_loss);
        assert_eq!(partial.draws, decision_draws + before_loss + 1);
        assert_eq!(provenance.tests[0].traces.count, decision_draws);
        assert_eq!(provenance.tests[1].traces.count, before_loss + 1);
    }
}

/// FR-191-AC-8: model-worker cancellation returns exactly the acknowledged
/// logical prefix, independent of the number of started workers.
#[trace("FR-191-AC-8", "TC-1417")]
#[test]
fn model_worker_cancellation_keeps_the_one_worker_prefix() {
    let comparison_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut comparison_owner =
        crate::analyze_cli_support::output_admission_for_limits(&comparison_limits);

    let world = service();
    let run = |workers| {
        let cancel = Cancel::new();
        let observed_cancel = cancel.clone();
        fsl_analyze::statistical::check_statistical_with_worker_observer(
            StatisticalRequest {
                subject: world.subject(),
                claim: world.claim("P95"),
                method: StatisticalMethod::Sprt,
                seed: 7,
                workers,
                sampler: sampler(),
                limits: StatisticalLimits {
                    max_samples: 20,
                    max_draws: 20,
                    ..StatisticalLimits::default()
                },
                max_witnesses: 0,
                symmetry: Vec::new(),
                timed_sampling: fsl_replay::statistical::TimedSampling::default(),
            },
            &mut TestRoot::with_cancel(&cancel).exec(),
            move |trace, event| {
                if trace == 0 && event == fsl_analyze::statistical::ModelSampleEvent::Finished {
                    observed_cancel.cancel(filament_exact::CancelCause::Requested);
                }
            },
        )
        .expect("the model run retains its cancellation prefix")
    };

    let one = run(1);
    let four = run(4);
    assert_statistical_outcome_fields(&(four), &(one), &mut comparison_owner);
    assert!(matches!(
        four,
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::Stopped(stop),
            partial,
            ..
        } if stop.cause == StopCause::Cancelled && partial.samples == 1 && partial.draws == 1
    ));
}

/// FR-191-AC-7: a zero-worker request is refused before the sampler is called.
#[trace("TC-1417", "FR-191-AC-7")]
#[test]
fn zero_workers_refuses_without_drawing_a_sample() {
    let claim = sampled_p95();
    let tests = [TestSubject {
        initial: 0,
        binding: None,
        reference: None,
    }];
    let sampler_identity = sampler();
    let mut request = sampled_request(
        &claim,
        &tests,
        &sampler_identity,
        StatisticalMethod::Sprt,
        7,
        StatisticalLimits::default(),
    );
    request.workers = 0;
    let mut sampler = TraceSampler::new(TracePattern::AlwaysHolds);
    assert!(matches!(
        check_sampled(request, &mut sampler, &numbers()),
        Err(StatisticalRefusal::Workers)
    ));
    assert!(sampler.draws.is_empty());
    let world = service();
    assert!(matches!(
        run_workers(
            &world,
            "P95",
            StatisticalMethod::Sprt,
            StatisticalLimits::default(),
            0,
            0,
        ),
        Err(StatisticalRefusal::Workers)
    ));
}

/// FR-191-AC-7: cancellation after a shared prefix retains exactly the
/// one-worker merged prefix and exposes no speculative higher trace.
#[trace("TC-1417", "FR-191-AC-7")]
#[test]
fn concurrent_cancellation_discards_unmerged_higher_traces() {
    let comparison_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut comparison_owner =
        crate::analyze_cli_support::output_admission_for_limits(&comparison_limits);

    let claim = sampled_p95();
    let tests = [TestSubject {
        initial: 0,
        binding: None,
        reference: None,
    }];
    let sampler_identity = sampler();
    let limits = StatisticalLimits {
        max_samples: 100,
        ..StatisticalLimits::default()
    };
    let mut concurrent_request = sampled_request(
        &claim,
        &tests,
        &sampler_identity,
        StatisticalMethod::Sprt,
        7,
        limits,
    );
    concurrent_request.workers = 4;
    let concurrent_cancel = Cancel::new();
    let mut concurrent_sampler = TraceSampler::new(TracePattern::PrefixAroundBoundary)
        .cancelling(4, concurrent_cancel.clone());
    let concurrent = check_sampled(
        concurrent_request,
        &mut concurrent_sampler,
        &Numbers::under(
            TestRoot::with_cancel(&concurrent_cancel).bounds(),
            fixture_storage(),
        ),
    )
    .expect("the cancellation is a stopped outcome");

    let serial_cancel = Cancel::new();
    let mut serial_sampler =
        TraceSampler::new(TracePattern::PrefixAroundBoundary).cancelling(4, serial_cancel.clone());
    let serial = check_sampled(
        SampledRequest {
            workers: 1,
            ..concurrent_request
        },
        &mut serial_sampler,
        &Numbers::under(
            TestRoot::with_cancel(&serial_cancel).bounds(),
            fixture_storage(),
        ),
    )
    .expect("the serial cancellation is a stopped outcome");
    assert_statistical_outcome_fields(&(concurrent), &(serial), &mut comparison_owner);
    let StatisticalOutcome::Stopped {
        stop: StatisticalStop::Stopped(stop),
        partial,
        provenance,
    } = concurrent
    else {
        panic!("cancellation retains the merged prefix: {concurrent:?}");
    };
    assert_eq!(stop.cause, StopCause::Cancelled);
    assert_eq!((partial.samples, partial.draws, partial.tests), (4, 4, 1));
    assert_eq!(provenance.tests[0].traces.first, 0);
    assert_eq!(provenance.tests[0].traces.count, 4);
}

/// FR-191-AC-3: the source route writes one obligation identity for the same
/// checked P95 claim regardless of its seed, while retaining the selected
/// seed in each run's provenance.
#[trace("TC-626", "FR-191-AC-3")]
#[test]
fn source_seed_changes_leave_the_p95_obligation_identity_unchanged() {
    let first = source_p95_item("fr191-ac3-seed-seven", &["s"], "sprt", 7, "0.01");
    let repeat = || source_p95_item("fr191-ac3-repeat-seven", &["s"], "sprt", 7, "0.01");
    #[cfg(not(feature = "engine-probe"))]
    let repeated = repeat();
    #[cfg(feature = "engine-probe")]
    let repeated = {
        use fsl_analyze::analyze::statistical_probe::with_statistical_outcome_observer;
        use std::cell::Cell;
        use std::rc::Rc;

        let progress = Rc::new(Cell::new(None));
        let observed = Rc::clone(&progress);
        let item = with_statistical_outcome_observer(
            move |index, outcome| {
                let StatisticalOutcome::Completed(verdict) = outcome else {
                    panic!("the measured request completes: {outcome:?}");
                };
                assert_eq!(index.get(), 0);
                let counts = (verdict.basis.samples, verdict.basis.draws);
                assert!(observed.replace(Some(counts)).is_none());
            },
            || {
                let interrupted = std::panic::catch_unwind(|| {
                    with_statistical_outcome_observer(
                        |_, _| panic!("the inner observer escaped its scope"),
                        || panic!("leave the inner scope"),
                    );
                });
                assert!(interrupted.is_err());
                repeat()
            },
        );
        let basis = &item["verdict"]["basis"];
        assert_eq!(
            progress.get(),
            Some((
                basis["samples"].as_u64().expect("a sample count"),
                basis["draws"].as_u64().expect("a draw count"),
            ))
        );
        item
    };
    let reseeded = source_p95_item("fr191-ac3-seed-eight", &["s"], "sprt", 8, "0.01");

    assert_eq!(first["record"]["result"], "measured", "{first}");
    assert_eq!(repeated["record"]["result"], "measured", "{repeated}");
    assert_eq!(reseeded["record"]["result"], "measured", "{reseeded}");
    assert!(first["identity"].is_object(), "{first}");
    assert_eq!(first["identity"], repeated["identity"]);
    assert_eq!(first["identity"], reseeded["identity"]);
    assert_eq!(first["verdict"]["provenance"]["seed"], "7");
    assert_eq!(reseeded["verdict"]["provenance"]["seed"], "8");
}

/// FR-191-AC-4's provenance fields through `check_sampled`: each logical test
/// retains its initial-state index, concrete binding and interleaved trace
/// range, and the selected method is recorded in the result basis.
#[trace("TC-626", "FR-191-AC-4")]
#[test]
fn sampled_two_test_provenance_keeps_bindings_and_method() {
    let claim = sampled_p95();
    let population = DeclarationKey {
        package: "test/statistical".to_owned(),
        node: "ix://test/statistical/servers".to_owned(),
    };
    let tests = [
        TestSubject {
            initial: 3,
            binding: Some(fsl_eval::model_subject::ModelInstance {
                population: population.clone(),
                key: "a".to_owned(),
            }),
            reference: None,
        },
        TestSubject {
            initial: 4,
            binding: Some(fsl_eval::model_subject::ModelInstance {
                population: population.clone(),
                key: "b".to_owned(),
            }),
            reference: None,
        },
    ];
    let sampler_identity = sampler();
    let request = |method| {
        sampled_request(
            &claim,
            &tests,
            &sampler_identity,
            method,
            7,
            StatisticalLimits::default(),
        )
    };
    let mut okamoto_sampler = TraceSampler::new(TracePattern::AlwaysHolds);
    let StatisticalOutcome::Completed(okamoto) = check_sampled(
        request(StatisticalMethod::Okamoto),
        &mut okamoto_sampler,
        &numbers(),
    )
    .expect("Okamoto completes") else {
        panic!("Okamoto completion expected");
    };
    assert_eq!(okamoto.provenance.tests.len(), 2);
    for (entry, initial, key, trace) in [
        (&okamoto.provenance.tests[0], 3, "a", 0),
        (&okamoto.provenance.tests[1], 4, "b", 1),
    ] {
        assert_eq!(entry.initial, initial);
        assert_eq!(
            entry.binding.as_ref().map(|binding| binding.key.as_str()),
            Some(key)
        );
        assert_eq!((entry.traces.first, entry.traces.step), (trace, 2));
        assert_eq!(
            entry.traces.count,
            okamoto.tests[entry.index as usize].draws
        );
    }
    assert_eq!(okamoto.basis.method, StatisticalMethod::Okamoto);

    let mut sprt_sampler = TraceSampler::new(TracePattern::AlwaysHolds);
    let StatisticalOutcome::Completed(sprt) = check_sampled(
        request(StatisticalMethod::Sprt),
        &mut sprt_sampler,
        &numbers(),
    )
    .expect("SPRT completes") else {
        panic!("SPRT completion expected");
    };
    assert_eq!(sprt.basis.method, StatisticalMethod::Sprt);
    assert_eq!(okamoto.provenance.tests.len(), sprt.provenance.tests.len());
    for (okamoto_test, sprt_test) in okamoto.provenance.tests.iter().zip(&sprt.provenance.tests) {
        assert_eq!(okamoto_test.index, sprt_test.index);
        assert_eq!(okamoto_test.initial, sprt_test.initial);
        assert_eq!(okamoto_test.binding, sprt_test.binding);
        assert_eq!(
            (okamoto_test.traces.first, okamoto_test.traces.step),
            (sprt_test.traces.first, sprt_test.traces.step),
            "sample indices retain their test interleave"
        );
        assert_eq!(
            okamoto_test.traces.count,
            okamoto.tests[okamoto_test.index as usize].draws
        );
        assert_eq!(
            sprt_test.traces.count,
            sprt.tests[sprt_test.index as usize].draws
        );
    }
}

/// FR-191-AC-4: the source route records both bindings and their interleaved
/// trace ranges; changing the method changes the recorded method, not the
/// claim's certificate identity.
#[trace("TC-626", "FR-191-AC-4")]
#[test]
fn source_two_test_p95_provenance_keeps_identity_across_methods() {
    // AC-4 constrains provenance, not the confidence width or sample count.
    // The 1/40 band around 19/20 stays strictly inside (0, 1).
    let okamoto = source_p95_item("fr191-ac4-okamoto", &["a", "b"], "okamoto", 7, "0.025");
    let sprt = source_p95_item("fr191-ac4-sprt", &["a", "b"], "sprt", 7, "0.025");

    assert_eq!(okamoto["record"]["result"], "measured", "{okamoto}");
    assert_eq!(sprt["record"]["result"], "measured", "{sprt}");
    assert!(okamoto["identity"].is_object(), "{okamoto}");
    assert_eq!(okamoto["identity"], sprt["identity"]);
    assert_eq!(okamoto["verdict"]["basis"]["method"]["type"], "okamoto");
    assert_eq!(sprt["verdict"]["basis"]["method"]["type"], "sprt");

    for result in [&okamoto, &sprt] {
        let tests = result["verdict"]["provenance"]["tests"]
            .as_array()
            .expect("the source verdict records test provenance");
        assert_eq!(tests.len(), 2, "{result}");
        // FSpec FR-181 spells reference identities as lowercase UTF-8 hex.
        for (index, identity) in ["61", "62"].into_iter().enumerate() {
            let test = &tests[index];
            assert_eq!(
                test["index"],
                u64::try_from(index).expect("two tests"),
                "{test}"
            );
            assert_eq!(test["initial_state"], 0, "{test}");
            assert_eq!(test["binding"]["identity"], identity, "{test}");
            assert_eq!(test["first_trace_index"], index.to_string(), "{test}");
            let first = test["first_trace_index"]
                .as_str()
                .expect("the decimal trace start")
                .parse::<u64>()
                .expect("a trace index");
            let last = test["last_trace_index"]
                .as_str()
                .expect("the decimal trace end")
                .parse::<u64>()
                .expect("a trace index");
            let draws = result["verdict"]["tests"][index]["draws"]
                .as_u64()
                .expect("the test's draw count");
            assert!(draws > 0, "{test}");
            assert_eq!(last - first, 2 * (draws - 1), "{test}");
        }
    }
}

fn run_timed_method(
    world: &crate::timed_world::World,
    claim_name: &str,
    method: StatisticalMethod,
    seed: u64,
    timed_sampling: fsl_replay::statistical::TimedSampling,
    max_witnesses: u32,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    run_timed_method_with_limits(
        world,
        claim_name,
        method,
        seed,
        timed_sampling,
        StatisticalLimits::default(),
        max_witnesses,
    )
}

fn run_timed_method_with_limits(
    world: &crate::timed_world::World,
    claim_name: &str,
    method: StatisticalMethod,
    seed: u64,
    timed_sampling: fsl_replay::statistical::TimedSampling,
    limits: StatisticalLimits,
    max_witnesses: u32,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    let claim = crate::claims::claim_ref(world.package.checker_record(), claim_name);
    check_statistical(
        StatisticalRequest {
            workers: 1,
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            method,
            seed,
            sampler: sampler(),
            limits,
            max_witnesses,
            symmetry: Vec::new(),
            timed_sampling,
        },
        &mut crate::route::TestRoot::new().exec(),
    )
}

fn timed_late_document() -> Vec<u8> {
    let mut document: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("finish", &["phase", "late"])],
    ))
    .expect("the timed fixture document is JSON");
    let operation = &mut document["types"][1]["operations"][0];
    let parameter = crate::timed_world::ident("Call/finish/isLate");
    operation["params"] = json!([{
        "identity": parameter,
        "name": "isLate",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": crate::timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    serde_json::to_vec(&document).expect("the parameterized document serializes")
}

fn timed_late_world(
    delay_declaration: &str,
    probability_bound: &str,
    horizon_ms: u32,
) -> crate::timed_world::World {
    let body = format!(
        "{}\
         pre Waiting using v on M::Call::finish {{ self.phase = 0 }}\n\
         post Finished using v on M::Call::finish {{ self.phase = 1 and self.late = isLate }}\n\
         random M::Call::finish(isLate) ~ {{ false: 19, true: 1 }};\n\
         {delay_declaration}\n\
         workload Even on M {{ weight Call::finish = 1; }}\n\
         probabilistic RareLate using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ {probability_bound} [ eventually[0 ms, {horizon_ms} ms] holds(c.late) ] }}\n",
        crate::timed_world::DENSE,
    );
    crate::timed_world::world(
        &timed_late_document(),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    )
}

fn timed_world_with(
    operations: &[(&str, &[&str])],
    declarations: &str,
) -> crate::timed_world::World {
    let body = format!("{}\n{declarations}", crate::timed_world::DENSE);
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], operations),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    )
}

fn completed(outcome: Result<StatisticalOutcome, StatisticalRefusal>) -> StatisticalVerdict {
    match outcome {
        Ok(StatisticalOutcome::Completed(verdict)) => *verdict,
        other => panic!("expected a completed run, got {other:?}"),
    }
}

pub(crate) fn decided(world: &World, claim: &str, method: StatisticalMethod) -> StatisticalVerdict {
    completed(run(
        world,
        claim,
        method,
        StatisticalLimits::default(),
        DEFAULT_MAX_WITNESSES,
    ))
}

fn integer_of(value: &Value) -> i64 {
    match value {
        Value::Integer(integer) => integer.fixture_to_string().parse().expect("small"),
        other => panic!("not an integer: {other:?}"),
    }
}

/// ADR-024 §7.2's `P95` at `threshold`: the `duration` from `Busy` to
/// `Done` within 10 steps.
fn p95(name: &str, threshold: u32) -> String {
    format!(
        "probabilistic {name} using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         {{ quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= {threshold} }}\n"
    )
}

fn service() -> World {
    World::new(&prob_world::service(&format!(
        "{}{}{}",
        p95("P95", 5),
        p95("Two", 2),
        p95("Zero", 0)
    )))
}

/// Runs the actual EN-4 source route over the service model with one binding
/// test for each live server key, returning the emitted P95 item.
fn source_p95_item(
    name: &str,
    keys: &[&str],
    method: &str,
    seed: u64,
    indifference: &str,
) -> serde_json::Value {
    let claim = p95("P95", 5).replace("indifference 0.01", &format!("indifference {indifference}"));
    let model = prob_world::service(&claim);
    let (unit, package) = model.unit_and_receiver_scoped_document();
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": name},
        "observation": "current",
        "model": {"identity": model.package},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": model.ident(model.population),
            "complete": true,
            "objects": keys.iter().map(|key| json!({
                "key": key,
                "type": model.ident(model.object),
                "fields": model.initial.clone(),
            })).collect::<Vec<_>>(),
        }],
    });
    let workspace = Workspace::new(name);
    let request = request_over(
        &workspace,
        &unit,
        &package,
        &[snapshot.to_string().into_bytes()],
        // The source fixtures check completed provenance under their explicit
        // confidence settings.
        json!({"items": [{"claim": "P95", "probabilistic": {
            "evidence": "statistical",
            "method": {"type": method},
            "seed": seed.to_string(),
        }}]}),
    );
    let document = analyze_source(&request).document();
    let [item] = document["items"]
        .as_array()
        .expect("the source analysis writes its item")
        .as_slice()
    else {
        panic!("one P95 item is returned: {document}");
    };
    item.clone()
}

/// Checks FR-189-AC-1 (TC-624 step 1): `P95` with Okamoto runs one test of
/// `N = 23,026` samples, each of at most 11 positions, and is Accepted with
/// an interval of half-width `1/100` whose lower end is at least `19/20`; at
/// `2 ms` it is Rejected with an interval whose upper end is below `19/20`.
/// SPRT decides both the same way with fewer samples.
#[trace("TC-624", "FR-189-AC-1")]
#[test]
fn p95_over_service_is_decided_from_the_models_own_behaviours() {
    let world = service();
    let accepted = decided(&world, "P95", StatisticalMethod::Okamoto);
    assert_eq!(accepted.decision, Decision::Accepted);
    assert_eq!(accepted.tests.len(), 1);
    assert_eq!(accepted.tests[0].samples, 23_026);
    let (low, high) = accepted.interval.as_ref().expect("an Okamoto interval");
    assert_eq!(fixture_sub(high, low), ratio(2, 100));
    assert!(!fixture_less(low, &ratio(19, 20)), "lower end {low:?}");
    // `Zero` reads the same behaviours (seed, trace indices, window), and
    // every one of them violates it, so keeping every witness shows every
    // sample's steps.
    let every = completed(run(
        &world,
        "Zero",
        StatisticalMethod::Okamoto,
        StatisticalLimits::default(),
        u32::MAX,
    ));
    assert_eq!(every.witnesses.len(), 23_026);
    for witness in &every.witnesses {
        assert!(witness.steps.len() <= 10, "at most 11 positions");
    }
    let rejected = decided(&world, "Two", StatisticalMethod::Okamoto);
    assert_eq!(rejected.decision, Decision::Rejected);
    let (_, high) = rejected.interval.as_ref().expect("an Okamoto interval");
    assert!(fixture_less(high, &ratio(19, 20)), "upper end {high:?}");

    for (claim, decision) in [("P95", Decision::Accepted), ("Two", Decision::Rejected)] {
        let sequential = decided(&world, claim, StatisticalMethod::Sprt);
        assert_eq!(sequential.decision, decision, "{claim}");
        assert!(sequential.tests[0].samples < 23_026, "{claim}");
        assert_eq!(sequential.interval, None);
    }
}

/// FR-254-AC-3 (TC-709): an elapsed claim reads the exact difference between
/// the first waiting state and the state reached after the sampled operation.
#[trace("TC-709", "FR-254-AC-3")]
#[test]
fn elapsed_measure_reads_the_sampled_timestamp_difference() {
    let body = format!(
        "{}\
         pre Waiting using v on M::Call::send {{ self.phase = 0 }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         delay M::Call::send ~ discrete {{ 1 ms: 1 }};\n\
         workload Even on M {{ weight Call::send = 1; }}\n\
         probabilistic Latency using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.1, beta 0.1, indifference 0.1\n\
             {{ quantile 0.5 of (elapsed from holds(c.phase = 0)\n\
             until holds(c.phase = 1) within 3 ms) <= 0 ms }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("send", &["phase"])]),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Latency");
    let outcome = check_statistical(
        StatisticalRequest {
            workers: 1,
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            method: StatisticalMethod::Okamoto,
            seed: 7,
            sampler: sampler(),
            limits: StatisticalLimits::default(),
            max_witnesses: 1,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the timed measure samples");
    let StatisticalOutcome::Completed(verdict) = outcome else {
        panic!("the deterministic elapsed sample decides: {outcome:?}");
    };
    assert_eq!(verdict.decision, Decision::Rejected);
    assert_eq!(verdict.basis.delay_grid_bits, Some(64));
    assert_eq!(verdict.witnesses.len(), 1);
    let witness = &verdict.witnesses[0];
    assert_eq!(
        witness.value,
        WitnessValue::Measure(MeasureValue::Value(ratio(1, 1)))
    );
    assert_eq!(witness.steps.len(), 1);
    assert_eq!(witness.steps[0].delay.as_deref(), Some(&ratio(1, 1)));
    let workload_name = match &claim.scheduler() {
        ProbScheduler::Workload(name) => name,
        ProbScheduler::Every => panic!("the claim names its workload"),
    };
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload(workload_name)
        .expect("the workload checks");
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut reader = witness_reader(&system, &world.package, claim, &sampler(), root.exec())
        .expect("the timed claim is readable");
    let replay = WitnessReplay {
        system: &system,
        timed: Some(&timed),
        workload,
        provenance: &verdict.provenance,
    };
    assert_eq!(
        (replay_sampled_witness(&replay, witness, &mut reader, &mut root.exec()))
            .expect("the sampled witness is readable"),
        fsl_replay::statistical::SampledWitnessReplay::Reproduced
    );
    let mut altered = copy_witness(witness);
    altered.steps[0].delay = Some(held(ratio(2, 1)));
    assert!(matches!(
        replay_sampled_witness(&replay, &altered, &mut reader, &mut root.exec()),
        Ok(fsl_replay::statistical::SampledWitnessReplay::Inconclusive(
            _
        ))
    ));
}

/// FR-254-AC-1/2 (TC-709): the exact 1/20 late probability is rejected by
/// the 1% bound, while uniform delay is accepted; runs replay with the
/// recorded grid and detect an altered delay.
#[trace("TC-709", "FR-254-AC-1", "FR-254-AC-2")]
#[test]
fn timed_event_sampling_is_reproducible_and_replays_exact_grid_delays() {
    let discrete = timed_late_world(
        "delay M::Call::finish ~ discrete { 1 ms: 1 };",
        "probability <= 0.01",
        1,
    );
    let run_a = completed(run_timed_method(
        &discrete,
        "RareLate",
        StatisticalMethod::Sprt,
        7,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    ));
    let run_b = completed(run_timed_method(
        &discrete,
        "RareLate",
        StatisticalMethod::Sprt,
        7,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    ));
    assert_eq!(run_a.decision, Decision::Rejected);
    assert_eq!(run_a.basis.delay_grid_bits, Some(64));
    assert_eq!(run_a.decision, run_b.decision);
    assert_eq!(run_a.tests, run_b.tests);

    let uniform = timed_late_world(
        "delay M::Call::finish ~ uniform[1 ms, 3 ms];",
        "probability <= 0.01",
        1,
    );
    let accepted = completed(run_timed_method(
        &uniform,
        "RareLate",
        StatisticalMethod::Sprt,
        7,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    ));
    assert_eq!(accepted.decision, Decision::Accepted);
    assert_eq!(accepted.basis.delay_grid_bits, Some(64));

    let quantized_world = timed_late_world(
        "delay M::Call::finish ~ uniform[1 ms, 3 ms];",
        "probability >= 0.5",
        3,
    );
    let quantized = completed(run_timed_method(
        &quantized_world,
        "RareLate",
        StatisticalMethod::Sprt,
        7,
        fsl_replay::statistical::TimedSampling {
            q: 8,
            max_sample_steps: 100,
        },
        1,
    ));
    assert_eq!(quantized.basis.delay_grid_bits, Some(8));
    let witness = quantized.witnesses.first().expect("a sampled witness");
    assert!(witness.steps.iter().all(|step| {
        step.delay.as_ref().is_some_and(|delay| {
            fixture_mul(delay, &ratio(256, 1)).denominator() == &fixture_integer_value(1)
        })
    }));

    let system = quantized_world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let claim = crate::claims::claim_ref(quantized_world.package.checker_record(), "RareLate");
    let workload_name = match &claim.scheduler() {
        ProbScheduler::Workload(name) => name,
        ProbScheduler::Every => panic!("the claim names its workload"),
    };
    let workload = quantized_world
        .package
        .checked()
        .probabilistic_model()
        .workload(workload_name)
        .expect("the workload checks");
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut reader = witness_reader_with_timed_sampling(
        &system,
        &quantized_world.package,
        claim,
        &sampler(),
        fsl_replay::statistical::TimedSampling {
            q: 8,
            max_sample_steps: 100,
        },
        root.exec(),
    )
    .expect("the timed claim is readable");
    let replay = WitnessReplay {
        system: &system,
        timed: Some(&timed),
        workload,
        provenance: &quantized.provenance,
    };
    assert_eq!(
        (replay_sampled_witness(&replay, witness, &mut reader, &mut root.exec()))
            .expect("the sampled witness is readable"),
        fsl_replay::statistical::SampledWitnessReplay::Reproduced
    );
    let mut altered = copy_witness(witness);
    altered.steps[0].delay = Some(held(ratio(999, 1)));
    assert!(matches!(
        replay_sampled_witness(&replay, &altered, &mut reader, &mut root.exec()),
        Ok(fsl_replay::statistical::SampledWitnessReplay::Inconclusive(
            _
        ))
    ));
}

/// FR-254-AC-3 (TC-709): a Boolean branch uses the longest timed path as its
/// horizon. A free-delay operation enabled only after that horizon must not
/// change the bounded event's result.
#[trace("TC-709", "FR-254-AC-3")]
#[test]
fn branching_timed_formula_stops_at_the_longest_path_horizon() {
    let world = timed_world_with(
        &[("go", &["phase"]), ("free", &["phase"])],
        "pre Start using v on M::Call::go { self.phase = 0 }\n\
         post Done using v on M::Call::go { self.phase = 2 }\n\
         pre Free using v on M::Call::free { self.phase = 2 }\n\
         post FreeAgain using v on M::Call::free { self.phase = 2 }\n\
         delay M::Call::go ~ discrete { 4 ms: 1 };\n\
         workload Even on M { weight Call::go = 1; weight Call::free = 1; }\n\
         probabilistic BranchBound using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             { probability <= 0.01 [ (eventually[0 ms, 1 ms] holds(c.phase = 2)) or\n\
                 (eventually[0 ms, 3 ms] holds(c.phase = 2)) ] }\n",
    );
    let claim = crate::claims::claim_ref(world.package.checker_record(), "BranchBound");
    let ProbForm::Probability {
        event: Event::Formula {
            timed_horizon: Some(horizon),
            ..
        },
        ..
    } = &claim.form()
    else {
        panic!("the claim has a timed formula horizon: {:?}", claim.claim());
    };
    assert_eq!(horizon, &ratio(3, 1));

    let outcome = run_timed_method(
        &world,
        "BranchBound",
        StatisticalMethod::Sprt,
        7,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    );
    let verdict = match outcome {
        Ok(StatisticalOutcome::Completed(verdict)) => verdict,
        Ok(other) => panic!("the bounded event is decided: {other:?}"),
        Err(refusal) => panic!("post-horizon free delay is not sampled: {refusal:?}"),
    };
    assert_eq!(verdict.decision, Decision::Accepted);
}

/// FR-254-AC-3 (TC-709): a timed regenerative run that never returns to its
/// initial state stops at the configured `max_cycle_steps` limit.
#[trace("TC-709", "FR-254-AC-3")]
#[test]
fn timed_regeneration_names_the_max_cycle_steps_limit() {
    let world = timed_world_with(
        &[("go", &["phase"]), ("tick", &["phase"])],
        "pre Start using v on M::Call::go { self.phase = 0 }\n\
         post Entered using v on M::Call::go { self.phase = 1 }\n\
         pre Running using v on M::Call::tick { self.phase = 1 }\n\
         post Ticked using v on M::Call::tick { self.phase = 1 }\n\
         delay M::Call::go ~ discrete { 0 ms: 1 };\n\
         delay M::Call::tick ~ discrete { 1 ms: 1 };\n\
         workload Even on M { weight Call::go = 1; weight Call::tick = 1; }\n\
         probabilistic NoReturn using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             { long_run_fraction holds(c.phase = 1) >= 0.5 }\n",
    );
    let outcome = run_timed_method_with_limits(
        &world,
        "NoReturn",
        StatisticalMethod::Regenerative { min_cycles: 1 },
        7,
        fsl_replay::statistical::TimedSampling::default(),
        StatisticalLimits {
            max_cycle_steps: 2,
            ..StatisticalLimits::default()
        },
        1,
    )
    .expect("the timed regenerative walk reaches its cycle budget");
    assert!(matches!(
        outcome,
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::Stopped(stop),
            ..
        } if stop.setting == Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxCycleSteps).setting())
            && stop.bound == Some(2)
    ));
}

/// FR-254-AC-3 (TC-709): an enabled transition without a delay law refuses
/// the first race that includes it, preserving the state and operation.
#[trace("TC-709", "FR-254-AC-3")]
#[test]
fn timed_sampling_refuses_the_first_free_delay_race() {
    let world = timed_world_with(
        &[
            ("send", &["phase"]),
            ("reply", &["phase"]),
            ("timeout", &["phase", "late"]),
        ],
        "pre Waiting using v on M::Call::send { self.phase = 0 }\n\
         post Sent using v on M::Call::send { self.phase = 1 }\n\
         pre Reply using v on M::Call::reply { self.phase = 1 }\n\
         post Replied using v on M::Call::reply { self.phase = 2 }\n\
         pre Timeout using v on M::Call::timeout { self.phase = 1 }\n\
         post TimedOut using v on M::Call::timeout { self.phase = 3 and self.late }\n\
         delay M::Call::send ~ discrete { 0 ms: 1 };\n\
         delay M::Call::reply ~ discrete { 1 ms: 1 };\n\
         workload Even on M { weight Call::send = 1; weight Call::reply = 1; \
             weight Call::timeout = 1; }\n\
         probabilistic RareLate using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             { probability <= 0.01 [ eventually[0 ms, 3 ms] holds(c.late) ] }\n",
    );
    let outcome = run_timed_method(
        &world,
        "RareLate",
        StatisticalMethod::Sprt,
        7,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    )
    .expect("a free delay is an unsupported sampling outcome");
    let StatisticalOutcome::Unsupported {
        cause: StatisticalUnsupported::NotStochastic { state: _, identity },
        ..
    } = outcome
    else {
        panic!("the first free-delay race is unsupported: {outcome:?}");
    };
    assert!(format!("{identity:?}").contains("timeout"));
}

/// FR-254-AC-3 (TC-709): the caller's per-sample step budget reaches the
/// statistical limit settlement with its configured value.
#[trace("TC-709", "FR-254-AC-3")]
#[test]
fn timed_sampling_settles_the_configured_step_limit() {
    let world = timed_world_with(
        &[("send", &["phase"]), ("reply", &["phase"])],
        "pre Waiting using v on M::Call::send { self.phase = 0 }\n\
         post Sent using v on M::Call::send { self.phase = 1 }\n\
         pre Reply using v on M::Call::reply { self.phase = 1 }\n\
         post Replied using v on M::Call::reply { self.phase = 2 }\n\
         delay M::Call::send ~ discrete { 0 ms: 1 };\n\
         delay M::Call::reply ~ discrete { 1 ms: 1 };\n\
         workload Even on M { weight Call::send = 1; weight Call::reply = 1; }\n\
         probabilistic Replied using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.1\n\
             { probability >= 0.5 [ eventually[0 ms, 3 ms] holds(c.phase = 2) ] }\n",
    );
    let outcome = run_timed_method(
        &world,
        "Replied",
        StatisticalMethod::Sprt,
        7,
        fsl_replay::statistical::TimedSampling {
            q: 64,
            max_sample_steps: 1,
        },
        1,
    )
    .expect("a bounded sample stops the request");
    assert!(matches!(
        outcome,
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::Stopped(stop),
            ..
        } if stop.setting == Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxSampleSteps { value: 1 }).setting())
            && stop.bound == Some(1)
    ));
}

/// The `Lock` model: `go` moves `phase` 0 to 1 at 1/2 ms and the invariant
/// `x <= 1 ms` then time-locks the run at 1 ms.
fn lock_world(claim: &str) -> crate::timed_world::World {
    timed_world_with(
        &[("go", &["phase"])],
        &format!(
            "pre Waiting using v on M::Call::go {{ self.phase = 0 }}\n\
             post Locked using v on M::Call::go {{ self.phase = 1 }}\n\
             time invariant Lock when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
             delay M::Call::go ~ discrete {{ rational(1, 2) ms: 1 }};\n\
             workload Even on M {{ weight Call::go = 1; }}\n\
             {}",
            window_claim(claim)
        ),
    )
}

/// FR-254-AC-4: each sample ends at the time-lock and is read over its
/// positions. The position stamped 1/2 ms is in phase 1, `always` over those
/// positions holds where they satisfy it, and a measure the run never
/// completes is censored.
#[trace("TC-709", "FR-254-AC-4", "FSpec-FR-420-AC-7")]
#[test]
fn a_time_locked_sample_is_read_over_the_positions_it_has() {
    for (claim, estimate, decision) in [
        (
            "probability <= 0.5 [eventually[0 ms, 2 ms] holds(c.phase = 1)]",
            1,
            Decision::Rejected,
        ),
        (
            "probability >= 0.5 [eventually[1 ms, 2 ms] holds(c.phase = 1)]",
            0,
            Decision::Rejected,
        ),
        (
            "probability >= 0.5 [always[1 ms, 2 ms] holds(c.phase = 0)]",
            1,
            Decision::Accepted,
        ),
        (
            "probability >= 0.5 [elapsed from holds(c.phase = 1) until holds(c.phase = 0) within 2 ms <= 2 ms]",
            0,
            Decision::Rejected,
        ),
        (
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 1) within 2 ms <= 1]",
            1,
            Decision::Accepted,
        ),
    ] {
        assert_eq!(
            measured(&lock_world(claim)),
            (Some(ratio(estimate, 1)), decision),
            "{claim}"
        );
    }
}

/// FSpec FR-420-AC-19: a fraction over a run that ends in a time-lock counts
/// 0, weighted by delay or not, so the sample is not unsupported. This runs
/// the sampled route only; the exact route (FR-421-AC-14) is not asserted here.
#[trace("TC-709", "FR-254-AC-4", "FSpec-FR-420-AC-7", "FSpec-FR-420-AC-19")]
#[test]
fn a_fraction_over_a_time_locked_sample_counts_zero() {
    for claim in [
        "mean of (fraction holds(c.phase = 1) over [0, 2 ms]) <= 0.5",
        "mean of (fraction holds(c.phase = 1) over [0, 2 ms] weighted by delay) <= 0.5",
    ] {
        assert_eq!(
            measured(&lock_world(claim)),
            (Some(ratio(0, 1)), Decision::Accepted),
            "{claim}"
        );
    }
}

/// FSpec FR-420-AC-4: `send` draws 5 ms alone, which the window `[0, 4]` of
/// its invariant holds no mass of, so nobody races and delay is bounded: the
/// run is time-locked at its initial position.
#[trace("FSpec-TC-374", "FSpec-FR-420-AC-4")]
#[test]
fn a_bounded_delay_with_no_mass_in_any_window_is_a_time_lock() {
    let world = |claim: &str| {
        timed_world_with(
            &[("send", &["phase"])],
            &format!(
                "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
                 post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
                 time invariant Held when {{ self.phase = 0 }} {{ self.x <= 4 ms }}\n\
                 delay M::Call::send ~ discrete {{ 5 ms: 1 }};\n\
                 workload Even on M {{ weight Call::send = 1; }}\n\
                 {}",
                window_claim(claim)
            ),
        )
    };
    assert_eq!(
        measured(&world(
            "probability <= 0.5 [eventually[0 ms, 8 ms] holds(c.phase = 1)]"
        )),
        (Some(ratio(0, 1)), Decision::Accepted)
    );
    assert_eq!(
        measured(&world(
            "mean of (fraction holds(c.phase = 1) over [0, 8 ms]) <= 0.5"
        )),
        (Some(ratio(0, 1)), Decision::Accepted)
    );
}

/// An exponential delay over the bounded window of an invariant is conditioned
/// on that window (FSpec FR-420), so it always fires before the invariant ends.
#[trace("FSpec-FR-420-AC-2")]
#[test]
fn an_exponential_delay_over_a_bounded_window_is_conditioned_on_the_window() {
    let world = timed_world_with(
        &[("send", &["phase"])],
        &format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             time invariant Held when {{ self.phase = 0 }} {{ self.x <= 4 ms }}\n\
             delay M::Call::send ~ exponential(rational(1, 1000));\n\
             workload Even on M {{ weight Call::send = 1; }}\n\
             {}",
            window_claim("probability >= 0.5 [eventually[0 ms, 4 ms] holds(c.phase = 1)]")
        ),
    );
    // The law is conditioned on `[0, 4 ms]`, so every sample sends within it.
    assert_eq!(measured(&world), (Some(ratio(1, 1)), Decision::Accepted));
}

/// `A` is `send` (`phase = 1`), `B` is `reply` (`phase = 2`) 3 ms later. The
/// elapsed clock starts at `A` (FSpec FR-753), so the measure is 3 ms and not
/// censored by `within 4 ms`, whether `A` is before or after 4 ms.
#[trace("FR-254-AC-3", "FR-254-AC-9")]
#[test]
fn a_sampled_elapsed_window_starts_at_the_first_activating_position() {
    let measure = "elapsed from holds(c.phase = 1) until holds(c.phase = 2) within 4 ms";
    let read = |send_ms, claim: String| measured(&window_world(send_ms, Some(3), "", &claim));
    assert_eq!(
        [
            read(3, format!("probability >= 0.5 [ {measure} >= 4 ms ]")),
            read(3, format!("quantile 0.5 of ({measure}) <= 3 ms")),
            read(5, format!("probability <= 0.5 [ {measure} >= 4 ms ]")),
        ],
        [
            (Some(ratio(0, 1)), Decision::Rejected),
            (Some(ratio(1, 1)), Decision::Accepted),
            (Some(ratio(0, 1)), Decision::Accepted),
        ]
    );
}

/// FR-254-AC-2 and AC-9: the writer's window and the replay's are one rule.
/// `A` holds from 5 ms and `B` from 8 ms, past `within 4 ms` of time zero, so
/// the witness has both steps and replays; with one delay changed it does
/// not.
#[trace("TC-709", "FR-254-AC-2", "FR-254-AC-9")]
#[test]
fn an_elapsed_witness_replays_over_the_window_that_starts_at_a() {
    let world = window_world(
        5,
        Some(3),
        "",
        "probability >= 0.5 [elapsed from holds(c.phase = 1) until holds(c.phase = 2) within 4 ms <= 2 ms]",
    );
    let verdict = completed(Ok(probe(&world)));
    assert_eq!(verdict.decision, Decision::Rejected);
    let witness = &verdict.witnesses[0];
    let delays: Vec<_> = witness
        .steps
        .iter()
        .map(|step| {
            step.delay
                .as_ref()
                .map(|delay| delay.as_ref().fixture_copy())
        })
        .collect();
    assert_eq!(delays, [Some(ratio(5, 1)), Some(ratio(3, 1))]);
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Probe");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("the workload checks");
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut reader = witness_reader(&system, &world.package, claim, &sampler(), root.exec())
        .expect("the timed claim is readable");
    let replay = WitnessReplay {
        system: &system,
        timed: Some(&timed),
        workload,
        provenance: &verdict.provenance,
    };
    assert_eq!(
        (replay_sampled_witness(&replay, witness, &mut reader, &mut root.exec()))
            .expect("the sampled witness is readable"),
        SampledWitnessReplay::Reproduced
    );
    let mut altered = copy_witness(witness);
    altered.steps[1].delay = Some(held(ratio(2, 1)));
    assert_eq!(
        (replay_sampled_witness(&replay, &altered, &mut reader, &mut root.exec()))
            .expect("the sampled witness is readable"),
        SampledWitnessReplay::Inconclusive(SampledParity::Draw(SampledDisagreement::Step {
            step: 1
        }))
    );
}

/// Checks FR-193-AC-1 (TC-628 step 1): the `2 ms` claim with seed 7 and
/// `max_witnesses` 3 keeps three witnesses in increasing trace-index order,
/// each with latency above `2 ms` and the product of its steps' FR-187
/// probabilities; in one whose attempt drew `d = 3`, `ok`, the `request`
/// step has probability 1 and the `attempt` step `343/5000`.
#[trace("TC-628", "FR-193-AC-1")]
#[test]
fn the_two_ms_claim_keeps_its_first_violating_behaviours() {
    let world = service();
    let verdict = completed(run(
        &world,
        "Two",
        StatisticalMethod::Okamoto,
        StatisticalLimits::default(),
        3,
    ));
    assert_eq!(verdict.witnesses.len(), 3);
    let traces: Vec<u64> = verdict
        .witnesses
        .iter()
        .map(|witness| witness.trace)
        .collect();
    assert!(
        traces.windows(2).all(|pair| pair[0] < pair[1]),
        "{traces:?}"
    );
    let mut three_ok = 0;
    for witness in &verdict.witnesses {
        match &witness.value {
            WitnessValue::Measure(MeasureValue::Value(latency)) => {
                assert!(fixture_less(&ratio(2, 1), latency), "{latency:?}");
            }
            WitnessValue::Measure(MeasureValue::Censored { .. }) => {}
            other => panic!("a measured witness: {other:?}"),
        }
        let product = witness.steps.iter().fold(ratio(1, 1), |product, step| {
            fixture_mul(&product, &step.probability)
        });
        assert_eq!(witness.path_probability, product);
        let [request, attempt, ..] = &witness.steps[..] else {
            panic!("a request and an attempt: {:?}", witness.steps);
        };
        assert_eq!(request.probability.as_ref(), &ratio(1, 1));
        if integer_of(&attempt.random[0]) == 3 && matches!(attempt.random[1], Value::Boolean(true))
        {
            assert_eq!(attempt.probability.as_ref(), &ratio(343, 5000));
            three_ok += 1;
        }
    }
    assert!(three_ok > 0, "a witness whose attempt drew 3 ms and ok");
}

/// FR-192 "estimate": a quantile claim reports, beside `Pr(M <= c | activated)`,
/// the empirical nearest-rank quantile of the counted measures. Over
/// `Service` the exact distribution of the latency is `Pr(M <= 2) = 0.898`
/// and `Pr(M <= 3) = 0.967`, so the `0.95`-quantile is 3 ms; a claim of
/// another form reports none.
#[trace("TC-624")]
#[test]
fn a_quantile_claim_reports_its_empirical_quantile() {
    let world = service();
    let verdict = decided(&world, "P95", StatisticalMethod::Okamoto);
    let three = Some(MeasureValue::Value(ratio(3, 1)));
    assert_eq!(verdict.tests[0].quantile, three);
    assert_eq!(verdict.quantile, three);
    // FR-410: the verdict's bound is the claim as written, with its level.
    assert_eq!(
        serde_json::to_value(
            fsl_replay::shared_wire::ProbabilisticBound::of_verdict(
                &verdict.bound,
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
        )
        .expect("writes"),
        json!({"type": "quantile", "comparison": "less-or-equal",
            "threshold": {"numerator": "5", "denominator": "1"},
            "level": {"numerator": "19", "denominator": "20"}})
    );

    let mean = "probabilistic Mean using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.1, beta 0.1, indifference 0.1 \
         { mean of (fraction holds(s.phase = 0) over [0, 10]) >= 0.2 }";
    let world = World::new(&prob_world::service(mean));
    let verdict = decided(&world, "Mean", StatisticalMethod::Okamoto);
    assert_eq!(verdict.quantile, None);
}

/// FR-189-AC-15: quantity-valued random parameters cross the model transition
/// identity and reward paths with their unit, and measured values retain the
/// exact magnitude in the checked reward unit.
#[trace("TC-624", "FR-189-AC-15")]
#[test]
fn quantity_parameters_are_encoded_and_measured_as_exact_unit_magnitudes() {
    let claim = "probabilistic Q using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.75 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 0.005 s }";
    let decimal = World::new(&prob_world::quantity_service("1 ms: 1, 1.50 ms: 1", claim));
    let rational = World::new(&prob_world::quantity_service(
        "1 ms: 1, rational(3, 2) ms: 1",
        claim,
    ));

    let check = |world: &World| {
        completed(run(
            world,
            "Q",
            StatisticalMethod::Sprt,
            StatisticalLimits::default(),
            DEFAULT_MAX_WITNESSES,
        ))
    };
    let decimal = check(&decimal);
    let rational = check(&rational);
    let expected = Some(MeasureValue::Value(ratio(3, 2)));
    assert_eq!(decimal.quantile, expected, "{decimal:?}");
    assert_eq!(rational.quantile, expected, "{rational:?}");
    assert_eq!(decimal.tests[0].samples, rational.tests[0].samples);
}

/// FR-189-AC-15 / FR-185-AC-8: a support written in another unit is rejected
/// by S3 before a checked subject can reach the sampler.
#[trace("TC-624", "FR-189-AC-15")]
#[test]
fn a_quantity_support_in_another_unit_is_refused_before_sampling() {
    let claim = "probabilistic Q using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.75 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 5 ms }";
    let refusals = match World::try_new(&prob_world::quantity_service("1 s: 1", claim)) {
        Ok(_) => panic!("a support in seconds does not have the parameter's ms type"),
        Err(refusals) => refusals,
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].cause.code(), Code::InvalidProbabilisticModel);
    assert_eq!(
        refusals[0].cause.catalog_code().map(|code| code.cause()),
        Some("value-outside-type")
    );
}

/// Checks FR-189-AC-4 (TC-624 step 4), the activation clause: over a
/// `Service` whose `request` starts the server with probability `1/2`, an
/// Okamoto `P95` counts only activated samples, `23,026` of them, and draws
/// more.
#[trace("TC-624")]
#[test]
fn a_quantile_counts_only_activated_samples() {
    let world = World::new(&prob_world::activated_service(&p95("P95", 5)));
    let verdict = decided(&world, "P95", StatisticalMethod::Okamoto);
    assert_eq!(verdict.tests[0].samples, 23_026);
    assert!(verdict.tests[0].draws > verdict.tests[0].samples);
}

/// FR-189-AC-12's stop (TC-624 step 9), with an activation predicate that
/// never holds in place of an activation of probability 0, which a weight
/// cannot state: with `max_draws` 30,000 (above the 23,026 samples Okamoto
/// needs), stops `MaxDraws` with no sample counted.
#[trace("TC-624")]
#[test]
fn a_quantile_with_no_activation_stops_on_max_draws() {
    let never = "probabilistic Never using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1 and s.phase = 2) \
         until holds(s.phase = 2) within 10) <= 5 }";
    let world = World::new(&prob_world::activated_service(never));
    let outcome = run(
        &world,
        "Never",
        StatisticalMethod::Okamoto,
        StatisticalLimits {
            max_draws: 30_000,
            ..StatisticalLimits::default()
        },
        DEFAULT_MAX_WITNESSES,
    );
    let Ok(StatisticalOutcome::Stopped { stop, partial, .. }) = outcome else {
        panic!("a stopped run: {outcome:?}");
    };
    match stop {
        StatisticalStop::Stopped(stop) => {
            assert_eq!(
                stop.setting,
                Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxDraws).setting())
            );
            assert_eq!(stop.bound, Some(30_000));
        }
        actual => panic!("expected max draws stop, got {actual:?}"),
    };
    assert_eq!(partial.samples, 0);
    assert_eq!(partial.draws, 30_000);
}

/// Checks FR-189-AC-5 (TC-624 step 5), the `NotMarkov` clause: a `Health`
/// whose `tick` leaves `spare` unconstrained has two post-states per draw,
/// and the run returns `Unsupported` naming the state, the scheduled
/// identity, the draw and the two post-states.
#[trace("TC-624")]
#[test]
fn a_non_unique_post_state_is_unsupported_with_its_step() {
    let claim = "probabilistic Steadily using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(n.healthy) ] }";
    let world = World::new(&prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 9",
        true,
        claim,
    ));
    let outcome = run(
        &world,
        "Steadily",
        StatisticalMethod::Okamoto,
        StatisticalLimits::default(),
        DEFAULT_MAX_WITNESSES,
    );
    let Ok(StatisticalOutcome::Unsupported {
        cause: StatisticalUnsupported::NotMarkov(cause),
        provenance,
    }) = outcome
    else {
        panic!("an unsupported run: {outcome:?}");
    };
    assert_eq!(cause.post_states, 2);
    assert!(
        cause.transition.operation.contains("Node/tick"),
        "{cause:?}"
    );
    assert_eq!(cause.random.len(), 1);
    assert_eq!(provenance.tests.len(), 1);
}

/// Checks FR-189-AC-6 (TC-640 step 1) and FR-193-AC-4's keeping clause:
/// over `Coin`, `always[0,3] holds(c.v = 0)` is Rejected at the first sample
/// whose path drops the coin with `b = 0`, no later sample is drawn, and the
/// test's `undefined` names test 0, that sample's trace index and the first
/// position after the drop, `absent-key`; the sample is kept as an undefined
/// witness.
#[trace("TC-640", "TC-627", "FR-189-AC-6")]
#[test]
fn a_dropped_coin_rejects_its_test_at_the_undefined_position() {
    let claim = "probabilistic Kept using ev on M over (c: M::Coin) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let world = World::new(&prob_world::coin(claim));
    let verdict = decided(&world, "Kept", StatisticalMethod::Okamoto);
    assert_eq!(verdict.decision, Decision::Rejected);
    // FR-410: a rejection by `undefined-evaluation` still carries its bound.
    assert_eq!(
        serde_json::to_value(
            fsl_replay::shared_wire::ProbabilisticBound::of_verdict(
                &verdict.bound,
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
        )
        .expect("writes"),
        json!({"type": "probability", "comparison": "greater-or-equal",
            "threshold": {"numerator": "1", "denominator": "2"}})
    );
    let [test] = &verdict.tests[..] else {
        panic!("one test: {:?}", verdict.tests);
    };
    assert_eq!(test.decision, Decision::Rejected);
    assert_eq!(
        (test.draws, test.samples),
        (test.samples + 1, test.samples),
        "the undefined sample is a draw but not a counted sample"
    );
    let undefined = test.undefined.as_ref().expect("an undefined sample");
    assert_eq!(undefined.test, 0);
    // The run stops at this sample: it is the test's last draw.
    assert_eq!(undefined.trace, test.draws - 1);
    let witness = verdict.witnesses.first().expect("the undefined witness");
    assert_eq!(witness.trace, undefined.trace);
    assert_eq!(
        witness.value,
        WitnessValue::Undefined(
            undefined
                .evaluation
                .copy_within(fixture_bounds(), fixture_storage())
                .unwrap()
        )
    );
    let drop = witness.steps.last().expect("the drop");
    assert!(matches!(drop.transition, TransitionId::Operation(_)));
    assert_eq!(integer_of(&drop.random[0]), 0);
    for kept in &witness.steps[..witness.steps.len() - 1] {
        assert_eq!(
            integer_of(&kept.random[0]),
            1,
            "an earlier drop keeps the coin"
        );
    }
    let site = &undefined.evaluation.site;
    assert_eq!(
        site.position,
        u64::try_from(witness.steps.len()).expect("small")
    );
    assert!(matches!(site.locus, UndefinedLocus::Atom(_)));
    let UndefinedCause::Family(record) = &undefined.evaluation.cause else {
        panic!("absent-key: {:?}", undefined.evaluation.cause);
    };
    assert_eq!(record.reason, UndefinedReason::AbsentKey);
}

/// Checks FR-189-AC-5 (TC-624 step 5), the undecided-successor clause: over
/// a cell whose `inc` postcondition divides by zero at a candidate
/// post-state, the contract conjunction has no value at the first state
/// (ADR-018 UE-6), so the test is Rejected with the undefined contract, with
/// no interval, and the claim is Rejected; only a refused conjunction stays
/// Undecided, `UndecidedSuccessor`.
#[trace("TC-624", "FR-189-AC-5", "FR-189-AC-21")]
#[test]
fn an_undefined_contract_conjunction_rejects_its_test() {
    let claim = "probabilistic Safe using ev on M over (c: M::Cell) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(c.v >= 0) ] }";
    let world = World::new_with_mode(
        &prob_world::undetermined(claim),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let verdict = decided(&world, "Safe", StatisticalMethod::Okamoto);
    assert_eq!(verdict.decision, Decision::Rejected);
    let [test] = &verdict.tests[..] else {
        panic!("one test: {:?}", verdict.tests);
    };
    assert_eq!(test.decision, Decision::Rejected);
    assert_eq!(test.interval, None);
    let undefined = test.undefined.as_ref().expect("the undefined contract");
    assert!(
        matches!(undefined.evaluation.site.locus, UndefinedLocus::Contract(_)),
        "{:?}",
        undefined.evaluation.site.locus
    );
}

/// Checks FR-189-AC-7 (TC-624 step 7): over `Wide`, whose `spin` draws from
/// weights totalling `2^256 + 1`, the first sample stops the run
/// `Unsupported` with `TotalAboveDrawRange{total}`, `total` `2^256 + 1`, and
/// settles `unsupported`, `total-above-draw-range`.
#[trace("TC-624", "FR-189-AC-7")]
#[test]
fn a_draw_above_the_range_is_unsupported() {
    let claim = "probabilistic Spun using ev on M over (w: M::Wide) under Unit on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,3] holds(w.v or not w.v) ] }";
    let world = World::new(&prob_world::wide(claim));
    let outcome = run(
        &world,
        "Spun",
        StatisticalMethod::Okamoto,
        StatisticalLimits::default(),
        DEFAULT_MAX_WITNESSES,
    );
    let Ok(unsupported) = outcome else {
        panic!("an outcome: {outcome:?}");
    };
    let StatisticalOutcome::Unsupported { cause, provenance } = unsupported else {
        panic!("an unsupported run")
    };
    let StatisticalUnsupported::TotalAboveDrawRange { total } = cause else {
        panic!("the draw range was exceeded: {cause:?}")
    };
    let total_text = total.fixture_to_string();
    let trace_count = provenance.tests[0].traces.count;
    let record = settle_statistical(
        StatisticalOutcome::Unsupported {
            cause: StatisticalUnsupported::TotalAboveDrawRange { total },
            provenance,
        },
        SubjectLimits {
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: fixture_bounds().limits(),
        },
        TestRoot::new().exec().route(),
    )
    .expect("the fixture native construction succeeds");
    let TerminalValue::Unsupported(cause) = record.value() else {
        panic!("settles unsupported: {record:?}");
    };
    assert_eq!(cause.as_str(), "total-above-draw-range");
    assert_eq!(
        total_text,
        "115792089237316195423570985008687907853269984665640564039457584007913129639937"
    );
    assert_eq!(trace_count, 1);
}

/// FR-192-AC-4's gate clauses (TC-627 step 4): through `check_statistical`,
/// a claim under every scheduler, one with no confidence parameters and an
/// expected-reward form are each refused with its cause before the subject
/// is read.
#[trace("TC-627", "FR-192-AC-4")]
#[test]
fn exact_only_claims_are_refused_before_any_sample() {
    let claims = "probabilistic Every using ev on M over (s: M::Server) under every scheduler \
         on origin with alpha 0.01, beta 0.01, indifference 0.01 \
         { probability >= 0.5 [ eventually[0,3] holds(s.phase = 2) ] }\n\
         probabilistic Bare using ev on M over (s: M::Server) under Steady on origin \
         { probability >= 0.5 [ eventually[0,3] holds(s.phase = 2) ] }\n\
         probabilistic Expected using inf on M over (s: M::Server) under Steady on origin \
         { expected accumulate duration until holds(s.phase = 2) <= 5 }";
    let world = World::new(&prob_world::service(claims));
    for (claim, refusal_expected) in [
        ("Every", StatisticalRefusal::EveryScheduler),
        ("Bare", StatisticalRefusal::MissingConfidence),
        ("Expected", StatisticalRefusal::ExactOnlyForm),
    ] {
        let refusal = run(
            &world,
            claim,
            StatisticalMethod::Okamoto,
            StatisticalLimits::default(),
            DEFAULT_MAX_WITNESSES,
        )
        .expect_err("the gate refuses before a sample");
        assert!(matches!(
            (&refusal, &refusal_expected),
            (
                StatisticalRefusal::EveryScheduler,
                StatisticalRefusal::EveryScheduler
            ) | (
                StatisticalRefusal::MissingConfidence,
                StatisticalRefusal::MissingConfidence
            ) | (
                StatisticalRefusal::ExactOnlyForm,
                StatisticalRefusal::ExactOnlyForm
            )
        ));
        let record = settle_statistical_refusal(refusal, TestRoot::new().exec().route())
            .expect("a gate refusal has a terminal settlement");
        let TerminalValue::Unsupported(cause) = record.value() else {
            panic!("an exact-only gate refusal settles unsupported: {record:?}");
        };
        let refusal = match claim {
            "Every" => StatisticalRequestRefusal::EveryScheduler,
            "Bare" => StatisticalRequestRefusal::MissingConfidence,
            "Expected" => StatisticalRequestRefusal::ExactOnlyForm,
            _ => unreachable!("listed claim"),
        };
        assert_eq!(cause, &UnavailabilityCause::StatisticalRequest(refusal));
        assert_eq!(cause.as_str(), "unsupported-requested-capability");
    }
}

/// FR-189-AC-11 and FR-192-AC-1: a subject with no initial-state/binding
/// pair is refused before sampling and settles as inconclusive
/// `no-initial-state`, never as a measured acceptance.
#[trace("TC-627", "FR-189-AC-11", "FR-192-AC-1")]
#[test]
fn a_subject_without_an_initial_binding_pair_is_inconclusive() {
    let model = prob_world::service(&p95("P95", 5));
    let world = World::with_initials(&model, &[]);
    let refusal = run(
        &world,
        "P95",
        StatisticalMethod::Okamoto,
        StatisticalLimits::default(),
        DEFAULT_MAX_WITNESSES,
    )
    .expect_err("there is no test to sample");
    assert!(matches!(refusal, StatisticalRefusal::NoTest));
    let record = settle_statistical_refusal(refusal, TestRoot::new().exec().route())
        .expect("NoTest settles");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInitialState)
    ));
    assert_eq!(record.measured(), None);
}

/// FSpec FR-361-AC-8 and FR-125 "Instancing" (guard): a statistical claim that
/// is not `on each`, over a subject that has an initial state but no admitted
/// key of the `over` type, is refused before sampling and settles inconclusive
/// `no-instance`, not `no-initial-state`.
#[trace("FSpec-TC-294", "FSpec-FR-361-AC-8", "FR-125-AC-13")]
#[test]
fn a_statistical_claim_over_no_admitted_key_is_inconclusive_no_instance() {
    let model = prob_world::service(&p95("P95", 5));
    let world = World::with_object_initials(&model, &["s"], &[json!({"objects": {"s": null}})]);
    let refusal = run(
        &world,
        "P95",
        StatisticalMethod::Okamoto,
        StatisticalLimits::default(),
        DEFAULT_MAX_WITNESSES,
    )
    .expect_err("there is no instance to sample");
    assert!(matches!(refusal, StatisticalRefusal::NoInstance));
    let record = settle_statistical_refusal(refusal, TestRoot::new().exec().route())
        .expect("NoInstance settles");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
    ));
    assert_eq!(record.measured(), None);
}

/// FR-189 "Methods" and FR-190: over `Service` a mean of a fraction is
/// decided by Okamoto over the windowed fraction of `Idle` positions; over a
/// `Health` whose `tick` sets `healthy` to a fair coin, a long-run fraction
/// is decided by the regenerative method, which keeps no witness
/// (FR-193-AC-3's `LongRun` clause).
#[trace("TC-624", "TC-625", "TC-627", "FR-191-AC-6", "FR-192-AC-6")]
#[test]
fn fractions_are_decided_over_the_models_behaviours() {
    let mean = "probabilistic Mean using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.1, beta 0.1, indifference 0.1 \
         { mean of (fraction holds(s.phase = 0) over [0, 10]) >= 0.2 }";
    let world = World::new(&prob_world::service(mean));
    let mean = decided(&world, "Mean", StatisticalMethod::Okamoto);
    assert_eq!(mean.decision, Decision::Accepted);
    // `N = ⌈ln 10 / (2 · 1/100)⌉`.
    assert_eq!(mean.tests[0].samples, 116);
    // FR-192-AC-6: a mean of a fraction carries no `quantile`.
    assert_eq!(mean.quantile, None);
    let healthy = "probabilistic Up using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.1, beta 0.1, indifference 0.1 \
         { long_run_fraction holds(n.healthy) >= 0.3 }";
    let world = World::new(&prob_world::health(
        "self.healthy = (not fault)",
        "true: 1, false: 1",
        false,
        healthy,
    ));
    let long_run = decided(
        &world,
        "Up",
        StatisticalMethod::Regenerative { min_cycles: 10 },
    );
    assert_eq!(long_run.decision, Decision::Accepted);
    let estimate = long_run.estimate.as_ref().expect("a ratio estimate");
    let (low, high) = long_run.interval.as_ref().expect("a regenerative interval");
    assert!(
        !fixture_less(low, &ratio(3, 10))
            && fixture_less(low, estimate)
            && fixture_less(estimate, high),
        "{low:?} {estimate:?} {high:?}"
    );
    assert!(long_run.tests[0].samples >= 10, "min_cycles cycles closed");
    assert!(long_run.witnesses.is_empty());
    // FR-192-AC-6: a long-run fraction carries no `quantile`.
    assert_eq!(long_run.quantile, None);
    for workers in [2, 4, 64] {
        let parallel = completed(run_workers(
            &world,
            "Up",
            StatisticalMethod::Regenerative { min_cycles: 10 },
            StatisticalLimits::default(),
            DEFAULT_MAX_WITNESSES,
            workers,
        ));
        assert_eq!(parallel, long_run, "workers={workers}");
    }
}

/// A chain that leaves its start state for good has no long-run fraction the
/// cycles back to that state can estimate: here `healthy` holds until the
/// first fault, one tick in a thousand, and never again, so its long-run
/// fraction is 0, while about nine runs in ten close 100 clean cycles first.
#[trace("TC-625", "FR-190-AC-4")]
#[test]
fn a_long_run_claim_over_a_chain_that_leaves_its_start_is_not_accepted() {
    let claim = "probabilistic Up using ev on M over (n: M::Node) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { long_run_fraction holds(n.healthy) >= 0.9 }";
    let world = World::new(&prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 999",
        false,
        claim,
    ));
    let outcome = run(
        &world,
        "Up",
        StatisticalMethod::Regenerative { min_cycles: 100 },
        StatisticalLimits::default(),
        DEFAULT_MAX_WITNESSES,
    )
    .expect("the request is checked");
    assert!(
        matches!(outcome, StatisticalOutcome::Stopped { .. }),
        "{outcome:?}"
    );
}

/// A declaration that the servers `a` and `b` of `Service` are interchangeable.
fn interchangeable() -> Vec<SymmetryDeclaration> {
    vec![SymmetryDeclaration {
        population: DeclarationKey {
            package: "test/service".to_owned(),
            node: "ix://test/service/servers".to_owned(),
        },
        classes: vec![vec!["a".to_owned(), "b".to_owned()]],
    }]
}

fn busy_claim() -> String {
    "probabilistic Busy using ev on M over (s: M::Server) under Steady on origin \
     with alpha 0.1, beta 0.1, indifference 0.1 \
     { probability >= 0.5 [ eventually[0,10] holds(s.phase = 1) ] }"
        .to_owned()
}

/// Checks FR-189-AC-3 (TC-624 step 3), the symmetry clause: two servers
/// that a declaration makes interchangeable, from one initial state, run
/// one test, with `α' = α` where two pairs would run two; without the
/// declaration, or over a population not declared `symmetric`, they run two,
/// and a declaration the population does not admit is refused.
#[trace("TC-624", "FR-189-AC-3")]
#[test]
fn two_symmetric_servers_run_one_test() {
    let claim = busy_claim();
    let symmetric = World::symmetric_objects(&prob_world::service(&claim), &["a", "b"]);
    fn request(world: &World, symmetry: Vec<SymmetryDeclaration>) -> StatisticalRequest<'_> {
        StatisticalRequest {
            workers: 1,
            subject: world.subject(),
            claim: world.claim("Busy"),
            method: StatisticalMethod::Okamoto,
            seed: 7,
            sampler: sampler(),
            limits: StatisticalLimits::default(),
            max_witnesses: DEFAULT_MAX_WITNESSES,
            symmetry,
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        }
    }
    let verdict = completed(check_statistical(
        request(&symmetric, interchangeable()),
        &mut crate::route::TestRoot::new().exec(),
    ));
    assert_eq!(verdict.basis.tests, 1);
    assert_eq!(verdict.tests.len(), 1);
    assert_eq!(verdict.basis.alpha_per_test, ratio(1, 10));
    // Okamoto at `m = 1`: `N = ⌈ln 10 / (2 · 1/100)⌉`.
    assert_eq!(verdict.tests[0].samples, 116);

    let plain = completed(check_statistical(
        request(&symmetric, Vec::new()),
        &mut crate::route::TestRoot::new().exec(),
    ));
    assert_eq!(plain.basis.tests, 2);
    assert_eq!(plain.basis.alpha_per_test, ratio(1, 20));

    let ordinary = World::with_objects(&prob_world::service(&claim), &["a", "b"]);
    let refusal = check_statistical(
        request(&ordinary, interchangeable()),
        &mut crate::route::TestRoot::new().exec(),
    );
    let Err(refusal) = refusal else {
        panic!("a population not declared symmetric is refused: {refusal:?}");
    };
    assert!(matches!(
        refusal,
        StatisticalRefusal::Symmetry(SymmetryRefusal::NotSymmetric { declaration: 0, .. })
    ));
    assert!(matches!(
        settle_statistical_refusal(refusal, TestRoot::new().exec().route()),
        Err(fsl_replay::settle::UnsettledRefusal::Symmetry)
    ));
}

/// Checks FR-189-AC-3's symmetry clause under each workload: workload
/// weights are per operation, so two interchangeable servers run `m = 1`
/// both under a workload that weights each operation equally and under one
/// whose operation weights differ from one another.
#[trace("TC-624", "FR-189-AC-3")]
#[test]
fn two_symmetric_servers_run_one_test_under_any_operation_weights() {
    let claims = |workload: &str| {
        format!(
            "workload Skew on M {{ weight Server::request = 3; weight Server::attempt = 1; \
                 weight Server::reset = 2; }}\n\
             probabilistic Busy using ev on M over (s: M::Server) under {workload} on origin \
             with alpha 0.1, beta 0.1, indifference 0.1 \
             {{ probability >= 0.5 [ eventually[0,10] holds(s.phase = 1) ] }}"
        )
    };
    for workload in ["Steady", "Skew"] {
        let world = World::symmetric_objects(&prob_world::service(&claims(workload)), &["a", "b"]);
        let verdict = completed(check_statistical(
            StatisticalRequest {
                workers: 1,
                subject: world.subject(),
                claim: world.claim("Busy"),
                method: StatisticalMethod::Okamoto,
                seed: 7,
                sampler: sampler(),
                limits: StatisticalLimits::default(),
                max_witnesses: DEFAULT_MAX_WITNESSES,
                symmetry: interchangeable(),
                timed_sampling: fsl_replay::statistical::TimedSampling::default(),
            },
            &mut crate::route::TestRoot::new().exec(),
        ));
        assert_eq!(verdict.basis.tests, 1, "{workload}");
        assert_eq!(verdict.tests.len(), 1, "{workload}");
    }
}

/// Checks FR-189-AC-3's symmetry clause across initial states: two initial
/// states that are images of each other under the class (`a` busy and `b`
/// idle, then the reverse), with an `over` binding, are four pairs in two
/// orbits, `(s1, a) ~ (s2, b)` and `(s1, b) ~ (s2, a)`. EN-4 runs `m = 2`
/// tests, each on the least pair of its orbit, so both start at the same
/// initial state and differ by binding; without the declaration it runs four.
#[trace("TC-624", "FR-189-AC-3")]
#[test]
fn mirrored_initial_states_merge_into_two_orbits() {
    let state =
        |phase: i64| json!({"phase": {"integer": phase.to_string()}, "attempts": {"integer": "0"}});
    let mirrored = [
        json!({"objects": {"a": state(1), "b": state(0)}}),
        json!({"objects": {"a": state(0), "b": state(1)}}),
    ];
    let world =
        World::symmetric_with_initials(&prob_world::service(&busy_claim()), &["a", "b"], &mirrored);
    let run = |symmetry| {
        completed(check_statistical(
            StatisticalRequest {
                workers: 1,
                subject: world.subject(),
                claim: world.claim("Busy"),
                method: StatisticalMethod::Okamoto,
                seed: 7,
                sampler: sampler(),
                limits: StatisticalLimits::default(),
                max_witnesses: DEFAULT_MAX_WITNESSES,
                symmetry,
                timed_sampling: fsl_replay::statistical::TimedSampling::default(),
            },
            &mut crate::route::TestRoot::new().exec(),
        ))
    };
    let merged = run(interchangeable());
    assert_eq!(merged.basis.tests, 2);
    assert_eq!(merged.basis.alpha_per_test, ratio(1, 20));
    let [first, second] = &merged.tests[..] else {
        panic!("two tests: {:?}", merged.tests);
    };
    assert_eq!(first.initial, second.initial);
    let keys: Vec<&str> = [first, second]
        .iter()
        .map(|test| test.binding.as_ref().expect("a binding").key.as_str())
        .collect();
    assert_eq!(keys, ["a", "b"]);
    let plain = run(Vec::new());
    assert_eq!(plain.basis.tests, 4);
}

/// FR-189 "Inputs": the sampler is checked by identity before any draw.
#[trace("TC-624")]
#[test]
fn another_sampler_is_refused() {
    let world = service();
    let other = DefinitionRef::new("agent-ix", "filament.simulation.other/v1").expect("valid");
    let refusal = check_statistical(
        StatisticalRequest {
            workers: 1,
            subject: world.subject(),
            claim: world.claim("P95"),
            method: StatisticalMethod::Okamoto,
            seed: 7,
            sampler: other.clone(),
            limits: StatisticalLimits::default(),
            max_witnesses: DEFAULT_MAX_WITNESSES,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    );
    match refusal {
        Err(StatisticalRefusal::GeneratorMismatch { supplied }) => assert_eq!(supplied, other),
        actual => panic!("expected generator mismatch, got {actual:?}"),
    };
}

/// FR-189 "Per sample" and FR-126's closure at a terminal state (ADR-018
/// SM-4): over `Process`, terminal once `done`, `always[0,3]` of a
/// tautology fails on every sample that reaches `done` before the window's
/// last position, as EN-5's product closes it with the false extension, so its
/// probability is `(3/4)^2 = 9/16`. A sample that reaches the terminal state
/// stops there with no stutter step.
#[trace("TC-624")]
#[test]
fn a_bounded_event_closes_at_a_terminal_state() {
    let claim = "probabilistic Live using ev on M over (p: M::Proc) under Even on origin \
         with alpha 0.1, beta 0.1, indifference 0.1 \
         { probability >= 0.7 [ always[0,3] holds(p.done or not p.done) ] }";
    let world = World::new(&prob_world::process(claim));
    let verdict = completed(run(
        &world,
        "Live",
        StatisticalMethod::Okamoto,
        StatisticalLimits::default(),
        u32::MAX,
    ));
    assert_eq!(verdict.decision, Decision::Rejected);
    let estimate = verdict.estimate.as_ref().expect("an estimate");
    let exact = ratio(9, 16);
    assert!(
        !fixture_less(&ratio(1, 10), &fixture_sub(estimate, &exact))
            && !fixture_less(&ratio(1, 10), &fixture_sub(&exact, estimate)),
        "{estimate:?}"
    );
    assert!(!verdict.witnesses.is_empty());
    for witness in &verdict.witnesses {
        assert_eq!(witness.value, WitnessValue::Event(false));
        assert!(witness.steps.len() <= 2, "{:?}", witness.steps);
        let last = witness.steps.last().expect("a step to the terminal state");
        assert!(matches!(last.transition, TransitionId::Operation(_)));
        assert!(
            matches!(last.random[..], [Value::Boolean(true)]),
            "the flip ends it"
        );
    }
}

/// A probability bound over an `accumulate` measure that never activates:
/// PF-3's probability is over every behaviour, so each sample is counted, on
/// the side that violates the bound: `>= 1/2` is Rejected with estimate 0 and
/// `<= 1/2` Rejected with estimate 1.
#[trace("TC-624")]
#[test]
fn an_unactivated_measure_under_a_probability_bound_counts_against_it() {
    let never = |name: &str, op: &str| {
        format!(
            "probabilistic {name} using ev on M over (s: M::Server) under Steady on origin \
             with alpha 0.1, beta 0.1, indifference 0.1 \
             {{ probability {op} 0.5 [ accumulate duration from holds(s.phase = 1 and s.phase = 2) \
             until holds(s.phase = 2) within 10 <= 5 ] }}\n"
        )
    };
    let world = World::new(&prob_world::service(&format!(
        "{}{}",
        never("Least", ">="),
        never("Most", "<=")
    )));
    for (claim, estimate) in [("Least", 0), ("Most", 1)] {
        let verdict = decided(&world, claim, StatisticalMethod::Okamoto);
        assert_eq!(verdict.decision, Decision::Rejected, "{claim}");
        assert_eq!(verdict.tests[0].samples, 116, "{claim}");
        assert_eq!(verdict.estimate, Some(ratio(estimate, 1)), "{claim}");
    }
}

/// A weighted fraction whose window has total weight 0 divides 0 by 0: the
/// sample is undefined at the window's last position (ADR-018 UE-1), which
/// rejects its test and is kept as the undefined witness (ADR-024 SV-11).
#[trace("TC-624")]
#[test]
fn a_weightless_fraction_is_an_undefined_sample() {
    let claim = "probabilistic Weightless using ev on M over (s: M::Server) under Steady \
         on origin with alpha 0.1, beta 0.1, indifference 0.1 \
         { mean of (fraction holds(s.phase = 0) over [0, 0] weighted by duration) >= 0.5 }";
    let world = World::new(&prob_world::service(claim));
    let verdict = decided(&world, "Weightless", StatisticalMethod::Okamoto);
    assert_eq!(verdict.decision, Decision::Rejected);
    let undefined = verdict.tests[0].undefined.as_ref().expect("undefined");
    assert_eq!(
        (undefined.trace, undefined.evaluation.site.position),
        (0, 0)
    );
    assert_eq!(
        undefined.evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    assert!(matches!(
        undefined.evaluation.site.locus,
        UndefinedLocus::ClaimPredicate(ClaimPredicate::Target)
    ));
    assert_eq!(
        verdict.witnesses[0].value,
        WitnessValue::Undefined(
            undefined
                .evaluation
                .copy_within(fixture_bounds(), fixture_storage())
                .unwrap()
        )
    );
}

/// FR-189 "Per sample": a weighted fraction draws `h + 1` steps, since the
/// step that leaves a position weighs it. Over `[0, 1]` of `Service` the
/// walk is `request` (weight 0) then `attempt` (weight `d`, the duration):
/// position 1 (`Busy`) is weighed only by the second step, the one leaving
/// the window's last position. Drawing `h` steps would leave total weight 0
/// and every sample undefined; drawing `h + 1` makes every sample exactly
/// `d / d = 1`.
#[trace("TC-624", "FR-189-AC-1")]
#[test]
fn a_weighted_fraction_draws_the_step_leaving_its_last_position() {
    let claim = "probabilistic Leaving using ev on M over (s: M::Server) under Steady \
         on origin with alpha 0.1, beta 0.1, indifference 0.1 \
         { mean of (fraction holds(s.phase = 1) over [0, 1] weighted by duration) >= 0.5 }";
    let world = World::new(&prob_world::service(claim));
    let verdict = decided(&world, "Leaving", StatisticalMethod::Okamoto);
    assert_eq!(verdict.decision, Decision::Accepted);
    assert_eq!(verdict.tests[0].undefined, None);
    assert_eq!(verdict.estimate, Some(ratio(1, 1)));
}

/// Residence intervals are [0, 1], [1, 4], whether the next transition
/// crosses 4 or the position at 1 begins an idle tail.
#[trace("FR-254-AC-3", "FSpec-FR-407-AC-19", "FSpec-FR-407-AC-20")]
#[test]
fn delay_fractions_clip_crossing_steps_and_idle_tails() {
    for (name, delay, predicate, expected) in [
        ("Crossing", Some(5), "c.phase = 1", ratio(3, 4)),
        ("AtEnd", Some(3), "c.phase = 1", ratio(3, 4)),
        ("Idle", None, "c.phase = 0", ratio(1, 4)),
    ] {
        let reply = delay.map_or_else(String::new, |delay| {
            format!(
                "pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::reply ~ discrete {{ {delay} ms: 1 }};\n"
            )
        });
        let operations: &[(&str, &[&str])] = if delay.is_some() {
            &[("send", &["phase"]), ("reply", &["phase"])]
        } else {
            &[("send", &["phase"])]
        };
        let reply_weight = if delay.is_some() {
            "weight Call::reply = 1;"
        } else {
            ""
        };
        let declarations = format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             delay M::Call::send ~ discrete {{ 1 ms: 1 }};\n\
             {reply}\n\
             workload Even on M {{ weight Call::send = 1; {reply_weight} }}\n\
             probabilistic {name} using ev on M over (c: M::Call) under Even on origin\n\
                 with alpha 0.4, beta 0.4, indifference 0.05\n\
                 {{ mean of (fraction holds({predicate}) over [0, 4 ms] weighted by delay) >= 0.5 }}\n"
        );
        let world = timed_world_with(operations, &declarations);
        let run = || {
            completed(run_timed_method(
                &world,
                name,
                StatisticalMethod::Okamoto,
                7,
                fsl_replay::statistical::TimedSampling::default(),
                1,
            ))
        };
        let verdict = run();
        assert_eq!(verdict.estimate, Some(expected), "{name}");
        assert_eq!(verdict, run(), "{name}: seeded repeat");
        let stopped = run_timed_method(
            &world,
            name,
            StatisticalMethod::Okamoto,
            7,
            fsl_replay::statistical::TimedSampling {
                q: 64,
                max_sample_steps: 0,
            },
            1,
        )
        .expect("the delay fraction honors the step budget");
        assert!(
            matches!(
                &stopped,
                StatisticalOutcome::Stopped {
                    stop: StatisticalStop::Stopped(stop),
                    ..
                } if stop.bound == Some(0)
            ),
            "{name}: {stopped:?}"
        );
    }
}

/// Checks FR-189-AC-3's first clause (TC-624 step 3): a `Service` with two
/// initial states runs `m = 2` tests, each with `α' = β' = 1/200`, sample
/// `i` of test `j` at trace index `2i + j`.
#[trace("TC-624")]
#[test]
fn two_initial_states_run_two_interleaved_tests() {
    let model = prob_world::service(&p95("Two", 2));
    let busy = serde_json::json!({"phase": {"integer": "1"}, "attempts": {"integer": "0"}});
    let world = World::with_initials(&model, &[model.initial.clone(), busy]);
    let verdict = completed(run(
        &world,
        "Two",
        StatisticalMethod::Okamoto,
        StatisticalLimits::default(),
        u32::MAX,
    ));
    assert_eq!(verdict.basis.tests, 2);
    assert_eq!(verdict.basis.alpha_per_test, ratio(1, 200));
    assert_eq!(verdict.basis.beta_per_test, ratio(1, 200));
    for (j, test) in (0_u64..).zip(&verdict.provenance.tests) {
        assert_eq!(u64::from(test.initial), j);
        assert_eq!((test.traces.first, test.traces.step), (j, 2));
    }
    assert!(verdict.witnesses.iter().any(|witness| witness.test == 1));
    for witness in &verdict.witnesses {
        assert_eq!(witness.trace % 2, u64::from(witness.test));
    }
}

/// FR-410, FR-413: a `quantile q of M >= c` claim written from source keeps
/// its own `greater-or-equal`, its threshold `c` and its level `q`, not the
/// strict probability bound it reduces to.
#[trace("TC-627", "FR-192-AC-2")]
#[test]
fn an_at_least_quantile_claim_writes_its_own_bound_with_its_level() {
    let claim = "probabilistic AtLeast using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.5 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) >= 2 }";
    let world = World::new(&prob_world::service(claim));
    let verdict = decided(&world, "AtLeast", StatisticalMethod::Okamoto);
    assert_eq!(
        serde_json::to_value(
            fsl_replay::shared_wire::ProbabilisticBound::of_verdict(
                &verdict.bound,
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
        )
        .expect("writes"),
        json!({"type": "quantile", "comparison": "greater-or-equal",
            "threshold": {"numerator": "2", "denominator": "1"},
            "level": {"numerator": "1", "denominator": "2"}})
    );
}

/// A two-phase model over `Call` (`phase` 0 is `Up`, 1 is `Down`) whose
/// steps each take `up` and `down` milliseconds, with `reset` the effect on
/// the clock `x` that each step writes.
fn up_down_declarations(up: u32, down: u32, claims: &str) -> String {
    format!(
        "pre Fall using v on M::Call::fall {{ self.phase = 0 }}\n\
         post Fell using v on M::Call::fall {{ self.phase = 1 and self.x = 0 ms }}\n\
         delay M::Call::fall ~ discrete {{ {up} ms: 1 }};\n\
         pre Rise using v on M::Call::rise {{ self.phase = 1 }}\n\
         post Rose using v on M::Call::rise {{ self.phase = 0 and self.x = 0 ms }}\n\
         delay M::Call::rise ~ discrete {{ {down} ms: 1 }};\n\
         workload Even on M {{ weight Call::fall = 1; weight Call::rise = 1; }}\n\
         {claims}"
    )
}

fn up_down_world(up: u32, down: u32, claims: &str) -> crate::timed_world::World {
    timed_world_with(
        &[("fall", &["phase", "x"]), ("rise", &["phase", "x"])],
        &up_down_declarations(up, down, claims),
    )
}

const UP_DOWN_CONFIDENCE: &str = "with alpha 0.1, beta 0.1, indifference 0.05";

/// FSpec FR-420-AC-9, FR-408-AC-20: `Up` lasts 1 ms and `Down` 3 ms with the
/// one clock reset by each step, so every regeneration cycle has `Y = 1` and
/// `L = 4`. The delay-weighted fraction is `1/4`, the unweighted one `1/2`;
/// `>= 1/5` is accepted and `>= 1/3` rejected, with coverage `asymptotic`.
#[trace(
    "FSpec-TC-374",
    "FSpec-FR-420-AC-9",
    "FSpec-FR-408-AC-20",
    "FSpec-FR-420-AC-10"
)]
#[test]
fn a_delay_weighted_long_run_fraction_weighs_each_cycle_by_its_delays() {
    let claims = format!(
        "probabilistic Low using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 0) weighted by delay >= rational(1, 5) }}\n\
         probabilistic High using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 0) weighted by delay >= rational(1, 3) }}\n\
         probabilistic Plain using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 0) >= rational(2, 5) }}\n"
    );
    let world = up_down_world(1, 3, &claims);
    let method = StatisticalMethod::Regenerative { min_cycles: 5 };
    let mut estimates = Vec::new();
    for (name, decision) in [
        ("Low", Decision::Accepted),
        ("High", Decision::Rejected),
        ("Plain", Decision::Accepted),
    ] {
        let verdict = completed(run_timed_method(
            &world,
            name,
            method,
            7,
            fsl_replay::statistical::TimedSampling::default(),
            1,
        ));
        assert_eq!(verdict.decision, decision, "{name}");
        assert_eq!(
            verdict.basis.coverage,
            fsl_replay::statistical::Coverage::Asymptotic,
            "{name}"
        );
        let (low, high) = verdict.interval.as_ref().expect("an interval");
        let estimate = verdict.estimate.as_ref().expect("an estimate");
        assert!(
            fixture_less(low, estimate) && fixture_less(estimate, high),
            "{name}: positive half-width"
        );
        estimates.push(estimate.fixture_copy());
    }
    assert_eq!(estimates[0], ratio(1, 4));
    assert_eq!(estimates[1], ratio(1, 4));
    assert_eq!(estimates[2], ratio(1, 2));
    // Each run recomputes from its seed with its delays: a repeat of the same
    // request gives the same verdict, cycle count and step count.
    let again = || {
        completed(run_timed_method(
            &world,
            "Low",
            method,
            7,
            fsl_replay::statistical::TimedSampling::default(),
            1,
        ))
    };
    assert_eq!(again(), again());
}

/// FSpec FR-420-AC-10: the return to the initial discrete state after the
/// first of two tied steps, with the second still pending, is not a
/// regeneration point. `p` resets the clock without changing the discrete
/// state and ties with `q`; when `p` goes first its post state equals the
/// initial key with `q` pending, and a cut there would give one-step
/// cycles. Every cycle is `q, r` or `p, q, r`: at least two steps.
#[trace("FSpec-TC-374", "FSpec-FR-420-AC-10")]
#[test]
fn a_return_with_a_tied_step_pending_cuts_no_cycle() {
    let claims = format!(
        "pre P using v on M::Call::p {{ not self.retried }}\n\
         post Pd using v on M::Call::p {{ self.x = 0 ms }}\n\
         delay M::Call::p ~ discrete {{ 1 ms: 1 }};\n\
         pre Q using v on M::Call::q {{ not self.retried }}\n\
         post Qd using v on M::Call::q {{ self.retried = true }}\n\
         delay M::Call::q ~ discrete {{ 1 ms: 1 }};\n\
         pre R using v on M::Call::r {{ self.retried }}\n\
         post Rd using v on M::Call::r {{ self.retried = false and self.x = 0 ms }}\n\
         delay M::Call::r ~ discrete {{ 1 ms: 1 }};\n\
         workload Even on M {{ weight Call::p = 1; weight Call::q = 1; weight Call::r = 1; }}\n\
         probabilistic Tie using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.retried) weighted by delay >= rational(1, 10) }}\n"
    );
    let world = timed_world_with(
        &[("p", &["x"]), ("q", &["retried"]), ("r", &["retried", "x"])],
        &claims,
    );
    let verdict = completed(run_timed_method(
        &world,
        "Tie",
        StatisticalMethod::Regenerative { min_cycles: 200 },
        3,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    ));
    assert_eq!(verdict.decision, Decision::Accepted);
    assert!(
        verdict.basis.draws >= 2 * verdict.basis.samples,
        "{} steps over {} cycles: a cycle was cut with a tied step pending",
        verdict.basis.draws,
        verdict.basis.samples
    );
}

/// FSpec FR-420-AC-19: a time-locked state reached by a delay-weighted
/// long-run behaviour counts 0 in numerator and denominator: the estimate is
/// 0 and `>= 1/10` is rejected, with no `time-locked-sample` result.
#[trace("FSpec-TC-374", "FSpec-FR-420-AC-11", "FSpec-FR-420-AC-19")]
#[test]
fn a_time_locked_long_run_behaviour_counts_zero() {
    let claims = format!(
        "pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Went using v on M::Call::go {{ self.phase = 1 }}\n\
         delay M::Call::go ~ discrete {{ 1 ms: 1 }};\n\
         time invariant Deadline when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
         workload Even on M {{ weight Call::go = 1; }}\n\
         probabilistic Locked using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 10) }}\n"
    );
    let world = timed_world_with(&[("go", &["phase"])], &claims);
    let outcome = run_timed_method(
        &world,
        "Locked",
        StatisticalMethod::Regenerative { min_cycles: 5 },
        3,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    )
    .expect("the run ends with an outcome");
    let verdict = completed(Ok(outcome));
    assert_eq!(
        (verdict.estimate, verdict.decision),
        (Some(ratio(0, 1)), Decision::Rejected)
    );
}

/// FSpec FR-420-AC-19 (TC-374 ST-15): the unweighted long-run fraction of the
/// same locked model is read the same way: each locked behaviour counts 0 in
/// numerator and denominator, never the unweighted fall-back, so the estimate
/// is 0 and `>= 1/10` is rejected.
#[trace("FSpec-TC-374", "FSpec-FR-420-AC-19")]
#[test]
fn an_unweighted_long_run_over_a_time_lock_counts_zero() {
    let claims = format!(
        "pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Went using v on M::Call::go {{ self.phase = 1 }}\n\
         delay M::Call::go ~ discrete {{ 1 ms: 1 }};\n\
         time invariant Deadline when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
         workload Even on M {{ weight Call::go = 1; }}\n\
         probabilistic Locked using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 1) >= rational(1, 10) }}\n"
    );
    let world = timed_world_with(&[("go", &["phase"])], &claims);
    let outcome = run_timed_method(
        &world,
        "Locked",
        StatisticalMethod::Regenerative { min_cycles: 5 },
        3,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    )
    .expect("the run ends with an outcome");
    let verdict = completed(Ok(outcome));
    assert_eq!(
        (verdict.estimate, verdict.decision),
        (Some(ratio(0, 1)), Decision::Rejected)
    );
}

/// FSpec FR-420-AC-19: a reward-weighted long-run fraction counts a locked
/// behaviour 0 as well: the estimate is 0 and `>= 1/10` is rejected.
#[trace("FSpec-TC-374", "FSpec-FR-420-AC-19")]
#[test]
fn a_reward_weighted_long_run_over_a_time_lock_counts_zero() {
    let claims = format!(
        "pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Went using v on M::Call::go {{ self.phase = 1 }}\n\
         delay M::Call::go ~ discrete {{ 1 ms: 1 }};\n\
         time invariant Deadline when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
         reward cost on M::Call::go = 1;\n\
         workload Even on M {{ weight Call::go = 1; }}\n\
         probabilistic Locked using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 1) weighted by cost >= rational(1, 10) }}\n"
    );
    let world = timed_world_with(&[("go", &["phase"])], &claims);
    let outcome = run_timed_method(
        &world,
        "Locked",
        StatisticalMethod::Regenerative { min_cycles: 5 },
        3,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    )
    .expect("the run ends with an outcome");
    let verdict = completed(Ok(outcome));
    assert_eq!(
        (verdict.estimate, verdict.decision),
        (Some(ratio(0, 1)), Decision::Rejected)
    );
}

/// FSpec FR-420-AC-10: a return to the initial discrete state with a clock
/// above 0 is not a regeneration point. Only the step `Z` to `A` resets the
/// clock, so every cycle contains the full `A`, `B`, `Z` run: at least three
/// positions. A model whose steps never reset the clock never returns to the
/// initial key and stops at `max_cycle_steps`.
#[trace("FSpec-TC-374", "FSpec-FR-420-AC-10", "FSpec-FR-408-AC-20")]
#[test]
fn only_a_return_with_every_clock_at_its_initial_value_cuts_a_cycle() {
    let loop_model = |reset: &str| {
        format!(
            "pre Ab using v on M::Call::ab {{ self.phase = 0 }}\n\
             post Abd using v on M::Call::ab {{ self.phase = 1 }}\n\
             delay M::Call::ab ~ discrete {{ 1 ms: 1 }};\n\
             pre Ba using v on M::Call::ba {{ self.phase = 1 }}\n\
             post Bad using v on M::Call::ba {{ self.phase = 0 }}\n\
             delay M::Call::ba ~ discrete {{ 1 ms: 1 }};\n\
             pre Bz using v on M::Call::bz {{ self.phase = 1 }}\n\
             post Bzd using v on M::Call::bz {{ self.phase = 2 }}\n\
             delay M::Call::bz ~ discrete {{ 1 ms: 1 }};\n\
             pre Za using v on M::Call::za {{ self.phase = 2 }}\n\
             post Zad using v on M::Call::za {{ self.phase = 0{reset} }}\n\
             delay M::Call::za ~ discrete {{ 1 ms: 1 }};\n\
             workload Even on M {{ weight Call::ab = 1; weight Call::ba = 1; \
             weight Call::bz = 1; weight Call::za = 1; }}\n\
             probabilistic Loop using ev on M over (c: M::Call) under Even on origin \
             {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 2) weighted by delay >= rational(1, 10) }}\n"
        )
    };
    let operations: &[(&str, &[&str])] = &[
        ("ab", &["phase", "x"]),
        ("ba", &["phase", "x"]),
        ("bz", &["phase", "x"]),
        ("za", &["phase", "x"]),
    ];
    let resetting = timed_world_with(operations, &loop_model(" and self.x = 0 ms"));
    let verdict = completed(run_timed_method(
        &resetting,
        "Loop",
        StatisticalMethod::Regenerative { min_cycles: 200 },
        3,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    ));
    assert_eq!(verdict.decision, Decision::Accepted);
    assert!(
        verdict.basis.draws >= 3 * verdict.basis.samples,
        "{} steps over {} cycles: a cycle was cut before its clock reset",
        verdict.basis.draws,
        verdict.basis.samples
    );
    let never = timed_world_with(operations, &loop_model(""));
    let limits = StatisticalLimits {
        max_cycle_steps: 50,
        ..StatisticalLimits::default()
    };
    let stopped = run_timed_method_with_limits(
        &never,
        "Loop",
        StatisticalMethod::Regenerative { min_cycles: 5 },
        3,
        fsl_replay::statistical::TimedSampling::default(),
        limits,
        1,
    )
    .expect("the run ends with a stop");
    assert!(
        matches!(
            &stopped,
            StatisticalOutcome::Stopped {
                stop: StatisticalStop::Stopped(stop),
                ..
            } if stop.setting == Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxCycleSteps).setting())
                && stop.bound == Some(50)
        ),
        "{stopped:?}"
    );
}

/// FSpec FR-420-AC-11: the initial state moves with weight 1 to a terminal
/// state where `P` holds and with weight 1 to one where it does not. A
/// behaviour that terminates has long-run fraction 1 or 0, the estimate is the
/// mean of those limits over Okamoto's `N` behaviours, `>= 1/4` is accepted
/// and `>= 3/4` rejected.
#[trace("FSpec-TC-374", "FSpec-FR-420-AC-11")]
#[test]
fn a_terminating_delay_weighted_behaviour_takes_the_limit_of_its_idle_tail() {
    let claims = format!(
        "pre Yes using v on M::Call::yes {{ self.phase = 0 }}\n\
         post Yesd using v on M::Call::yes {{ self.phase = 1 }}\n\
         delay M::Call::yes ~ discrete {{ 1 ms: 1 }};\n\
         pre No using v on M::Call::no {{ self.phase = 0 }}\n\
         post Nod using v on M::Call::no {{ self.phase = 2 }}\n\
         delay M::Call::no ~ discrete {{ 1 ms: 1 }};\n\
         workload Even on M {{ weight Call::yes = 1; weight Call::no = 1; }}\n\
         probabilistic Low using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 4) }}\n\
         probabilistic High using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 1) weighted by delay >= rational(3, 4) }}\n"
    );
    let world = timed_world_with(&[("yes", &["phase"]), ("no", &["phase"])], &claims);
    let method = StatisticalMethod::Regenerative { min_cycles: 5 };
    for (name, decision) in [("Low", Decision::Accepted), ("High", Decision::Rejected)] {
        let verdict = completed(run_timed_method(
            &world,
            name,
            method,
            11,
            fsl_replay::statistical::TimedSampling::default(),
            1,
        ));
        assert_eq!(verdict.decision, decision, "{name}");
        let estimate = verdict.estimate.as_ref().expect("an estimate");
        assert!(
            fixture_less(&ratio(2, 5), estimate) && fixture_less(estimate, &ratio(3, 5)),
            "{name}: the mean of the limits 1 and 0 is near 1/2, not {estimate:?}"
        );
        let (low, high) = verdict.interval.as_ref().expect("an interval");
        let half = fixture_mul(&fixture_sub(high, low), &ratio(1, 2));
        assert_eq!(
            half,
            ratio(1, 20),
            "{name}: the fixed-sample half-width is iota"
        );
        assert!(verdict.basis.samples > 1, "{name}: N behaviours were drawn");
    }
}

/// FSpec FR-420-AC-11: a cycle of total delay 0 adds nothing to the
/// denominator, and a run whose every cycle has total delay 0 takes the
/// unweighted fraction over positions.
#[trace("FSpec-TC-374", "FSpec-FR-420-AC-11")]
#[test]
fn a_run_of_zero_delay_cycles_takes_the_unweighted_fraction() {
    let claims = format!(
        "probabilistic Zero using ev on M over (c: M::Call) under Even on origin \
         {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 0) weighted by delay >= rational(2, 5) }}\n"
    );
    let world = timed_world_with(
        &[("fall", &["phase", "x"]), ("rise", &["phase", "x"])],
        &up_down_declarations(0, 0, &claims),
    );
    let verdict = completed(run_timed_method(
        &world,
        "Zero",
        StatisticalMethod::Regenerative { min_cycles: 5 },
        5,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    ));
    assert_eq!(verdict.decision, Decision::Accepted);
    assert_eq!(verdict.estimate, Some(ratio(1, 2)));
}

/// FSpec FR-407 "Time windows": a delay adds no position. The sampled and the
/// exact route read the same hand-computed value on each one-behaviour model,
/// the exact one over the region route FR-204-AC-47 states.
/// `send` is the only step. At 5 ms and 6 ms it lands after the window; at
/// 4 ms it is the position at 4 ms; under a time invariant the state after
/// `send` at 2 ms is not quiescent, so it has no stutter position either.
#[trace("FR-204-AC-47")]
#[test]
fn a_timed_formula_reads_no_position_inside_a_delay_on_either_route() {
    const HELD: &str = "time invariant Held when { self.phase = 1 } { self.x <= 10 ms }\n";
    let mut sampled = Vec::new();
    let mut exact = Vec::new();
    let mut expected = Vec::new();
    for (name, send_ms, invariant, formula, holds) in [
        (
            "Eventually",
            5,
            "",
            "eventually[4 ms, 4 ms] holds(c.phase = 0)",
            false,
        ),
        (
            "Always",
            5,
            "",
            "always[4 ms, 4 ms] holds(c.phase = 1)",
            true,
        ),
        (
            "Until",
            5,
            "",
            "holds(c.phase = 0) until[4 ms, 4 ms] holds(c.phase = 0)",
            false,
        ),
        (
            "Window",
            6,
            "",
            "eventually[3 ms, 5 ms] holds(c.phase = 0)",
            false,
        ),
        (
            "AtHorizon",
            4,
            "",
            "eventually[4 ms, 4 ms] holds(c.phase = 1)",
            true,
        ),
        (
            "Invariant",
            2,
            HELD,
            "eventually[4 ms, 4 ms] holds(c.phase = 1)",
            false,
        ),
    ] {
        let declarations = format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             delay M::Call::send ~ discrete {{ {send_ms} ms: 1 }};\n\
             {invariant}\
             workload Even on M {{ weight Call::send = 1; }}\n\
             probabilistic {name} using ev on M over (c: M::Call) under Even on origin\n\
                 with alpha 0.4, beta 0.4, indifference 0.05\n\
                 {{ probability >= 0.5 [ {formula} ] }}\n"
        );
        let world = timed_world_with(&[("send", &["phase"])], &declarations);
        let verdict = completed(run_timed_method(
            &world,
            name,
            StatisticalMethod::Okamoto,
            7,
            fsl_replay::statistical::TimedSampling::default(),
            1,
        ));
        sampled.push((
            name,
            verdict.estimate,
            verdict.decision == Decision::Accepted,
        ));
        exact.push((name, exact_outcome(&world, name)));
        expected.push((name, Some(ratio(i64::from(holds), 1)), holds));
    }
    assert_eq!(sampled, expected, "sampled route");
    // Every delay is given and every interval closed, and no window opens at
    // 0 ms, so FSpec FR-421 "Closed and strict conditions" reads each claim
    // over clock regions; ADR-038 builds that single-window region process
    // for given delays. Its value is the hand probability above, the same on
    // every idle-tail choice, so `>= 0.5` settles `proved` at 1 and
    // `refuted` at 0 (FR-416 "How claims read a time-lock"):
    // - Eventually: positions at 0 ms and 5 ms, none at 4 ms: 0, refuted.
    // - Always: no position at 4 ms, the `always` holds vacuously: 1, proved.
    // - Until: no position at 4 ms where the right operand holds: 0, refuted.
    // - Window: positions at 0 ms and 6 ms, none in [3 ms, 5 ms]: 0, refuted.
    // - AtHorizon: `send`'s post-state at 4 ms has `phase = 1`: 1, proved;
    //   its idle tail's stutters follow a positive delay, so after 4 ms.
    // - Invariant: the run ends in a time-lock at the 2 ms position, the
    //   last one it has, so none is stamped 4 ms: 0, refuted.
    //
    // A proof is the checker-accepted certificate's exact value 1; a
    // refutation is the one path, `send` after its given delay, that misses
    // the event with probability 1 (FR-204-AC-47).
    let exact_expected: Vec<_> = [
        ("Eventually", "refuted violation path-set 1 send@5/1"),
        ("Always", "proved certified 1/1"),
        ("Until", "refuted violation path-set 1 send@5/1"),
        ("Window", "refuted violation path-set 1 send@6/1"),
        ("AtHorizon", "proved certified 1/1"),
        ("Invariant", "refuted violation path-set 1 send@2/1"),
    ]
    .into_iter()
    .map(|(name, word)| (name, word.to_owned()))
    .collect();
    assert_eq!(exact, exact_expected, "exact route");
}

/// The exact route's outcome for the claim `name`, under a policy that
/// settles `proved` only on a checker-certified proof: the result word, then
/// for a proof its certification and exact value, and for a refutation its
/// category, evidence form, path count and first step with its delay in ms.
fn exact_outcome(world: &crate::timed_world::World, name: &str) -> String {
    let item = fsl_analyze::analyze::exact_probabilistic_item(
        fsl_foundation::RequestIndex::new(0),
        fsl_analyze::exact_probabilistic::ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim: crate::claims::claim_ref(world.package.checker_record(), name),
            limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        },
        crate::route::value_limits(),
    );
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = fsl_analyze::analyze::analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::RequireCertified,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    let outcome = serde_json::to_value(
        record
            .outcome_item(
                &world.package,
                &TestRoot::new().exec(),
                &mut output_admission,
            )
            .expect("a terminal record")
            .expect("the outcome item is written"),
    )
    .expect("the outcome serializes");
    let text = |value: &serde_json::Value| value.as_str().expect("a string").to_owned();
    let result = text(&outcome["result"]);
    match result.as_str() {
        "proved" => {
            let value = &outcome["basis"]["value"];
            format!(
                "proved {} {}/{}",
                text(&outcome["certification"]),
                text(&value["numerator"]),
                text(&value["denominator"])
            )
        }
        "refuted" => {
            let evidence = &outcome["counterexample"]["evidence"];
            let paths = evidence["paths"].as_array().expect("paths");
            let step = &paths[0][0];
            let delay = &step["delay"];
            let operation = text(&step["transition"]["operation"]);
            format!(
                "refuted {} {} {} {}@{}/{}",
                text(&outcome["category"]),
                text(&evidence["type"]),
                paths.len(),
                operation.rsplit('/').next().expect("a segment"),
                text(&delay["numerator"]),
                text(&delay["denominator"])
            )
        }
        _ => result,
    }
}

/// TC-709 step 5's fixtures: `send` moves `phase` 0 to 1 and, where `reply`
/// is given, moves it 1 to 2; `rewards` states `reward cost` declarations.
fn window_world(
    send_ms: u32,
    reply_ms: Option<u32>,
    rewards: &str,
    claim: &str,
) -> crate::timed_world::World {
    let mut operations: Vec<(&str, &[&str])> = vec![("send", &["phase"])];
    let mut reply = String::new();
    let mut reply_weight = "";
    if let Some(delay) = reply_ms {
        operations.push(("reply", &["phase"]));
        reply = format!(
            "pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::reply ~ discrete {{ {delay} ms: 1 }};\n"
        );
        reply_weight = "weight Call::reply = 1;";
    }
    timed_world_with(
        &operations,
        &format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             delay M::Call::send ~ discrete {{ {send_ms} ms: 1 }};\n\
             {reply}{rewards}\
             workload Even on M {{ weight Call::send = 1; {reply_weight} }}\n\
             {}",
            window_claim(claim)
        ),
    )
}

/// TC-709's `Tick` fixture: `time tick` with period 2 ms on `tick`, which is
/// enabled at `phase = 2` only.
fn tick_world(claim: &str) -> crate::timed_world::World {
    let body = format!(
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M tick M::Call::tick period 2 ms unit ms;\n\
         pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         pre Tick using v on M::Call::tick {{ self.phase = 2 }}\n\
         post Ticked using v on M::Call::tick {{ self.phase = 2 }}\n\
         workload Even on M {{ weight Call::send = 1; weight Call::tick = 1; }}\n\
         {}",
        window_claim(claim)
    );
    crate::timed_world::world(
        &crate::timed_world::document(&[], &[("send", &["phase"]), ("tick", &["phase"])]),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    )
}

fn window_claim(claim: &str) -> String {
    format!(
        "probabilistic Probe using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.05\n\
             {{ {claim} }}\n"
    )
}

fn probe(world: &crate::timed_world::World) -> StatisticalOutcome {
    run_timed_method(
        world,
        "Probe",
        StatisticalMethod::Okamoto,
        7,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    )
    .expect("the claim runs")
}

/// The estimate, as a fraction, and whether the claim is accepted.
fn measured(world: &crate::timed_world::World) -> (Option<Rational>, Decision) {
    let verdict = completed(Ok(probe(world)));
    (verdict.estimate, verdict.decision)
}

const COSTS: &str = "reward cost on M::Call::send = 1;\nreward cost on M::Call::reply = 3;\n";
const SEND_COST: &str = "reward cost on M::Call::send = 1;\n";

/// FR-254-AC-5: positions stamped 0 and 2 ms lie in `[0, 5 ms]`; the `reply`
/// step that leaves the second lands at 12 ms and weighs it.
#[trace("TC-709", "FR-254-AC-5")]
#[test]
fn a_time_window_fraction_reads_every_position_and_the_leaving_rewards() {
    let claim = "mean of (fraction holds(c.phase = 1) over [0, 5 ms]) <= 0.25";
    assert_eq!(
        measured(&window_world(2, Some(10), "", claim)),
        (Some(ratio(1, 2)), Decision::Rejected)
    );
    let weighted = "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= 0.25";
    assert_eq!(
        measured(&window_world(2, Some(10), COSTS, weighted)),
        (Some(ratio(3, 4)), Decision::Rejected)
    );
}

/// Hand values over `Send` (stamps 0, 2, 12; `cost` 1 then 3): `accumulate`
/// and `steps` read the positions of a time window.
#[test]
fn accumulate_and_steps_within_a_time_horizon_read_the_window_positions() {
    for (claim, holds) in [
        (
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms >= 2]",
            true,
        ),
        (
            "probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms >= 4]",
            true,
        ),
        (
            "probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 1) within 5 ms >= 2]",
            false,
        ),
        (
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 3]",
            false,
        ),
    ] {
        let decision = if holds {
            Decision::Accepted
        } else {
            Decision::Rejected
        };
        assert_eq!(
            measured(&window_world(2, Some(10), COSTS, claim)),
            (Some(ratio(i64::from(holds), 1)), decision),
            "{claim}"
        );
    }
}

/// FSpec FR-410 "Sampled witness": a timed run's witness carries `end`, each
/// step its delay, the draw of the racing identity and its reward. `send`
/// lands at 2 ms; the `reply` drawn there lands at 12 ms, past the window, so
/// the run ends `crossing` with that step.
#[trace("FSpec-TC-431", "FSpec-FR-410-AC-14")]
#[test]
fn a_timed_witness_is_spelled_with_its_delays_and_run_end() {
    let claim = "probability >= 0.5 [eventually[0 ms, 5 ms] holds(c.phase = 2)]";
    let world = window_world(2, Some(10), COSTS, claim);
    let outcome = run_timed_method(
        &world,
        "Probe",
        StatisticalMethod::Okamoto,
        7,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    );
    let verdict = completed(outcome);
    assert_eq!(verdict.witnesses.len(), 1);
    let witness = verdict.witnesses[0]
        .wire
        .as_ref()
        .expect("the run spells its witness")
        .as_ref()
        .expect("every member has a spelling");
    crate::statistical_witness_wire::assert_schema_admits(witness);
    let milliseconds = |value: i64| json!({"numerator": value.to_string(), "denominator": "1"});
    let steps = witness["steps"].as_array().expect("steps");
    assert_eq!(steps.len(), 1, "{witness}");
    assert_eq!(witness["end"]["type"], "crossing", "{witness}");
    for (step, delay, cost) in [(&steps[0], 2, "1"), (&witness["end"]["step"], 10, "3")] {
        assert_eq!(step["delay"], milliseconds(delay), "{step}");
        assert_eq!(step["scheduled"], step["transition"], "no random argument");
        assert_eq!(step["random"], json!([]), "{step}");
        assert_eq!(
            step["draws"][0]["delay"],
            json!({"identity": step["scheduled"], "delay": milliseconds(delay)}),
            "{step}"
        );
        assert_eq!(step["rewards"][0]["name"], "cost", "{step}");
        assert_eq!(step["rewards"][0]["value"]["value"], cost, "{step}");
    }
}

/// FR-254-AC-6: the positions are stamped 0, 0, 2 and 4 ms.
#[trace("TC-709", "FR-254-AC-6")]
#[test]
fn a_tick_subject_is_sampled_without_a_race_and_reads_its_stutter_positions() {
    for (claim, estimate, decision) in [
        (
            "mean of (fraction holds(c.phase = 1) over [0, 5 ms]) <= 0.25",
            ratio(3, 4),
            Decision::Rejected,
        ),
        (
            "probability >= 0.5 [eventually[3 ms, 5 ms] holds(c.phase = 1)]",
            ratio(1, 1),
            Decision::Accepted,
        ),
        (
            "probability >= 0.5 [eventually[3 ms, 3 ms] holds(c.phase = 1)]",
            ratio(0, 1),
            Decision::Rejected,
        ),
    ] {
        assert_eq!(
            measured(&tick_world(claim)),
            (Some(estimate), decision),
            "{claim}"
        );
    }
}

/// FR-254-AC-7: on `Idle` every completion of the tail gives one reading.
#[trace("TC-709", "FR-254-AC-7")]
#[test]
fn an_idle_tail_reading_every_completion_agrees_on_is_decided() {
    for (rewards, claim, holds, decision) in [
        (
            "",
            "probability >= 0.5 [fraction holds(c.phase = 1) over [0, 5 ms] >= rational(2, 5)]",
            1,
            Decision::Accepted,
        ),
        (
            "",
            "probability >= 0.5 [fraction holds(c.phase = 1) over [0, 5 ms] <= rational(2, 5)]",
            0,
            Decision::Rejected,
        ),
        (
            "",
            "mean of (fraction holds(c.phase = 0 or c.phase = 1) over [0, 5 ms]) <= 0.25",
            1,
            Decision::Rejected,
        ),
        (
            "",
            "mean of (fraction holds(c.phase = 2) over [0, 5 ms]) <= 0.25",
            0,
            Decision::Accepted,
        ),
        (
            SEND_COST,
            "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= 0.25",
            0,
            Decision::Accepted,
        ),
        (
            "",
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 1) within 5 ms >= 2]",
            0,
            Decision::Rejected,
        ),
        (
            "",
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 3]",
            0,
            Decision::Rejected,
        ),
        (
            "",
            "probability >= 0.5 [eventually[3 ms, 5 ms] holds(c.phase = 0)]",
            0,
            Decision::Rejected,
        ),
        (
            "",
            "probability >= 0.5 [always[3 ms, 5 ms] holds(c.phase = 1)]",
            1,
            Decision::Accepted,
        ),
    ] {
        assert_eq!(
            measured(&window_world(2, None, rewards, claim)),
            (Some(ratio(holds, 1)), decision),
            "{claim}"
        );
    }
}

/// The timed state just after `send` at 2 ms.
fn state_after_send(world: &crate::timed_world::World) -> fsl_eval::simulation::StateKey {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("the subject is timed");
    let initial = timed
        .initial(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let delayed = timed
        .delay(
            &initial,
            &ratio(2, 1),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the delay reads")
        .expect("the delay is admissible");
    let (_, after) = timed
        .steps(&delayed, &mut crate::route::TestRoot::new().exec())
        .expect("the steps read")
        .remove(0);
    timed
        .state_key(&after, &crate::route::TestRoot::new().exec())
        .expect("the state encodes")
}

/// FR-254-AC-8: two completions of the tail give different readings.
#[trace("TC-709", "FR-254-AC-8")]
#[test]
fn an_idle_tail_reading_that_depends_on_the_stutters_is_not_stochastic() {
    for claim in [
        "mean of (fraction holds(c.phase = 1) over [0, 5 ms]) <= 0.25",
        "probability >= 0.5 [fraction holds(c.phase = 1) over [0, 5 ms] <= rational(3, 5)]",
        "probability >= 0.5 [eventually[3 ms, 5 ms] holds(c.phase = 1)]",
    ] {
        let world = window_world(2, None, "", claim);
        let expected = state_after_send(&world);
        match probe(&world) {
            StatisticalOutcome::Unsupported {
                cause: StatisticalUnsupported::NotStochasticIdleTail { state },
                ..
            } => assert_eq!(state, expected, "{claim}"),
            other => panic!("{claim}: {other:?}"),
        }
    }
    assert_eq!(
        measured(&window_world(
            5,
            None,
            "",
            "mean of (fraction holds(c.phase = 1) over [0, 5 ms]) <= 0.25"
        )),
        (Some(ratio(1, 2)), Decision::Rejected)
    );
}

/// A nested timed formula on a dense idle tail is not decided yet: it stops
/// typed incomplete and gives no reading (FR-254 "Undecided completions").
#[test]
fn a_nested_timed_formula_on_a_dense_idle_tail_stops_incomplete() {
    let world = window_world(
        2,
        None,
        "",
        "probability >= 0.5 [eventually[0 ms, 5 ms] always[0 ms, 1 ms] holds(c.phase = 1)]",
    );
    let expected = state_after_send(&world);
    match probe(&world) {
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::IdleTailUndecided(stopped),
            ..
        } => assert_eq!(
            (stopped.state, stopped.reason),
            (
                expected,
                fsl_replay::statistical::IdleTailReason::TimedFormula
            )
        ),
        other => panic!("{other:?}"),
    }
}

/// FSpec FR-420 "Windows on an idle tail": `accumulate` and `elapsed` read
/// the same on every completion. `send` at 2 ms with cost 1, then idle:
/// the run accumulates 1 and takes 2 ms to `phase = 1`, and never reaches
/// `phase = 2`.
#[test]
fn accumulate_and_elapsed_on_a_dense_idle_tail_are_decided() {
    for (claim, holds) in [
        (
            "accumulate cost from holds(c.phase = 0) until holds(c.phase = 1) within 5 ms >= 1",
            true,
        ),
        (
            "accumulate cost from holds(c.phase = 0) until holds(c.phase = 1) within 5 ms >= 2",
            false,
        ),
        (
            "accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 3",
            false,
        ),
        (
            "elapsed from holds(c.phase = 0) until holds(c.phase = 1) within 5 ms <= 2 ms",
            true,
        ),
        (
            "elapsed from holds(c.phase = 0) until holds(c.phase = 1) within 5 ms <= 1 ms",
            false,
        ),
        (
            "elapsed from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 5 ms",
            false,
        ),
    ] {
        let decision = if holds {
            Decision::Accepted
        } else {
            Decision::Rejected
        };
        assert_eq!(
            measured(&window_world(
                2,
                None,
                SEND_COST,
                &format!("probability >= 0.5 [{claim}]")
            )),
            (Some(ratio(i64::from(holds), 1)), decision),
            "{claim}"
        );
    }
}

/// Whether `claim` on the `Idle` fixture stops `idle-tail-undecided` as a
/// timed formula, at the state after `send`.
fn stops_undecided(claim: &str) {
    let world = window_world(2, None, "", claim);
    let expected = state_after_send(&world);
    match probe(&world) {
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::IdleTailUndecided(stopped),
            ..
        } => assert_eq!(
            (stopped.state, stopped.reason),
            (
                expected,
                fsl_replay::statistical::IdleTailReason::TimedFormula
            ),
            "{claim}"
        ),
        other => panic!("{claim}: {other:?}"),
    }
}

/// A past operator on a dense idle tail is not decided.
#[test]
fn a_past_operator_on_a_dense_idle_tail_stops_incomplete() {
    for claim in [
        "probability >= 0.5 [once[0 ms, 5 ms] holds(c.phase = 0)]",
        "probability >= 0.5 [historically[0 ms, 5 ms] holds(c.phase = 0)]",
        "probability >= 0.5 [holds(c.phase = 0) since[0 ms, 5 ms] holds(c.phase = 0)]",
        "probability >= 0.5 [holds(c.phase = 0) triggered[0 ms, 5 ms] holds(c.phase = 0)]",
    ] {
        stops_undecided(claim);
    }
}

/// A window aggregate atom is not admitted in a probabilistic event, so it
/// never reaches the idle-tail reading.
///
/// A temporal aggregate over a model subject is rejected as an unsupported
/// construct before lowering can report a missing typed aggregate (QSL-3524).
#[trace("FR-194-AC-4", "FR-194-AC-7")]
#[test]
fn a_window_aggregate_event_does_not_check() {
    let checked = std::panic::catch_unwind(|| {
        window_world(
            2,
            None,
            "",
            "probability >= 0.5 [count where holds(c.phase = 1) over past[0 ms, 5 ms] >= 1]",
        )
    });
    let refusal = checked.err().expect("the unit does not check");
    let refusal = refusal.downcast_ref::<String>().expect("a message");
    assert!(refusal.contains("AggregateModelSubject"), "{refusal}");
    assert!(!refusal.contains("aggregate-term-typed"), "{refusal}");
}

/// FSpec FR-420 idle-tail semantics decide every completion here: after send
/// at 2 ms, phase is 1, so each eventuality for phase = 0 is false through the
/// 9 ms horizon. The disjoint intervals plus a separate [3 ms, 9 ms] interval
/// need 14 pieces, above the timed reader supports at most 12; that case is
/// filed After-alpha. Shared endpoints keep these six bound occurrences at
/// eight pieces.
#[trace("FSpec-FR-420-AC-14")]
#[test]
fn six_interval_bounds_inside_a_dense_idle_tail_settle_rejected() {
    let six_bounds = concat!(
        "eventually[3 ms, 4 ms] holds(c.phase = 0) or ",
        "eventually[3 ms, 6 ms] holds(c.phase = 0) or ",
        "eventually[3 ms, 8 ms] holds(c.phase = 0)"
    );
    let widest_six_bounds = concat!(
        "eventually[3 ms, 4 ms] holds(c.phase = 0) or ",
        "eventually[3 ms, 6 ms] holds(c.phase = 0) or ",
        "eventually[3 ms, 9 ms] holds(c.phase = 0)"
    );
    for claim in [
        format!("probability >= 0.5 [{six_bounds}]"),
        format!("probability >= 0.5 [{widest_six_bounds}]"),
    ] {
        assert_eq!(
            measured(&window_world(2, None, "", &claim)),
            (Some(ratio(0, 1)), Decision::Rejected),
            "{claim}"
        );
    }
}

/// A falling fraction: `phase = 0` holds at 0 ms and not in the idle state, so
/// with `m` stutters the value is `1 / (2 + m)`. It is at most `3/5` for every
/// `m`; it is at least `2/5` at `m = 0` and not for large `m`.
#[test]
fn a_falling_fraction_on_a_dense_idle_tail_is_read_over_every_completion() {
    let below = "probability >= 0.5 [fraction holds(c.phase = 0) over [0, 5 ms] <= rational(3, 5)]";
    assert_eq!(
        measured(&window_world(2, None, "", below)),
        (Some(ratio(1, 1)), Decision::Accepted)
    );
    for claim in [
        "probability >= 0.5 [fraction holds(c.phase = 0) over [0, 5 ms] >= rational(2, 5)]",
        "mean of (fraction holds(c.phase = 0) over [0, 5 ms]) <= 0.25",
    ] {
        assert!(
            matches!(
                probe(&window_world(2, None, "", claim)),
                StatisticalOutcome::Unsupported {
                    cause: StatisticalUnsupported::NotStochasticIdleTail { .. },
                    ..
                }
            ),
            "{claim}"
        );
    }
}

/// `send` moves `phase` 0 to 1 and `reply` moves it to 2, 3 ms each, under an
/// `on each` claim, its snapshot holding the objects `keys`.
fn on_each_timed_world(keys: &[&str]) -> crate::timed_world::World {
    let body = format!(
        "{}\npre Send using v on M::Call::send {{ self.phase = 0 }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
         post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
         delay M::Call::send ~ discrete {{ 3 ms: 1 }};\n\
         delay M::Call::reply ~ discrete {{ 3 ms: 1 }};\n\
         workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
         probabilistic Probe using ev on M under Even on each (c: M::Call) when (c.phase = 0)\n\
             with alpha 0.4, beta 0.4, indifference 0.05\n\
             {{ probability >= 0.5 [eventually[0 ms, 8 ms] holds(c.phase = 2)] }}\n",
        crate::timed_world::DENSE
    );
    crate::timed_world::world_over(
        &crate::timed_world::document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
        keys,
    )
}

/// The record the FR-280 provider entry settles `Probe` with.
fn served(world: &crate::timed_world::World) -> fsl_replay::statistical::StatisticalRecord {
    served_over(world, world.request())
}

/// [`served`] over `simulation`, the world's request or a variant of it.
fn served_over(
    world: &crate::timed_world::World,
    simulation: fsl_eval::simulation::model::ModelSimulationRequest<'_>,
) -> fsl_replay::statistical::StatisticalRecord {
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Probe");
    fsl_analyze::statistical::provider::serve_request(
        StatisticalRequest {
            workers: 1,
            subject: ModelSubject {
                simulation,
                proof_bounds: Vec::new(),
            },
            claim,
            method: StatisticalMethod::Okamoto,
            seed: 7,
            sampler: sampler(),
            limits: StatisticalLimits::default(),
            max_witnesses: 0,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("a terminal record")
}

/// FR-875-AC-5: an `on each` statistical item over a nonempty instance set is
/// unsupported at the profile boundary through the FR-280 provider entry, as
/// through `fsl analyze`, and is no broken invariant.
#[trace("TC-3211", "FR-875-AC-5")]
#[test]
fn the_provider_entry_refuses_an_on_each_claim_at_the_profile_boundary() {
    let record = served(&on_each_timed_world(&["c"]));
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Unsupported(fsl_replay::UnavailabilityCause::Disposition)
    ));
    assert_eq!(
        record.diagnostic(),
        Some(filament_semantic_value::catalog::CatalogCode::new(
            "unsupported_construct",
            "not-yet-implemented"
        ))
    );
}

/// FR-875-AC-1: over an empty instance set the same entry settles
/// `no-instance`.
#[trace("FR-875-AC-1")]
#[test]
fn the_provider_entry_settles_an_on_each_claim_over_no_instance() {
    let record = served(&on_each_timed_world(&[]));
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInstance)
    ));
}

/// FSpec FR-361-AC-16 and FR-125 "Instancing": over a subject with no initial
/// state the same entry settles `no-initial-state`, not `no-instance`.
#[trace("FSpec-TC-294", "FSpec-FR-361-AC-16", "FR-125-AC-4", "FR-125-AC-13")]
#[test]
fn the_provider_entry_settles_an_on_each_claim_over_no_initial_state() {
    let world = on_each_timed_world(&["c"]);
    let mut simulation = world.request();
    simulation.initial = Vec::new();
    let record = served_over(&world, simulation);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::NoInitialState)
    ));
}

/// The estimate and decision of `Probe` at delay grid `2^-q`; `q = 0` draws
/// every grid value as `u = 0`.
fn measured_at_grid(world: &crate::timed_world::World, q: u32) -> (Option<Rational>, Decision) {
    let sampling = fsl_replay::statistical::TimedSampling {
        q,
        ..Default::default()
    };
    let verdict = completed(run_timed_method(
        world,
        "Probe",
        StatisticalMethod::Okamoto,
        7,
        sampling,
        1,
    ));
    (verdict.estimate, verdict.decision)
}

/// The rounded exponential law is the model measured at each disclosed grid.
#[trace("FSpec-FR-420-AC-2", "FSpec-FR-420-AC-17")]
#[test]
fn a_coarse_exponential_grid_changes_the_measured_model() {
    let world = timed_world_with(
        &[("a", &["phase"])],
        &format!(
            "pre A using v on M::Call::a {{ self.phase = 0 }}\n\
             post Ad using v on M::Call::a {{ self.phase = 1 }}\n\
             delay M::Call::a ~ exponential(10000);\n\
             workload Even on M {{ weight Call::a = 1; }}\n\
             {}",
            window_claim("probability >= 0.9 [eventually[0 ms, 0.0005 ms] holds(c.phase = 1)]")
        ),
    );
    for (q, expected) in [(10, Decision::Rejected), (64, Decision::Accepted)] {
        let verdict = one_witness(&world, "Probe", q, 7);
        assert_eq!(verdict.basis.delay_grid_bits, Some(q));
        assert_eq!(
            verdict.decision, expected,
            "q = {q}, estimate {:?}",
            verdict.estimate
        );
    }
}

/// `send`'s window is `(2 ms, 4 ms]`, so every draw is in it, every sample
/// sends and the event has probability 1.
#[trace("FSpec-FR-420-AC-2")]
#[test]
fn a_delay_drawn_over_an_open_window_end_stays_in_the_window() {
    for law in ["uniform", "exponential(rational(1, 1))"] {
        let world = timed_world_with(
            &[("send", &["phase"])],
            &format!(
                "pre Send using v on M::Call::send {{ self.phase = 0 and self.x > 2 ms }}\n\
                 post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
                 time invariant Held when {{ self.phase = 0 }} {{ self.x <= 4 ms }}\n\
                 delay M::Call::send ~ {law};\n\
                 workload Even on M {{ weight Call::send = 1; }}\n\
                 {}",
                window_claim("probability >= 0.5 [eventually[0 ms, 8 ms] holds(c.phase = 1)]")
            ),
        );
        for q in [0, 1, 64] {
            assert_eq!(
                measured_at_grid(&world, q),
                (Some(ratio(1, 1)), Decision::Accepted),
                "{law} at q = {q}"
            );
        }
    }
}

/// `send`'s window is `[0, 2 ms)` and `uniform[2 ms, 6 ms]` has no mass in
/// it, so only `reply` races, at 3 ms.
#[trace("FSpec-FR-420-AC-2", "FSpec-FR-420-AC-4")]
#[test]
fn a_law_with_no_mass_before_an_excluded_end_does_not_race() {
    let world = timed_world_with(
        &[("send", &["phase"]), ("reply", &["phase"])],
        &format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 and self.x < 2 ms }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             pre Reply using v on M::Call::reply {{ self.phase = 0 }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::send ~ uniform[2 ms, 6 ms];\n\
             delay M::Call::reply ~ discrete {{ 3 ms: 1 }};\n\
             workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
             {}",
            window_claim("probability >= 0.5 [eventually[0 ms, 8 ms] holds(c.phase = 2)]")
        ),
    );
    for q in [0, 64] {
        assert_eq!(
            measured_at_grid(&world, q),
            (Some(ratio(1, 1)), Decision::Accepted),
            "q = {q}"
        );
    }
}

/// Only `a(false)` can race at its given delay. The later guard of `a(true)`
/// gives it a nonempty window with no mass, so it contributes no Ready
/// share. The tie between `a(false)` and `b` gives each probability 1/2.
#[trace("FSpec-FR-420-AC-8", "FR-193-AC-7")]
#[test]
fn a_no_mass_identity_does_not_dilute_its_operations_tie_share() {
    let mut document: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("a", &["phase"]), ("b", &["phase"])],
    ))
    .expect("the timed fixture document is JSON");
    document["types"][1]["operations"][0]["params"] =
        json!([crate::timed_world::boolean_parameter("a", "which")]);
    let world = crate::timed_world::world(
        &serde_json::to_vec(&document).expect("the parameterized document serializes"),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &format!(
            "{}\n\
             pre A using v on M::Call::a {{ self.phase = 0 and (not which or self.x >= 2 ms) }}\n\
             post Ad using v on M::Call::a {{ self.phase = 1 }}\n\
             pre B using v on M::Call::b {{ self.phase = 0 }}\n\
             post Bd using v on M::Call::b {{ self.phase = 2 }}\n\
             delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
             delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
             workload Even on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
             {}",
            crate::timed_world::DENSE,
            window_claim("probability >= 0.5 [eventually[0 ms, 5 ms] holds(c.phase = 1)]")
        ),
    );
    let run = tie_run(&world, 0);
    let [step] = &run.steps[..] else {
        panic!("the first pick disables the other operation: {:?}", run.steps);
    };
    let indices: Vec<_> = step.draws.iter().map(|draw| draw.choice).collect();
    assert_eq!(indices, [None, None, Some(0)]);
    assert_eq!(step.probability.as_ref(), &ratio(1, 2));
    assert!(matches!(
        tie_replay(&world, 0, &run.steps, &run.end),
        Ok(fsl_eval::simulation::TimedReplay::Reproduced(_))
    ));
}

/// `send` and `reply` are each enabled at `x = 1 ms` and at `x = 3 ms` only,
/// and the first to fire disables the other.
fn two_point_world(law: &str, claim: &str, indifference: &str) -> crate::timed_world::World {
    let claim =
        window_claim(claim).replace("indifference 0.05", &format!("indifference {indifference}"));
    let points = "(self.x = 1 ms or self.x = 3 ms)";
    timed_world_with(
        &[("send", &["phase"]), ("reply", &["phase"])],
        &format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 and {points} }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             pre Reply using v on M::Call::reply {{ self.phase = 0 and {points} }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::send ~ {law};\n\
             delay M::Call::reply ~ {law};\n\
             workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
             {}",
            claim
        ),
    )
}

/// The first race of trace `trace` from the initial state.
fn first_race(
    world: &crate::timed_world::World,
    trace: u64,
    q: u32,
) -> fsl_eval::simulation::model::TimedRace {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("the workload checks");
    let at = fsl_eval::simulation::ChoicePoint {
        seed: 7,
        trace,
        step: 0,
        choice: 0,
    };
    let initial = timed
        .initial(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    fsl_eval::simulation::model::sample_timed_race(
        &timed,
        &initial,
        workload,
        at,
        q,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the race samples")
}

/// Each of two laws over the points `1 ms` and `3 ms` draws 1 ms with
/// probability 1/2 at its own choice index, so the first delay is above 2 ms
/// with probability `1/2 · 1/2` and the event has probability 3/4.
#[trace("FSpec-FR-420-AC-2")]
#[test]
fn two_laws_over_points_draw_independently() {
    for law in ["uniform", "discrete { 1 ms: 1, 3 ms: 1 }"] {
        // Indifference 0.01 takes 4582 samples, so the band below is more than
        // seven standard deviations either side of 3/4.
        let world = two_point_world(
            law,
            "probability >= 0.65 [eventually[0 ms, 2 ms] not holds(c.phase = 0)]",
            "0.01",
        );
        for q in [0, 64] {
            let (estimate, decision) = measured_at_grid(&world, q);
            let estimate = estimate.expect("an estimate");
            assert!(
                fixture_less(&ratio(7, 10), &estimate) && fixture_less(&estimate, &ratio(4, 5)),
                "{law} at q = {q}: {estimate:?}"
            );
            assert_eq!(decision, Decision::Accepted, "{law} at q = {q}");
        }
        // Two delay choices (0 and 1), then the tie-break (2) where they
        // draw one delay: the step has probability 1/4, or 1/4 · 1/2.
        let mut seen = [false; 2];
        for q in [0, 64] {
            for trace in 0..32 {
                let race = first_race(&world, trace, q);
                let step = &race.steps[0];
                let indices: Vec<_> = step.draws.iter().map(|draw| draw.choice).collect();
                match indices.as_slice() {
                    [Some(0), Some(1)] => {
                        assert_eq!(step.probability.as_ref(), &ratio(1, 4), "{law} {trace}");
                        assert_eq!(step.delay.as_ref(), &ratio(1, 1), "{law} {trace}");
                        seen[0] = true;
                    }
                    [Some(0), Some(1), Some(2)] => {
                        assert_eq!(step.probability.as_ref(), &ratio(1, 8), "{law} {trace}");
                        seen[1] = true;
                    }
                    other => panic!("{law} {trace}: choices {other:?}"),
                }
            }
        }
        assert_eq!(seen, [true, true], "{law}: both an untied and a tied race");
    }
}

/// A race's first step records the delay draw of every racer, the loser's
/// included, at consecutive choice indices, then its tie-break draw (FSpec
/// FR-410 "Sampled witness"). The law's items are `[1 ms, 3 ms]`, and each
/// weighted choice of two selects `v mod 2` of its draw-0 digest `v`. At seed
/// 7, step 0: on trace 0, choice 0 is odd and choice 1 even, so the first
/// racer draws 3 ms and the second 1 ms and wins untied; on trace 1 both are
/// even, both draw 1 ms, and the tie-break at choice 2, odd, selects the
/// second racer, whose step disables the first.
#[trace("TC-709", "FR-193-AC-7")]
#[test]
fn a_two_racer_step_records_both_delays_at_consecutive_indices() {
    let world = two_point_world(
        "discrete { 1 ms: 1, 3 ms: 1 }",
        "probability >= 0.65 [eventually[0 ms, 2 ms] not holds(c.phase = 0)]",
        "0.05",
    );
    for q in [0, 64] {
        let race = first_race(&world, 0, q);
        let [step] = &race.steps[..] else {
            panic!("q = {q}: one step: {:?}", race.steps);
        };
        let [Draw {
            choice: Some(0),
            value:
                DrawValue::Delay {
                    identity: first,
                    delay: first_delay,
                },
        }, Draw {
            choice: Some(1),
            value:
                DrawValue::Delay {
                    identity: second,
                    delay: second_delay,
                },
        }] = &step.draws[..]
        else {
            panic!("q = {q}: two delay draws: {:?}", step.draws);
        };
        assert_ne!(first, second, "q = {q}");
        assert_eq!(first_delay.as_ref(), &ratio(3, 1), "q = {q}");
        assert_eq!(second_delay.as_ref(), &ratio(1, 1), "q = {q}");
        assert_eq!(step.transition, *second, "q = {q}");
        assert_eq!(step.delay.as_ref(), &ratio(1, 1), "q = {q}");

        let race = first_race(&world, 1, q);
        let [step] = &race.steps[..] else {
            panic!("q = {q}: one step: {:?}", race.steps);
        };
        let [Draw {
            choice: Some(0),
            value:
                DrawValue::Delay {
                    identity: first,
                    delay: first_delay,
                },
        }, Draw {
            choice: Some(1),
            value:
                DrawValue::Delay {
                    identity: second,
                    delay: second_delay,
                },
        }, tie] = &step.draws[..]
        else {
            panic!("q = {q}: two delay draws and a tie-break: {:?}", step.draws);
        };
        assert_ne!(first, second, "q = {q}");
        assert_eq!(first_delay.as_ref(), &ratio(1, 1), "q = {q}");
        assert_eq!(second_delay.as_ref(), &ratio(1, 1), "q = {q}");
        assert_eq!(
            *tie,
            Draw {
                choice: Some(2),
                value: DrawValue::Item { selected: 1 },
            },
            "q = {q}"
        );
        assert_eq!(step.transition, *second, "q = {q}");
    }
}

/// `uniform[2 ms, 2 ms]` draws 2 ms with no choice, so two of them tie at
/// choice 0 and the step has the workload's probability 1/2.
#[trace("FSpec-FR-420-AC-2")]
#[test]
fn a_law_over_one_delay_consumes_no_choice() {
    let world = timed_world_with(
        &[("send", &["phase"]), ("reply", &["phase"])],
        &format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             pre Reply using v on M::Call::reply {{ self.phase = 0 }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::send ~ uniform[2 ms, 2 ms];\n\
             delay M::Call::reply ~ uniform[2 ms, 2 ms];\n\
             workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
             {}",
            window_claim("probability >= 0.25 [eventually[0 ms, 4 ms] holds(c.phase = 1)]")
        ),
    );
    for q in [0, 64] {
        let race = first_race(&world, 0, q);
        assert_eq!(race.steps[0].delay.as_ref(), &ratio(2, 1), "q = {q}");
        let indices: Vec<_> = race.steps[0].draws.iter().map(|draw| draw.choice).collect();
        assert_eq!(indices, [None, None, Some(0)], "q = {q}");
        assert_eq!(race.steps[0].probability.as_ref(), &ratio(1, 2), "q = {q}");
    }
}

/// A kept witness of two point laws replays: the replay draws each delay at
/// the choice index the sample did.
#[trace("TC-709", "FR-254-AC-2")]
#[test]
fn a_witness_over_two_point_laws_replays() {
    let world = two_point_world(
        "uniform",
        "probability >= 0.25 [eventually[0 ms, 4 ms] holds(c.phase = 1)]",
        "0.05",
    );
    let verdict = completed(Ok(probe(&world)));
    let witness = &verdict.witnesses[0];
    assert!(
        witness.path_probability == ratio(1, 4) || witness.path_probability == ratio(1, 8),
        "{:?}",
        witness.path_probability
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Probe");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("the workload checks");
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut reader = witness_reader(&system, &world.package, claim, &sampler(), root.exec())
        .expect("the timed claim is readable");
    let replay = WitnessReplay {
        system: &system,
        timed: Some(&timed),
        workload,
        provenance: &verdict.provenance,
    };
    assert_eq!(
        (replay_sampled_witness(&replay, witness, &mut reader, &mut root.exec()))
            .expect("the sampled witness is readable"),
        SampledWitnessReplay::Reproduced
    );
}

/// FSpec TC-374 ST-16's `Race`: from `phase` 0, `a` (`x >= 1 ms`, to 1) races
/// `b` (`x >= 2 ms`, to 2) under `x <= 3 ms`, `a ~ discrete { 1 ms: 1, 3 ms:
/// 1 }` and `b ~ uniform`, so `a` wins exactly when it draws 1 ms: `Early`'s
/// event has probability 1/2. `rewards` holds `reward` declarations.
fn race_world(rewards: &str) -> crate::timed_world::World {
    timed_world_with(
        &[("a", &["phase"]), ("b", &["phase"])],
        &format!(
            "pre A using v on M::Call::a {{ self.phase = 0 and self.x >= 1 ms }}\n\
             post Ad using v on M::Call::a {{ self.phase = 1 }}\n\
             pre B using v on M::Call::b {{ self.phase = 0 and self.x >= 2 ms }}\n\
             post Bd using v on M::Call::b {{ self.phase = 2 }}\n\
             time invariant Start when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
             delay M::Call::a ~ discrete {{ 1 ms: 1, 3 ms: 1 }};\n\
             delay M::Call::b ~ uniform;\n\
             {rewards}\
             workload Even on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
             probabilistic Early using ev on M over (c: M::Call) under Even on origin\n\
                 with alpha 0.01, beta 0.01, indifference 0.05\n\
                 {{ probability <= 0.4 [ eventually[0 ms, 3 ms] holds(c.phase = 1) ] }}\n"
        ),
    )
}

/// FSpec FR-420-AC-8: `a` and `b` tie at 1 ms, and `b` has weight 0, so `a`
/// is taken with no tie draw; the sampled witness replays.
#[trace("TC-709", "FR-254-AC-10", "FSpec-FR-420-AC-8")]
#[test]
fn a_timed_tie_with_a_weight_zero_operation_samples_and_replays() {
    let world = timed_world_with(
        &[("a", &["phase"]), ("b", &["phase"])],
        "pre A using v on M::Call::a { self.phase = 0 and self.x >= 1 ms }\n\
         post Ad using v on M::Call::a { self.phase = 1 }\n\
         pre B using v on M::Call::b { self.phase = 0 and self.x >= 1 ms }\n\
         post Bd using v on M::Call::b { self.phase = 2 }\n\
         time invariant Start when { self.phase = 0 } { self.x <= 3 ms }\n\
         delay M::Call::a ~ discrete { 1 ms: 1 };\n\
         delay M::Call::b ~ discrete { 1 ms: 1 };\n\
         workload Even on M { weight Call::a = 1; weight Call::b = 0; }\n\
         probabilistic Early using ev on M over (c: M::Call) under Even on origin\n\
             with alpha 0.01, beta 0.01, indifference 0.05\n\
             { probability <= 0.4 [ eventually[0 ms, 3 ms] holds(c.phase = 1) ] }\n",
    );
    let verdict = one_witness(&world, "Early", 8, 7);
    assert_eq!(verdict.decision, Decision::Rejected);
    let witness = &verdict.witnesses[0];
    let step = &witness.steps[0];
    let TransitionId::Operation(taken) = &step.transition else {
        panic!("an operation step");
    };
    assert!(taken.operation().contains("Call/a"), "{taken:?}");
    assert!(
        step.draws
            .iter()
            .all(|draw| !matches!(draw.value, DrawValue::Item { .. })),
        "{:?}",
        step.draws
    );
    assert_eq!(
        (replay_recorded(&world, "Early", &verdict.provenance, witness))
            .expect("the sampled witness is readable"),
        SampledWitnessReplay::Reproduced
    );
}

/// `claim`'s verdict over `world` with one witness, seed 7 and grid `q`.
fn one_witness(
    world: &crate::timed_world::World,
    claim: &str,
    q: u32,
    seed: u64,
) -> StatisticalVerdict {
    completed(run_timed_method(
        world,
        claim,
        StatisticalMethod::Okamoto,
        seed,
        fsl_replay::statistical::TimedSampling {
            q,
            max_sample_steps: 100,
        },
        1,
    ))
}

/// Replay `witness` of `claim` over `world`'s timed subject under
/// `provenance`, from its recorded draws.
fn replay_recorded(
    world: &crate::timed_world::World,
    claim: &str,
    provenance: &fsl_replay::statistical::StatisticalProvenance,
    witness: &fsl_replay::statistical::SampledWitness,
) -> Result<SampledWitnessReplay, fsl_replay::statistical::SampledWitnessRefusal> {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let claim = crate::claims::claim_ref(world.package.checker_record(), claim);
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("the workload checks");
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut reader = witness_reader(&system, &world.package, claim, &sampler(), root.exec())
        .expect("the timed claim is readable");
    let replay = WitnessReplay {
        system: &system,
        timed: Some(&timed),
        workload,
        provenance,
    };
    replay_sampled_witness(&replay, witness, &mut reader, &mut root.exec())
}

fn parity(
    step: u64,
    choice: Option<u32>,
) -> Result<SampledWitnessReplay, fsl_replay::statistical::SampledWitnessRefusal> {
    Ok(SampledWitnessReplay::Inconclusive(SampledParity::Draw(
        SampledDisagreement::Draw { step, choice },
    )))
}

/// The racing identity and delay of a delay draw.
fn delay_of(
    draw: &Draw,
) -> (
    &filament_semantic_value::model_transition::ModelTransition,
    &Rational,
) {
    match &draw.value {
        DrawValue::Delay { identity, delay } => (identity, delay),
        DrawValue::Item { .. } => panic!("a delay draw: {draw:?}"),
    }
}

/// `witness` with the delay of its step-0 draw `draw` set to `delay`; the
/// step's own `delay` is left as recorded.
fn with_delay(
    witness: &fsl_replay::statistical::SampledWitness,
    draw: usize,
    delay: Rational,
) -> fsl_replay::statistical::SampledWitness {
    let mut changed = copy_witness(witness);
    if let DrawValue::Delay {
        delay: recorded, ..
    } = &mut changed.steps[0].draws[draw].value
    {
        *recorded = held(delay);
    }
    changed
}

/// FR-193-AC-7, FR-331-AC-70, FSpec FR-410-AC-13 and FR-410-AC-15 (FSpec
/// TC-374 ST-16, TC-709 step 7): `Early`'s first witness takes `a` at 1 ms,
/// and its step records the delay draws of both racers at consecutive choice
/// indices, the losing `b`'s included, with the run end `idle-tail` (`phase`
/// 1 is terminal before 3 ms). It replays `Reproduced` from those draws. With
/// `b`'s recorded delay replaced by another delay of its window `[2 ms, 3 ms]`,
/// or `a`'s by its other support point 3 ms, or `a`'s choice index changed,
/// it settles `replay-parity` at that draw, and no change refuses
/// `invalid-value`.
#[trace(
    "TC-709",
    "FR-193-AC-7",
    "FSpec-FR-410-AC-13",
    "FSpec-FR-410-AC-15",
    "FSpec-FR-331-AC-70"
)]
#[test]
fn a_timed_witness_replays_from_its_draws_and_one_changed_draw_is_parity() {
    let world = race_world("");
    let verdict = one_witness(&world, "Early", 64, 7);
    let wire_limits =
        fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage());
    let spell = |verdict: &StatisticalVerdict| {
        fsl_replay_base::statistical::wire::statistical_verdict_wire(verdict, &wire_limits)
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .expect("the native verdict spells")
    };
    let before = spell(&verdict);
    assert_eq!(verdict.decision, Decision::Rejected);
    let witness = &verdict.witnesses[0];
    assert_eq!(witness.value, WitnessValue::Event(true));
    assert_eq!(witness.end, Some(SampleEnd::DenseIdleTail));
    let step = &witness.steps[0];
    assert_eq!(step.delay.as_deref(), Some(&ratio(1, 1)));
    let [first, second] = &step.draws[..] else {
        panic!("two delay draws: {:?}", step.draws);
    };
    assert_eq!((first.choice, second.choice), (Some(0), Some(1)));
    let TransitionId::Operation(taken) = &step.transition else {
        panic!("an operation step");
    };
    // Canonical transition order races `a` first, at choice 0, and `b` at
    // choice 1; `a`, the winner, is the step's transition.
    let (a, b) = (0, 1);
    assert!(
        delay_of(first).0.operation().contains("Call/a"),
        "{first:?}"
    );
    assert!(
        delay_of(second).0.operation().contains("Call/b"),
        "{second:?}"
    );
    assert_eq!(delay_of(&step.draws[a]).0, taken);
    assert_eq!(*delay_of(&step.draws[a]).1, ratio(1, 1));
    let lost = delay_of(&step.draws[b]).1.fixture_copy();
    assert!(
        !fixture_less(&lost, &ratio(2, 1)) && fixture_less(&lost, &ratio(3, 1)),
        "{lost:?}"
    );

    assert_eq!(
        (replay_recorded(&world, "Early", &verdict.provenance, witness))
            .expect("the sampled witness is readable"),
        SampledWitnessReplay::Reproduced
    );
    let other = if lost == ratio(5, 2) {
        ratio(9, 4)
    } else {
        ratio(5, 2)
    };
    let index = |draw: usize| u32::try_from(draw).expect("small");
    assert_eq!(
        (replay_recorded(
            &world,
            "Early",
            &verdict.provenance,
            &with_delay(witness, b, other)
        ))
        .expect("the sampled witness is readable"),
        (parity(0, Some(index(b)))).expect("the authored replay expectation succeeds")
    );
    assert_eq!(
        (replay_recorded(
            &world,
            "Early",
            &verdict.provenance,
            &with_delay(witness, a, ratio(3, 1))
        ))
        .expect("the sampled witness is readable"),
        (parity(0, Some(index(a)))).expect("the authored replay expectation succeeds")
    );
    let mut moved = copy_witness(witness);
    moved.steps[0].draws[a].choice = Some(5);
    assert_eq!(
        (replay_recorded(&world, "Early", &verdict.provenance, &moved))
            .expect("the sampled witness is readable"),
        (parity(0, Some(5))).expect("the authored replay expectation succeeds")
    );
    assert_eq!(
        spell(&verdict),
        before,
        "a replay leaves the verdict unchanged"
    );
}

/// The record checker does not reproduce the sampler's choice allocation:
/// a record whose two delay draws are each valid at their own recorded index,
/// as a sampler that allocated the racers' indices in the other order would
/// write them, is checked draw by draw against the allocation FSpec's sampler
/// definition fixes, and settles `replay-parity` at its first draw.
#[trace("TC-709", "FR-193-AC-7")]
#[test]
fn a_record_drawn_under_another_choice_allocation_is_parity_at_its_first_draw() {
    let world = race_world("");
    let verdict = one_witness(&world, "Early", 64, 7);
    let witness = &verdict.witnesses[0];
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let initial = timed
        .initial(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let windows = timed
        .scheduled_windows(&initial, &mut crate::route::TestRoot::new().exec())
        .expect("the windows read");
    let law = |identity: &filament_semantic_value::model_transition::ModelTransition| {
        let window = windows
            .iter()
            .find(|window| window.transition.transition() == identity)
            .expect("the identity races");
        (
            timed.delay_law(window).expect("a delay law"),
            window.intervals.as_slice(),
        )
    };
    let mut swapped = copy_witness(witness);
    for (draw, choice) in swapped.steps[0].draws.iter_mut().zip([1_u32, 0]) {
        let (identity, _) = delay_of(draw);
        let (distribution, intervals) = law(identity);
        let drawn = fsl_eval::simulation::draw_timed_delay(
            distribution,
            intervals,
            fsl_eval::simulation::ChoicePoint {
                seed: verdict.provenance.seed,
                trace: witness.trace,
                step: 0,
                choice,
            },
            64,
            &TestRoot::new().exec(),
        )
        .expect("the law draws in its window");
        assert!(drawn.consumed_choice);
        draw.choice = Some(choice);
        if let DrawValue::Delay { delay, .. } = &mut draw.value {
            *delay = drawn.delay;
        }
    }
    assert_eq!(
        (replay_recorded(&world, "Early", &verdict.provenance, &swapped))
            .expect("the sampled witness is readable"),
        (parity(0, Some(1))).expect("the authored replay expectation succeeds")
    );
}

/// FSpec FR-410-AC-15's reward checks (FSpec TC-374 ST-17): with `cost` 1 and
/// `units` 2 on `a`, the witness's `a` step records both rewards in bytewise
/// name order and replays `Reproduced`. The list out of order, with `cost`
/// twice, or without `units` refuses `invalid_runtime_input`/`invalid-value`;
/// with `cost` 2 it settles `replay-parity`.
#[trace("FSpec-FR-410-AC-15")]
#[test]
fn a_timed_witness_checks_its_reward_list_at_replay() {
    let world = race_world("reward cost on M::Call::a = 1;\nreward units on M::Call::a = 2;\n");
    let verdict = one_witness(&world, "Early", 64, 7);
    let witness = &verdict.witnesses[0];
    let rewards = &witness.steps[0].rewards;
    let names: Vec<&str> = rewards.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names, ["cost", "units"]);
    assert_eq!(
        (replay_recorded(&world, "Early", &verdict.provenance, witness))
            .expect("the sampled witness is readable"),
        SampledWitnessReplay::Reproduced
    );
    let with_rewards = |rewards: Vec<(filament_exact::Identifier, Value)>| {
        let mut changed = copy_witness(witness);
        changed.steps[0].rewards =
            StorageBox::admitted(rewards, fixture_bounds(), fixture_storage())
                .unwrap_or_else(|stop| std::panic::panic_any(stop));
        replay_recorded(&world, "Early", &verdict.provenance, &changed)
    };
    let reward = |index: usize| {
        let (name, value) = &rewards[index];
        (
            fsl_replay_base::test_support::fixture_identifier(name.as_str()),
            value
                .checked_copy(fixture_bounds())
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
        )
    };
    for list in [
        vec![reward(1), reward(0)],
        vec![reward(0), reward(0), reward(1)],
        vec![reward(0)],
    ] {
        let detail = format!("{list:?}");
        let refusal = with_rewards(list).expect_err("the list is malformed");
        assert_eq!(
            refusal.catalog_code(),
            Some(filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                "invalid-value"
            )),
            "{detail}"
        );
    }
    let doubled = (
        fsl_replay_base::test_support::fixture_identifier(rewards[0].0.as_str()),
        Value::Integer(fixture_integer_value(2)),
    );
    assert_eq!(
        (with_rewards(vec![doubled, reward(1)])).expect("the sampled witness is readable"),
        SampledWitnessReplay::Inconclusive(SampledParity::Draw(SampledDisagreement::Step {
            step: 0
        }))
    );
}

/// FR-254-AC-10 (TC-709 step 6): `send ~ uniform[0 ms, 4 ms]` at `q` 2,
/// seed 424242: trace 0's draw-0 digest is `k = 2` mod 4, so `u = 1/2` and
/// the delay is 2 ms, after `eventually[0 ms, 1 ms]`'s window, so the run
/// ends crossing it and the witness's crossing step records the delay at
/// choice 0. It replays `Reproduced`; with its delay 3 ms, or under seed
/// 424243 (`k = 0`, delay 0 ms), it settles `replay-parity`; at `q` 0 the
/// re-derived delay is 0 ms with no choice index, so it too is parity.
#[trace("TC-709", "FR-254-AC-10")]
#[test]
fn a_uniform_delay_witness_replays_from_its_recorded_grid_draw() {
    let world = window_world_uniform();
    let verdict = one_witness(&world, "Probe", 2, 424_242);
    let witness = &verdict.witnesses[0];
    assert_eq!(witness.trace, 0);
    assert!(witness.steps.is_empty(), "{:?}", witness.steps);
    let Some(SampleEnd::Crossing(step)) = &witness.end else {
        panic!("the run crosses the window: {:?}", witness.end);
    };
    assert_eq!(step.delay.as_deref(), Some(&ratio(2, 1)));
    let [draw] = &step.draws[..] else {
        panic!("one delay draw: {:?}", step.draws);
    };
    assert_eq!((draw.choice, delay_of(draw).1), (Some(0), &ratio(2, 1)));
    assert_eq!(
        (replay_recorded(&world, "Probe", &verdict.provenance, witness))
            .expect("the sampled witness is readable"),
        SampledWitnessReplay::Reproduced
    );
    let mut later = copy_witness(witness);
    let Some(SampleEnd::Crossing(step)) = &mut later.end else {
        unreachable!("the witness crosses");
    };
    step.delay = Some(held(ratio(3, 1)));
    if let DrawValue::Delay { delay, .. } = &mut step.draws[0].value {
        *delay = held(ratio(3, 1));
    }
    assert_eq!(
        (replay_recorded(&world, "Probe", &verdict.provenance, &later))
            .expect("the sampled witness is readable"),
        (parity(0, Some(0))).expect("the authored replay expectation succeeds")
    );
    // The re-derived draws the replay compares the record with.
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let initial = timed
        .initial(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let windows = timed
        .scheduled_windows(&initial, &mut crate::route::TestRoot::new().exec())
        .expect("the windows read");
    let [window] = &windows[..] else {
        panic!("one racer: {windows:?}");
    };
    let derive = |seed: u64, q: u32| {
        fsl_eval::simulation::draw_timed_delay(
            timed.delay_law(window).expect("a delay law"),
            &window.intervals,
            fsl_eval::simulation::ChoicePoint {
                seed,
                trace: 0,
                step: 0,
                choice: 0,
            },
            q,
            &TestRoot::new().exec(),
        )
        .expect("the law draws")
    };
    let recorded = derive(424_242, 2);
    assert_eq!(
        (recorded.delay, recorded.consumed_choice),
        (held(ratio(2, 1)), true)
    );
    let reseeded_draw = derive(424_243, 2);
    assert_eq!(
        (reseeded_draw.delay, reseeded_draw.consumed_choice),
        (held(ratio(0, 1)), true),
        "k = 0 at seed 424243"
    );
    let coarse_draw = derive(424_242, 0);
    assert_eq!(
        (coarse_draw.delay, coarse_draw.consumed_choice),
        (held(ratio(0, 1)), false),
        "u = 0 at q 0, with no choice index"
    );
    let mut reseeded = copy_provenance(&verdict.provenance);
    reseeded.seed = 424_243;
    assert_eq!(
        (replay_recorded(&world, "Probe", &reseeded, witness))
            .expect("the sampled witness is readable"),
        (parity(0, Some(0))).expect("the authored replay expectation succeeds")
    );
    let mut coarse = copy_provenance(&verdict.provenance);
    coarse.delay_grid_bits = Some(0);
    assert_eq!(
        (replay_recorded(&world, "Probe", &coarse, witness))
            .expect("the sampled witness is readable"),
        (parity(0, Some(0))).expect("the authored replay expectation succeeds")
    );
}

/// FR-254-AC-10's fixture: `send` moves `phase` 0 to 1 after a
/// `uniform[0 ms, 4 ms]` delay; `Probe` asks it to by 1 ms.
fn window_world_uniform() -> crate::timed_world::World {
    timed_world_with(
        &[("send", &["phase"])],
        &format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             delay M::Call::send ~ uniform[0 ms, 4 ms];\n\
             workload Even on M {{ weight Call::send = 1; }}\n\
             {}",
            window_claim("probability >= 0.9 [eventually[0 ms, 1 ms] holds(c.phase = 1)]")
        ),
    )
}

/// A timed long-run fraction has no window, and the timed record checker
/// replays windowed runs only: a witness that records a timed run end, read
/// under a provenance with no time horizon, refuses `TimedUnsupported`
/// (`unsupported_projection`) rather than reaching the untimed checker,
/// which would read its delay draws as item draws.
#[trace("TC-709")]
#[test]
fn a_windowless_timed_witness_refuses_timed_unsupported() {
    let world = race_world("");
    let verdict = one_witness(&world, "Early", 64, 7);
    let witness = &verdict.witnesses[0];
    let mut windowless = copy_provenance(&verdict.provenance);
    windowless.timed_horizon = None;
    let refusal = replay_recorded(&world, "Early", &windowless, witness)
        .expect_err("the walk is not replayed");
    assert!(matches!(
        refusal,
        fsl_replay::statistical::SampledWitnessRefusal::Read(
            fsl_replay::statistical::WitnessReadStop::TimedUnsupported
        )
    ));
}

/// Ties of `discrete { 1 ms: 1 }` laws: `a` sets `inflight`, `b` sets `late`
/// and, with `middle`, `c` moves `phase` 0 to 2 while `a` moves it 0 to 1, so
/// `a` and `c` disable each other. `cost` 1 is declared on `a` only.
fn tie_world(middle: bool) -> crate::timed_world::World {
    let a_writes: &[&str] = if middle {
        &["inflight", "phase"]
    } else {
        &["inflight"]
    };
    let mut operations: Vec<(&str, &[&str])> = vec![("a", a_writes), ("b", &["late"])];
    let (mut extra, mut weight) = (String::new(), "");
    let a_pre = if middle { " and self.phase = 0" } else { "" };
    let a_post = if middle { " and self.phase = 1" } else { "" };
    if middle {
        operations.push(("c", &["phase"]));
        extra = "pre C using v on M::Call::c { self.phase = 0 }\n\
                 post Cd using v on M::Call::c { self.phase = 2 }\n\
                 delay M::Call::c ~ discrete { 1 ms: 1 };\n"
            .to_owned();
        weight = " weight Call::c = 1;";
    }
    timed_world_with(
        &operations,
        &format!(
            "pre A using v on M::Call::a {{ not self.inflight{a_pre} }}\n\
             post Ad using v on M::Call::a {{ self.inflight{a_post} }}\n\
             pre B using v on M::Call::b {{ not self.late }}\n\
             post Bd using v on M::Call::b {{ self.late }}\n\
             delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
             delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
             {extra}\
             reward cost on M::Call::a = 1;\n\
             workload Even on M {{ weight Call::a = 1; weight Call::b = 1;{weight} }}\n\
             {}",
            window_claim("probability >= 0.5 [eventually[0 ms, 5 ms] holds(c.inflight)]")
        ),
    )
}

/// The sampled run of `world` at `trace` over `[0, 5 ms]`, and its replay
/// from `steps` and `end` with no sampler.
fn tie_run(
    world: &crate::timed_world::World,
    trace: u64,
) -> fsl_eval::simulation::model::TimedSample {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("the workload checks");
    let initial = timed
        .initial(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    fsl_eval::simulation::model::sample_timed(
        &timed,
        &initial,
        workload,
        fsl_eval::simulation::ChoicePoint {
            seed: 7,
            trace,
            step: 0,
            choice: 0,
        },
        64,
        (&ratio(5, 1), 100),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the run samples")
}

fn tie_replay(
    world: &crate::timed_world::World,
    trace: u64,
    steps: &[fsl_eval::simulation::SampledStep],
    end: &SampleEnd,
) -> Result<fsl_eval::simulation::TimedReplay, fsl_eval::simulation::SampledReplayRefusal> {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("the workload checks");
    let initial = timed
        .initial(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    fsl_eval::simulation::replay_timed_record(
        &timed,
        &initial,
        workload,
        fsl_eval::simulation::ChoicePoint {
            seed: 7,
            trace,
            step: 0,
            choice: 0,
        },
        64,
        fsl_eval::simulation::TimedRecord { steps, end },
        &ratio(5, 1),
        &mut fsl_eval::simulation::model::AtOrigin,
        &mut crate::route::TestRoot::new().exec(),
    )
}

/// The tie-break draws among `draws`, as the selected items.
fn tie_picks(draws: &[Draw]) -> Vec<u32> {
    draws
        .iter()
        .filter_map(|draw| match draw.value {
            DrawValue::Item { selected } => Some(selected),
            DrawValue::Delay { .. } => None,
        })
        .collect()
}

/// FR-254 "Replay of draws", FSpec FR-420 "The race" (TC-709 step 7): `a`
/// and `b` tie at 1 ms and both are taken. Every draw of the race (two delay
/// draws with no index, one point each, and the tie-break at choice 0) is on
/// the race's first step, the second tied step records none, and the run
/// replays `Reproduced`; with the tie-break moved to the second step it
/// settles parity at the first step. FSpec FR-410-AC-15's rewards: the `a`
/// step records `cost` 1, the `b` step, whose operation declares no reward,
/// records none, and a `b` step recording `cost` 0 refuses `invalid-value`.
#[trace("TC-709", "FR-193-AC-7", "FSpec-FR-410-AC-15")]
#[test]
fn a_tie_across_two_taken_steps_records_every_race_draw_on_its_first_step() {
    let world = tie_world(false);
    let run = tie_run(&world, 0);
    let [first, second] = &run.steps[..] else {
        panic!("both tied steps are taken: {:?}", run.steps);
    };
    assert_eq!(first.delay.as_deref(), Some(&ratio(1, 1)));
    assert_eq!(second.delay.as_deref(), Some(&ratio(0, 1)));
    let delays: Vec<_> = first.draws.iter().take(2).map(|draw| draw.choice).collect();
    assert_eq!(delays, [None, None], "one-point laws draw no index");
    assert_eq!(first.draws.len(), 3, "{:?}", first.draws);
    assert_eq!(
        first.draws[2].choice,
        Some(0),
        "the tie-break is at choice 0"
    );
    assert_eq!(second.draws, []);
    assert!(matches!(
        tie_replay(&world, 0, &run.steps, &run.end),
        Ok(fsl_eval::simulation::TimedReplay::Reproduced(_))
    ));

    let mut moved = run.steps.clone();
    let tie = moved[0].draws.pop().expect("the tie-break");
    moved[1].draws.push(tie);
    let Ok(fsl_eval::simulation::TimedReplay::Disagrees(disagreement)) =
        tie_replay(&world, 0, &moved, &run.end)
    else {
        panic!("a tie-break on the later step disagrees");
    };
    assert_eq!(
        disagreement,
        SampledDisagreement::Draw {
            step: 0,
            choice: Some(0)
        }
    );

    let operation = |step: &fsl_eval::simulation::SampledStep| match &step.transition {
        TransitionId::Operation(transition) => transition.operation().to_owned(),
        TransitionId::Stutter => panic!("an operation step"),
    };
    let (a_step, b_step) = if operation(first).contains("Call/a") {
        (0, 1)
    } else {
        (1, 0)
    };
    let names = |step: &fsl_eval::simulation::SampledStep| -> Vec<String> {
        step.rewards
            .iter()
            .map(|(name, _)| name.as_str().to_owned())
            .collect()
    };
    assert_eq!(names(&run.steps[a_step]), ["cost"]);
    assert!(run.steps[b_step].rewards.is_empty());
    let mut zero_filled = run.steps.clone();
    let rewards = run.steps[a_step]
        .rewards
        .iter()
        .map(|(name, _)| {
            (
                fsl_replay_base::test_support::fixture_identifier(name.as_str()),
                Value::Integer(fixture_integer_value(0)),
            )
        })
        .collect();
    zero_filled[b_step].rewards =
        StorageBox::admitted(rewards, fixture_bounds(), fixture_storage())
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let refusal = tie_replay(&world, 0, &zero_filled, &run.end).expect_err("b declares no reward");
    match refusal {
        fsl_eval::simulation::SampledReplayRefusal::Rewards { step } => {
            assert_eq!(step, u64::try_from(b_step).expect("small"))
        }
        actual => panic!("expected rewards refusal, got {actual:?}"),
    };
}

/// After `a` or `c` wins the first pick, it disables the other and leaves
/// `b` as the only eligible identity. The first step records all three
/// delays and the first pick's draw. The second pick takes no draw.
#[trace("TC-709", "FR-193-AC-7", "FSpec-FR-420-AC-8")]
#[test]
fn a_disabled_tied_identity_takes_no_tie_break_draw() {
    let world = tie_world(true);
    let (trace, run) = (0_u64..64)
        .map(|trace| (trace, tie_run(&world, trace)))
        .find(|(_, run)| {
            run.steps
                .first()
                .is_some_and(|step| matches!(tie_picks(&step.draws).first(), Some(0 | 2)))
        })
        .expect("some trace picks a or c first");
    let [first, second] = &run.steps[..] else {
        panic!("two of the three tied steps are taken: {:?}", run.steps);
    };
    let indices: Vec<_> = first.draws.iter().map(|draw| draw.choice).collect();
    assert_eq!(indices, [None, None, None, Some(0)]);
    assert_eq!(first.probability.as_ref(), &ratio(1, 3));
    assert_eq!(second.probability.as_ref(), &ratio(1, 1));
    assert_eq!(second.draws, []);
    assert!(matches!(
        tie_replay(&world, trace, &run.steps, &run.end),
        Ok(fsl_eval::simulation::TimedReplay::Reproduced(_))
    ));
}

/// When `a` fires first, it disables positive `c`, exposing the zero-weight
/// fallback between `b` and `d`. If `b` fires next, it re-enables `c`,
/// which must then fire before the still-eligible `d` at the same instant.
#[trace("FSpec-FR-420-AC-8", "FSpec-TC-2118", "FR-193-AC-7")]
#[test]
fn a_reenabled_positive_identity_precedes_an_eligible_zero_identity() {
    let world = timed_world_with(
        &[
            ("a", &["phase"]),
            ("b", &["phase", "inflight"]),
            ("c", &["phase"]),
            ("d", &["late"]),
        ],
        &format!(
            "pre A using v on M::Call::a {{ self.phase = 0 }}\n\
             post Ad using v on M::Call::a {{ self.phase = 1 }}\n\
             pre B using v on M::Call::b {{ not self.inflight }}\n\
             post Bd using v on M::Call::b {{ self.inflight and \
                 self.phase = (if pre(self.phase) = 1 then 2 else pre(self.phase)) }}\n\
             pre C using v on M::Call::c {{ self.phase = 0 or self.phase = 2 }}\n\
             post Cd using v on M::Call::c {{ self.phase = 3 }}\n\
             pre D using v on M::Call::d {{ not self.late }}\n\
             post Dd using v on M::Call::d {{ self.late }}\n\
             delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
             delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
             delay M::Call::c ~ discrete {{ 1 ms: 1 }};\n\
             delay M::Call::d ~ discrete {{ 1 ms: 1 }};\n\
             workload Even on M {{ weight Call::a = 1; weight Call::b = 0; \
                 weight Call::c = 1; weight Call::d = 0; }}\n\
             {}",
            window_claim("probability >= 0.5 [eventually[0 ms, 5 ms] holds(c.phase = 3)]")
        ),
    );
    let (trace, run) = (0..64)
        .map(|trace| (trace, tie_run(&world, trace)))
        .find(|(_, run)| tie_picks(&run.steps[0].draws).starts_with(&[0, 0]))
        .expect("a trace chooses a and then b");
    let [a, b, c, d] = &run.steps[..] else {
        panic!("the four identities fire in one tie: {:?}", run.steps);
    };
    for (step, operation) in [(a, "Call/a"), (b, "Call/b"), (c, "Call/c"), (d, "Call/d")] {
        let TransitionId::Operation(taken) = &step.transition else {
            panic!("an operation step");
        };
        assert!(taken.operation().contains(operation), "{taken:?}");
    }
    assert_eq!(a.delay.as_deref(), Some(&ratio(1, 1)));
    assert_eq!(b.delay.as_deref(), Some(&ratio(0, 1)));
    assert_eq!(c.delay.as_deref(), Some(&ratio(0, 1)));
    assert_eq!(d.delay.as_deref(), Some(&ratio(0, 1)));
    assert_eq!(a.probability.as_ref(), &ratio(1, 2));
    assert_eq!(b.probability.as_ref(), &ratio(1, 2));
    assert_eq!(c.probability.as_ref(), &ratio(1, 1));
    assert_eq!(d.probability.as_ref(), &ratio(1, 1));
    assert_eq!(tie_picks(&a.draws), [0, 0]);
    let system = world.system();
    let root = TestRoot::new();
    for position in &run.run.positions()[1..] {
        let step = position.step().expect("the step entering this position");
        let step_post = system
            .state_key(step.post(), Default::default(), &root.exec())
            .expect("the step's discrete post-state has a key");
        let position_state = system
            .state_key(position.state().discrete(), Default::default(), &root.exec())
            .expect("the position's discrete state has a key");
        assert_eq!(step_post.1, position_state.1);
    }
    assert!(matches!(
        tie_replay(&world, trace, &run.steps, &run.end),
        Ok(fsl_eval::simulation::TimedReplay::Reproduced(_))
    ));
}

/// FR-254 "Draw derivation" (FSpec FR-420): at `q` 0 only a delay over a
/// window of positive length takes the grid value `u = 0` with no index; a
/// `discrete` law is a weighted choice and keeps its choice index. Two
/// `discrete { 1 ms: 1, 3 ms: 1 }` racers at seed 7, trace 0, step 0, `q` 0:
/// by hand, SHA-256 of `{"choice":"0","draw":"0","seed":"7","step":"0",
/// "trace":"0"}` is odd, so choice 0 selects item 1 (3 ms), and that of
/// choice 1 is even, so choice 1 selects item 0 (1 ms). The step records
/// both draws at indices 0 and 1, and the run replays `Reproduced` at `q` 0.
#[trace("TC-709", "FR-254-AC-10")]
#[test]
fn a_discrete_racer_at_q_zero_keeps_its_choice_index() {
    let world = two_point_world(
        "discrete { 1 ms: 1, 3 ms: 1 }",
        "probability >= 0.65 [eventually[0 ms, 2 ms] not holds(c.phase = 0)]",
        "0.05",
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("the workload checks");
    let initial = timed
        .initial(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let at = fsl_eval::simulation::ChoicePoint {
        seed: 7,
        trace: 0,
        step: 0,
        choice: 0,
    };
    let run = fsl_eval::simulation::model::sample_timed(
        &timed,
        &initial,
        workload,
        at,
        0,
        (&ratio(4, 1), 100),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the run samples");
    let first = run.steps.first().expect("a step is taken");
    let drawn: Vec<_> = first
        .draws
        .iter()
        .map(|draw| (draw.choice, delay_of(draw).1.fixture_copy()))
        .collect();
    assert_eq!(
        drawn,
        [(Some(0), ratio(3, 1)), (Some(1), ratio(1, 1))],
        "both discrete draws keep their index at q 0"
    );
    assert_eq!(first.delay.as_deref(), Some(&ratio(1, 1)));
    let replayed = fsl_eval::simulation::replay_timed_record(
        &timed,
        &initial,
        workload,
        at,
        0,
        fsl_eval::simulation::TimedRecord {
            steps: &run.steps,
            end: &run.end,
        },
        &ratio(4, 1),
        &mut fsl_eval::simulation::model::AtOrigin,
        &mut crate::route::TestRoot::new().exec(),
    );
    assert!(
        matches!(
            replayed,
            Ok(fsl_eval::simulation::TimedReplay::Reproduced(_))
        ),
        "{replayed:?}"
    );
}

/// TC-709 step 9: the time-window measures of FR-204-AC-27 and AC-28 decided
/// exactly over the digital timed product, under `Even`.
mod time_window_exact {
    use super::*;
    use base64::engine::general_purpose::URL_SAFE_NO_PAD;
    use base64::Engine as _;
    use fsl_analyze::analyze::AnalyzeRecord;
    use fsl_replay::{
        ExactProbabilityCertificate, ExactProbabilityCertificateCheck, ProbabilityCertificateRule,
        ProbabilityDocumentError,
    };
    use serde_json::{json, Value as Json};

    const W1: &str =
        "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= 0.25";
    const STEPS_12: &str =
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]";
    const STEPS_5: &str =
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2]";

    mod time_window_f3;

    fn request(
        world: &crate::timed_world::World,
    ) -> fsl_analyze::exact_probabilistic::ProductRequest<'_> {
        request_with(
            world,
            fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        )
    }

    fn request_with(
        world: &crate::timed_world::World,
        limits: fsl_analyze::exact_probabilistic::ExactProbLimits,
    ) -> fsl_analyze::exact_probabilistic::ProductRequest<'_> {
        fsl_analyze::exact_probabilistic::ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim: crate::claims::claim_ref(world.package.checker_record(), "Probe"),
            limits,
        }
    }

    fn analyze(
        item: fsl_analyze::analyze::AnalyzeItem<'_>,
    ) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
        let engines =
            fsl_analyze::analyze::Engines::fsl().expect("the linked engines are admitted");
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let record = fsl_analyze::analyze::analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0);
        (record, output_admission)
    }

    fn settle(
        world: &crate::timed_world::World,
    ) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
        analyze(fsl_analyze::analyze::exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            request(world),
            crate::route::value_limits(),
        ))
    }

    /// The initial value a refuting `time-window-measure` subsystem document
    /// certifies (FSpec FR-413 "Subsystem certificate").
    fn subsystem_value(record: &AnalyzeRecord) -> Option<Rational> {
        let witness = record.probabilistic_counterexample.as_ref()?;
        let evidence = witness.evidence();
        let document: Json =
            serde_json::from_slice(evidence.subsystem.as_ref()?.as_bytes()).ok()?;
        let initial = URL_SAFE_NO_PAD.encode(evidence.initial_key.as_bytes());
        let row = document["values"]
            .as_array()?
            .iter()
            .find(|row| row["state"] == initial)?;
        let part = |name: &str| -> Option<Integer> {
            Some(fixture_integer_value(i128::from(
                row["value"][name].as_str()?.parse::<i64>().ok()?,
            )))
        };
        let context = fsl_replay_base::test_support::prelude::FixtureContext::new();
        let numerator = part("numerator")?;
        let denominator = part("denominator")?;
        Some(
            Rational::from_parts(
                &numerator,
                &denominator,
                context.bounds(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
        )
    }

    /// The exact route's outcome word for `Probe` and the value it settles
    /// with: a proof's certified value, a refuted mean's subsystem value, or
    /// for a refuted `>= θ` event `1 - m`, `m` the mass of the replayed
    /// violating paths (each row's paths carry the whole violating mass).
    fn exact_settled(world: &crate::timed_world::World) -> (String, Option<Rational>) {
        let (record, mut _record_output_owner) = settle(world);
        let Some(_terminal) = record.terminal() else {
            // A typed stop settles no terminal record (FR-203-AC-22).
            let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement
            else {
                panic!("a terminal record or a disposition: {record:#?}");
            };
            let cause = disposed
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.code.cause().to_owned())
                .unwrap_or_default();
            return (format!("{:?}/{cause}", disposed.kind).to_lowercase(), None);
        };
        let value = if let Some(evidence) = record.exact_probabilistic.as_ref() {
            Some(evidence.value.fixture_copy())
        } else if let Some(value) = subsystem_value(&record) {
            Some(value)
        } else {
            record.probabilistic_counterexample.as_ref().map(|witness| {
                fixture_sub(
                    &ratio(1, 1),
                    witness.mass().expect("replayed path-set mass"),
                )
            })
        };
        let outcome = serde_json::to_value(
            record
                .outcome_item(
                    &world.package,
                    &TestRoot::new().exec(),
                    &mut _record_output_owner,
                )
                .expect("the original native terminal writes an outcome")
                .expect("the outcome is spelled"),
        )
        .expect("the outcome serializes");
        let word = outcome["result"]
            .as_str()
            .expect("a result word")
            .to_owned();
        (word, value)
    }

    fn proved(value: Rational) -> (String, Option<Rational>) {
        ("proved".to_owned(), Some(value))
    }

    fn refuted(value: Rational) -> (String, Option<Rational>) {
        ("refuted".to_owned(), Some(value))
    }

    fn send(reply_ms: u32, rewards: &str, claim: &str) -> crate::timed_world::World {
        window_world(2, Some(reply_ms), rewards, claim)
    }

    /// FR-204-AC-28's `retry` variants: `retry` (pre and post `phase = 1`)
    /// given `0 ms` at cost `retry_cost`, `reply` given `reply`.
    fn retried(reply: &str, retry_cost: u32, claim: &str) -> crate::timed_world::World {
        timed_world_with(
            &[
                ("send", &["phase"]),
                ("reply", &["phase"]),
                ("retry", &["phase"]),
            ],
            &format!(
                "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
                 post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
                 delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
                 pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
                 post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
                 delay M::Call::reply ~ discrete {{ {reply} }};\n\
                 pre Retry using v on M::Call::retry {{ self.phase = 1 }}\n\
                 post Retried using v on M::Call::retry {{ self.phase = 1 }}\n\
                 delay M::Call::retry ~ discrete {{ 0 ms: 1 }};\n\
                 {COSTS}reward cost on M::Call::retry = {retry_cost};\n\
                 workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; \
                 weight Call::retry = 1; }}\n\
                 {}",
                window_claim(claim)
            ),
        )
    }

    /// FSpec FR-421-AC-15 and FR-204-AC-27: `[0, 5]` reads positions 0 and
    /// 2 ms, weighing 1 (P false) and 3 (P true, `reply` landing at 12 ms):
    /// `3/4`; `[0, 1]` reads position 0 only: `0/1`; with `reply` at 3 ms the
    /// position at 5 ms is in the window and weighs 0: `3/(1 + 3 + 0)`.
    #[trace("TC-709", "FR-204-AC-27", "FSpec-FR-421-AC-15")]
    #[test]
    fn exact_weighted_window_fractions() {
        assert_eq!(exact_settled(&send(10, COSTS, W1)), refuted(ratio(3, 4)));
        assert_eq!(
            exact_settled(&send(
                10,
                COSTS,
                "mean of (fraction holds(c.phase = 1) over [0, 1 ms] weighted by cost) <= 0.25"
            )),
            proved(ratio(0, 1))
        );
        assert_eq!(exact_settled(&send(3, COSTS, W1)), refuted(ratio(3, 4)));
    }

    /// FSpec FR-421-AC-16 and FR-204-AC-27: `a` at 0, `b` at 12 ms, 2 steps
    /// and cost `1 + 3`: both prove 1.
    #[trace("TC-709", "FR-204-AC-27", "FSpec-FR-421-AC-16")]
    #[test]
    fn exact_steps_and_accumulate_within_twelve() {
        for claim in [
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]",
            "probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 4]",
        ] {
            assert_eq!(exact_settled(&send(10, COSTS, claim)), proved(ratio(1, 1)), "{claim}");
        }
    }

    /// FSpec FR-421-AC-17 and FR-204-AC-27: within 11 ms the position at
    /// 12 ms is outside, so each measure is censored and `<= 5` holds on no
    /// run: value 0.
    #[trace("TC-709", "FR-204-AC-27", "FSpec-FR-421-AC-17")]
    #[test]
    fn exact_censored_windows_refute() {
        for claim in [
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 11 ms <= 5]",
            "probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms <= 5]",
            "probability >= 0.5 [accumulate cost from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms <= 5]",
        ] {
            assert_eq!(exact_settled(&send(10, COSTS, claim)), refuted(ratio(0, 1)), "{claim}");
        }
    }

    /// The window clock at its cap: with `reply` at 3 ms the fraction is still
    /// collecting at `w = H + 1`, where `x` (cap 10 from the invariant) still
    /// takes delays; the checker offers them as the producer does, so the
    /// honest document is accepted: `3/4`.
    #[trace("TC-709", "FR-204-AC-36")]
    #[test]
    fn exact_window_at_its_cap_keeps_the_admissible_delays() {
        let rewards =
            format!("{COSTS}time invariant Early when {{ self.phase = 0 }} {{ self.x <= 9 ms }}\n");
        assert_eq!(exact_settled(&send(3, &rewards, W1)), refuted(ratio(3, 4)));
    }

    /// FR-204-AC-28: `retry` at 0 ms always beats `reply` at 10 ms, a time-lock
    /// at window clock 2: `[0, 5]` locks before completing (0), `[0, 1]`
    /// completes when `send` lands at 2 (`1/1`), and the active steps measure
    /// is censored (0).
    #[trace("TC-709", "FR-204-AC-28")]
    #[test]
    fn exact_zeno_retry_is_a_time_lock() {
        let zeno = |claim| retried("10 ms: 1", 0, claim);
        assert_eq!(
            exact_settled(&zeno(
                "mean of (fraction holds(c.phase = 0) over [0, 5 ms] weighted by cost) <= 0.25"
            )),
            proved(ratio(0, 1))
        );
        assert_eq!(
            exact_settled(&zeno(
                "mean of (fraction holds(c.phase = 0) over [0, 1 ms] weighted by cost) <= 0.25"
            )),
            refuted(ratio(1, 1))
        );
        assert_eq!(exact_settled(&zeno(STEPS_5)), refuted(ratio(0, 1)));
    }

    /// FR-204-AC-28: `retry` and `reply` tie at 2 ms and fire once in each
    /// order, each tied step weighing the position it leaves with its own
    /// cost: `3/4` in both orders; steps 2 or 3, so `<= 2` w.p. `1/2`; with
    /// `retry` at cost 1 the second order weighs `4/5`: `(3/4 + 4/5)/2`.
    #[trace("TC-709", "FR-204-AC-28")]
    #[test]
    fn exact_tied_rows_read_each_step() {
        assert_eq!(
            exact_settled(&retried("0 ms: 1", 0, W1)),
            refuted(ratio(3, 4))
        );
        assert_eq!(
            exact_settled(&retried("0 ms: 1", 0, STEPS_5)),
            proved(ratio(1, 2))
        );
        assert_eq!(
            exact_settled(&retried("0 ms: 1", 1, W1)),
            refuted(ratio(31, 40))
        );
    }

    /// A leaky zero-delay cycle under `Even`: `reply` draws 0 or 1 ms, and on
    /// 1 ms `retry` wins alone at 2 ms and the race is drawn again, so `p1`
    /// returns to itself w.p. `1/2` (weighing 0); on 0 ms the two tie and end
    /// at `phase = 2`. The fraction is `3/(1 + 3)` on every run. Steps: `1 +
    /// k` retries, then 1 (`reply` first) or 2: `<= 2` only for `k = 0` and
    /// `reply` first, `1/2 · 1/2 = 1/4`.
    #[trace("TC-709", "FR-204-AC-36")]
    #[test]
    fn exact_leaky_zero_delay_cycle() {
        let leaky = |claim| retried("0 ms: 1, 1 ms: 1", 0, claim);
        assert_eq!(exact_settled(&leaky(W1)), refuted(ratio(3, 4)));
        assert_eq!(
            exact_settled(&leaky(
                "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= 0.8"
            )),
            proved(ratio(3, 4))
        );
        assert_eq!(
            exact_settled(&leaky(
                "probability >= 0.2 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2]"
            )),
            proved(ratio(1, 4))
        );
        assert_eq!(exact_settled(&leaky(STEPS_5)), refuted(ratio(1, 4)));
    }

    /// FSpec FR-407-AC-28 and FR-204-AC-28: over `[0 ms, 1 ms]` the window is
    /// the position of `phase = 0` at stamp 0 alone, and `send` (no declared
    /// cost, so 0) leaves it, so the weighted fraction is `0/0`: undefined, a
    /// division by zero. Every run reads it, so the claim evaluates undefined
    /// at a state of mass 1 and settles `refuted` (FR-411 "Undefined
    /// evaluation"), with an undefined path of mass 1 at the fraction's value.
    #[trace("TC-709", "FR-204-AC-28", "FSpec-FR-407-AC-28")]
    #[test]
    fn exact_zero_weight_window_refutes_as_undefined() {
        let world = send(
            10,
            "reward cost on M::Call::reply = 3;\n",
            "mean of (fraction holds(c.phase = 1) over [0, 1 ms] weighted by cost) <= 0.25",
        );
        let (record, mut _record_output_owner) = settle(&world);
        let terminal = record.terminal().expect("a refutation, not a typed stop");
        assert!(matches!(
            terminal.value().native_value(),
            TerminalValue::Refuted
        ));
        let undefined = record
            .probabilistic_counterexample
            .as_ref()
            .and_then(|token| token.undefined())
            .expect("the undefined evidence");
        assert_eq!(
            undefined.evaluation.site.locus,
            UndefinedLocus::FractionValue
        );
        assert!(matches!(
            undefined.evaluation.cause,
            UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
        ));
        // One path reaches the read, and every run takes it: mass 1.
        assert_eq!(undefined.path.paths.len(), 1);
        assert_eq!(
            record
                .probabilistic_counterexample
                .as_ref()
                .and_then(|token| token.mass().map(FixtureCheckedCopy::fixture_copy)),
            Some(ratio(1, 1))
        );
    }

    /// FSpec FR-407-AC-28 and FR-204-AC-28: the undefined-window replay
    /// compares the site's clock valuation with the final product key's own
    /// live clocks, not only its timestamp. The honest witness reproduces; one
    /// with a forged clock valuation under the true timestamp is refused as
    /// parity.
    #[trace("TC-709", "FR-204-AC-28", "FSpec-FR-407-AC-28")]
    #[test]
    fn undefined_window_replay_rejects_a_forged_clock_valuation() {
        let world = send(
            10,
            "reward cost on M::Call::reply = 3;\n",
            "mean of (fraction holds(c.phase = 1) over [0, 1 ms] weighted by cost) <= 0.25",
        );
        let (record, mut _record_output_owner) = settle(&world);
        let undefined = record
            .probabilistic_counterexample
            .as_ref()
            .and_then(|token| token.undefined())
            .expect("the undefined evidence");
        let subject = world.checker();
        let limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
        assert!(matches!(
            subject.replay_undefined(&undefined.path.item, undefined, &limits, &Cancel::new()),
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ));
        let mut forged = fsl_replay::ProbabilityUndefinedWitness {
            path: copy_witness_with_system(&world.system(), &undefined.path),
            evaluation: undefined
                .evaluation
                .copy_within(fixture_bounds(), fixture_storage())
                .expect("the undefined evaluation copies"),
            product_state: undefined.product_state.clone(),
        };
        let point = forged
            .evaluation
            .site
            .time
            .as_mut()
            .expect("the undefined site records its time");
        point.clocks.push(ratio(7, 1));
        assert!(matches!(
            subject.replay_undefined(&forged.path.item, &forged, &limits, &Cancel::new()),
            Ok(fsl_replay::ProbabilityWitnessReplay::Parity)
        ));
    }

    /// AC-27's `Send` with `reply` taking `reply` (a `discrete` support, or,
    /// with `None`, no operation taking a `delay` line: free delays), `extra`
    /// declarations and the claim read under `scheduler`.
    fn send_under(
        reply: Option<&str>,
        extra: &str,
        scheduler: &str,
        claim: &str,
    ) -> crate::timed_world::World {
        // With no support given, neither operation has a `delay` line: a
        // free subject, digital as it cannot time-lock.
        let (send_delay, reply_delay) = match reply {
            Some(support) => (
                "delay M::Call::send ~ discrete { 2 ms: 1 };\n".to_owned(),
                format!("delay M::Call::reply ~ discrete {{ {support} }};\n"),
            ),
            None => (String::new(), String::new()),
        };
        timed_world_with(
            &[("send", &["phase"]), ("reply", &["phase"])],
            &format!(
                "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
                 post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
                 {send_delay}\
                 pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
                 post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
                 {reply_delay}{COSTS}{extra}\
                 workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
                 probabilistic Probe using ev on M over (c: M::Call) under {scheduler} on origin\n\
                 with alpha 0.4, beta 0.4, indifference 0.05\n\
                 {{ {claim} }}\n"
            ),
        )
    }

    /// FR-204-AC-54: over AC-27's `Send` with free delays under `Even`, the
    /// workload names the identity and the scheduler the delay of `send`
    /// (within or past the window), so the value is the minimum for `>=` and
    /// the maximum for `<=`. Hand values: with `send` within 5 ms the window
    /// holds phase 1 and `reply` leaves it at cost 3, `t/T = 3/4`; with `send`
    /// past 5 ms the window holds phase 0 only (`send` costs 1), `t = 0`,
    /// `T = 1`: 0. Within 12 ms `reply` completes in time (2 steps, payoff 1)
    /// or is censored (payoff 0).
    #[trace("TC-709", "FR-204-AC-54")]
    #[test]
    fn exact_free_delay_window_rows_settle_under_a_workload() {
        let rows = [
            (W1, "<= 0.25", "<= 0.25", refuted(ratio(3, 4))),
            (W1, "<= 0.25", ">= 0.25", refuted(ratio(0, 1))),
            (W1, "<= 0.25", "<= 0.8", proved(ratio(3, 4))),
            (STEPS_12, ">= 0.5", ">= 0.5", refuted(ratio(0, 1))),
            // A refuted event reads `1 - m`, `m` the replayed mass of the violating
            // paths: the scheduler that makes `reply` land in time gives them
            // mass 1, so the event probability is 1 and the helper reads 0.
            (STEPS_12, ">= 0.5", "<= 0.5", refuted(ratio(0, 1))),
        ];
        for (claim, from, to, expected) in rows {
            let claim = if let Some(stem) = claim.strip_suffix(from) {
                format!("{stem}{to}")
            } else {
                claim.replace(from, to)
            };
            assert_eq!(
                exact_settled(&send_under(None, "", "Even", &claim)),
                expected,
                "{claim}"
            );
        }
        // The `<= 0.8` proof's FR-920 document states the workload maximum, the
        // separate checker accepts it, and it refuses the same document with
        // the certified value forged.
        let claim = format!("{}<= 0.8", &W1[..W1.len() - "<= 0.25".len()]);
        let world = send_under(None, "", "Even", &claim);
        let (record, mut _record_output_owner) = settle(&world);
        let terminal = record.terminal().expect("a proof");
        let bytes = terminal
            .exact_certificate_document()
            .expect("a retained document")
            .to_vec();
        let document: Json = serde_json::from_slice(&bytes).expect("canonical JSON");
        assert_eq!(document["objective"]["optimization"], "workload-maximum");
        let probe = crate::claims::claim_ref(world.package.checker_record(), "Probe");
        let identity = fsl_analyze::analyze::claim_identity(probe).expect("identity");
        let limits = fsl_replay::ProbabilityDocumentLimits {
            bytes: 1 << 20,
            storage_bytes: 1 << 22,
            states: 4096,
            edges: 65_536,
            scalar_bits: 1 << 20,
            state_edge_visits: fsl_replay::ExactProbLimits::default().max_state_edge_visits,
        };
        let check = |bytes: &[u8]| {
            world.checker().check_document(
                world.package.checked().probabilistic_model().claims(),
                &identity,
                bytes,
                limits,
                &Cancel::new(),
            )
        };
        assert!(
            matches!(
                check(&bytes),
                Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(_))
            ),
            "the honest document is accepted"
        );
        let text = String::from_utf8(bytes).expect("UTF-8 JSON");
        let forged = text.replacen("\"numerator\":\"3\"", "\"numerator\":\"1\"", 1);
        assert_ne!(forged, text, "the document names the value 3/4");
        assert!(
            !matches!(
                check(forged.as_bytes()),
                Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(_))
            ),
            "a forged value is not accepted"
        );
    }

    /// FR-204-AC-37: on the region
    /// route under a workload and under every scheduler, the window claim
    /// stops typed, with no value (pending QSL-3683).
    #[trace("TC-709", "FR-204-AC-37")]
    #[test]
    fn exact_pending_window_forms_stop_typed() {
        let pending = ("unsupported/not-yet-implemented".to_owned(), None);
        assert_eq!(
            exact_settled(&send_under(
                Some("10 ms: 1"),
                "time invariant Early when { self.phase = 0 } { self.x < 9 ms }\n",
                "every scheduler",
                W1
            )),
            pending,
            "region route under every scheduler"
        );
        // Free delays under a workload are decided (FR-204-AC-54): the
        // scheduler delays `send` within the window, so the fraction is 3/4,
        // above 0.25.
        assert_eq!(
            exact_settled(&send_under(None, "", "Even", W1)),
            ("refuted".to_owned(), Some(ratio(3, 4))),
            "free delays"
        );
        assert_eq!(
            exact_settled(&send_under(
                Some("10 ms: 1"),
                "time invariant Early when { self.phase = 0 } { self.x < 9 ms }\n",
                "Even",
                W1
            )),
            pending,
            "region route"
        );
    }

    /// FR-204-AC-37: with a fairness set, with mixed given and free delays,
    /// and over a free subject that can time-lock, the region process is not
    /// built: each window claim settles `incomplete`, route unavailable,
    /// never `unsupported`.
    #[trace("TC-709", "FR-204-AC-37")]
    #[test]
    fn exact_window_forms_without_a_built_region_are_route_unavailable() {
        for (route, world) in [
            (
                "fairness set",
                send_under(
                    Some("10 ms: 1"),
                    "",
                    "every scheduler fair weak Call::send",
                    W1,
                ),
            ),
            (
                "mixed delays",
                send_under(
                    None,
                    "delay M::Call::send ~ discrete { 2 ms: 1 };\n",
                    "every scheduler",
                    W1,
                ),
            ),
            (
                "free delays with a time-lock",
                send_under(
                    None,
                    "time invariant Done when { self.phase = 2 } { self.x <= 9 ms }\n",
                    "every scheduler",
                    W1,
                ),
            ),
        ] {
            let (record, mut _record_output_owner) = settle(&world);
            assert_incomplete_terminal_fields(
                (record.terminal().map(|terminal| terminal.value()))
                    .expect("the item settles a terminal value"),
                &(TerminalValue::Incomplete(
                    fsl_replay::IncompleteCause::RouteUnavailableRegionMdp,
                )),
            );
        }
    }

    /// FR-204-AC-37: with `retry` at cost 1 on the leaky cycle each retry
    /// adds weight 1 at `phase = 1`, the sums grow without bound, and the
    /// build stops `incomplete` at `max_states`.
    #[trace("TC-709", "FR-204-AC-37")]
    #[test]
    fn exact_positive_reward_zero_delay_loop_stops_at_max_states() {
        let world = retried("0 ms: 1, 1 ms: 1", 1, W1);
        let mut limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
        limits.model.limits.max_states = 64;
        let (record, mut _record_output_owner) =
            analyze(fsl_analyze::analyze::exact_probabilistic_item(
                fsl_foundation::RequestIndex::new(0),
                request_with(&world, limits),
                crate::route::value_limits(),
            ));
        assert_incomplete_terminal_fields(
            (record.terminal().map(|terminal| terminal.value()))
                .expect("the item settles a terminal value"),
            &(TerminalValue::Incomplete(fsl_replay::IncompleteCause::Stopped {
                stop: Box::new(
                    fsl_replay::ModelCheckLimit::ExactProbMaxStates.stop_record(64, None),
                ),
            })),
        );
    }

    /// The positive-reward `finish` loop stops at its route's finite builder
    /// storage ceiling, before it can exhaust process memory.
    #[trace("TC-3248", "FR-1053-AC-2")]
    #[test]
    fn builder_storage_stops_the_positive_reward_timed_loop_before_memory_exhaustion() {
        let world = timed_world_with(
            &[
                ("send", &["phase"]),
                ("reply", &["phase"]),
                ("finish", &["phase"]),
            ],
            &format!(
                "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
                 post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
                 delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
                 pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
                 post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
                 delay M::Call::reply ~ discrete {{ 0 ms: 1 }};\n\
                 pre Finish using v on M::Call::finish {{ self.phase >= 1 }}\n\
                 post Finished using v on M::Call::finish {{ self.phase = 2 }}\n\
                 delay M::Call::finish ~ discrete {{ 0 ms: 1 }};\n\
                 {COSTS}reward cost on M::Call::finish = 1;\n\
                 workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; \
                 weight Call::finish = 1; }}\n\
                 probabilistic Probe using ev on M over (c: M::Call) \
                 under every scheduler on origin with alpha 0.4, beta 0.4, \
                 indifference 0.05 {{ mean of (fraction holds(c.phase = 1) \
                 over [0, 5 ms] weighted by cost) <= 0.58 }}\n"
            ),
        );

        use fsl_analyze::exact_probabilistic::{
            build_product, ItemExec, ProductRefusal, ProductStop,
        };
        use fsl_foundation::stop_record::StopCause;
        let bound = 1 << 20;
        let root = TestRoot::new();
        let ctx = fsl_replay_spine::route::route_ctx(
            root.bounds(),
            filament_eval::StorageLimits {
                builder_bytes: bound,
                pending_bytes: crate::route::STORAGE_BYTES,
            },
        );
        let request = request(&world);
        let item = ItemExec::new(ctx, request.limits.max_state_edge_visits);
        let result = build_product(
            request,
            &item,
            &Cancel::new(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        );
        let Err(ProductRefusal::Stopped(ProductStop::Record(stop))) = result else {
            panic!("the product must stop at its builder bound: {result:?}");
        };
        assert_eq!(stop.cause, StopCause::StorageLimit);
        assert_eq!(stop.setting, Some("storage.builder_bytes"));
        assert_eq!(stop.bound, Some(bound));
    }

    /// FR-1053-AC-1: state-count exhaustion keeps the existing typed
    /// `ExactProbMaxStates` cause and reports the configured state count as
    /// `value` with its corresponding setting. The request override case is
    /// specified in TC-3248 for the implementation change that adds the new
    /// request field.
    #[trace("TC-3248", "FR-1053-AC-1")]
    #[test]
    fn state_count_exhaustion_reports_its_configured_limit() {
        let world = timed_world_with(
            &[
                ("send", &["phase"]),
                ("reply", &["phase"]),
                ("finish", &["phase"]),
            ],
            &format!(
                "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
                 post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
                 delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
                 pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
                 post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
                 delay M::Call::reply ~ discrete {{ 0 ms: 1 }};\n\
                 pre Finish using v on M::Call::finish {{ self.phase >= 1 }}\n\
                 post Finished using v on M::Call::finish {{ self.phase = 2 }}\n\
                 delay M::Call::finish ~ discrete {{ 0 ms: 1 }};\n\
                 {COSTS}reward cost on M::Call::finish = 1;\n\
                 workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; \
                 weight Call::finish = 1; }}\n\
                 probabilistic Probe using ev on M over (c: M::Call) \
                 under every scheduler on origin with alpha 0.4, beta 0.4, \
                 indifference 0.05 {{ mean of (fraction holds(c.phase = 1) \
                 over [0, 5 ms] weighted by cost) <= 0.58 }}\n"
            ),
        );

        let mut limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
        limits.model.limits.max_states = 64;
        let (record, mut _record_output_owner) =
            analyze(fsl_analyze::analyze::exact_probabilistic_item(
                fsl_foundation::RequestIndex::new(0),
                request_with(&world, limits),
                crate::route::value_limits(),
            ));
        assert!(
            matches!(
                record.terminal().map(|terminal| terminal.value()),
                Some(TerminalValue::Incomplete(IncompleteCause::Stopped { stop }))
                    if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
                        && stop.bound == Some(64)
            ),
            "the product stops at the configured state count: {record:#?}"
        );
        let item = record
            .outcome_item(
                &world.package,
                &TestRoot::new().exec(),
                &mut _record_output_owner,
            )
            .expect("a terminal outcome item")
            .expect("the outcome item spells");
        let wire = serde_json::to_value(item).expect("the outcome serializes");
        assert_eq!(wire["cause"]["limit"], "max_states", "{wire:#?}");
        assert_eq!(wire["cause"]["value"], 64, "{wire:#?}");
        assert_eq!(
            wire["cause"]["setting"], "exact_prob.max_states",
            "{wire:#?}"
        );
    }

    /// TC-709 step 9: each FR-204-AC-27 claim's sampled estimate (step 5's
    /// method and seed) equals its exact value; every run is deterministic.
    #[trace("TC-709", "FR-204-AC-27")]
    #[test]
    fn sampled_estimates_agree_with_the_exact_values() {
        for (reply_ms, claim) in [
            (10, W1),
            (
                10,
                "mean of (fraction holds(c.phase = 1) over [0, 1 ms] weighted by cost) <= 0.25",
            ),
            (3, W1),
            (
                10,
                "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]",
            ),
            (
                10,
                "probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 4]",
            ),
            (
                10,
                "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 11 ms <= 5]",
            ),
            (
                10,
                "probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms <= 5]",
            ),
            (
                10,
                "probability >= 0.5 [accumulate cost from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms <= 5]",
            ),
        ] {
            let world = send(reply_ms, COSTS, claim);
            let (estimate, _) = measured(&world);
            assert_eq!(estimate, exact_settled(&world).1, "{claim}");
        }
    }

    // --- FR-921-AC-8 (TC-2490) ------------------------------------------------

    fn check(
        world: &crate::timed_world::World,
        document: &Json,
    ) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
        let claims = world.package.checked().probabilistic_model();
        let identity = fsl_analyze::analyze::claim_identity(crate::claims::claim_ref(
            world.package.checker_record(),
            "Probe",
        ))
        .expect("an identity");
        world.checker().check_document(
            claims.claims(),
            &identity,
            &serde_json::to_vec(document).expect("serializes"),
            fsl_replay::ProbabilityDocumentLimits {
                states: 4096,
                edges: 65_536,
                ..crate::long_run_support::limits()
            },
            &Cancel::new(),
        )
    }

    fn rejected(world: &crate::timed_world::World, document: &Json) -> ProbabilityCertificateRule {
        match check(world, document) {
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => rejection.rule,
            other => panic!("expected a rejection, got {other:?}"),
        }
    }

    /// The document of a refuted mean (its subsystem) or of a proof.
    fn document_of(record: &AnalyzeRecord) -> Json {
        let bytes = match record.probabilistic_counterexample.as_ref() {
            Some(witness) => witness
                .evidence()
                .subsystem
                .as_ref()
                .expect("a mean refutation carries its document")
                .as_bytes()
                .to_vec(),
            None => record
                .terminal()
                .and_then(|terminal| terminal.exact_certificate_document())
                .expect("a proof retains its document")
                .to_vec(),
        };
        let document: Json = serde_json::from_slice(&bytes).expect("a JSON document");
        assert_eq!(
            document["objective"]["timed"]["form"],
            "time-window-measure"
        );
        document
    }

    /// `document` with the first value row's key changed by `edit`.
    fn with_key(document: &Json, edit: impl Fn(&mut Json) -> bool) -> Json {
        let mut altered = document.clone();
        let rows = altered["values"].as_array_mut().expect("value rows");
        for row in rows {
            let bytes = URL_SAFE_NO_PAD
                .decode(row["state"].as_str().expect("a key"))
                .expect("a base64 key");
            let mut key: Json = serde_json::from_slice(&bytes).expect("a JSON key");
            if edit(&mut key) {
                row["state"] =
                    json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&key).expect("serializes")));
                return altered;
            }
        }
        panic!("no key to edit");
    }

    /// FR-921-AC-8: AC-27's mean document with its values set to `1/2` is
    /// rejected `InequalityFails`; with one key's window clock raised by 1,
    /// and the `steps ... within 12 ms <= 2` document with a `complete` phase
    /// made `censored`, each is rejected `Malformed`; with `form` `deadline`
    /// or `elapsed-quantile` it is refused `ObjectiveMismatch`, and with
    /// `optimization` `minimum` `OptimizationMismatch`.
    #[trace("TC-2490", "FR-921-AC-8")]
    #[test]
    fn tampered_window_documents_are_rejected() {
        let world = send(10, COSTS, W1);
        let (tampered, mut _tampered_output_owner) =
            analyze(fsl_analyze::analyze::exact_probabilistic_item_tampered(
                fsl_foundation::RequestIndex::new(0),
                request(&world),
                |certificate: &mut ExactProbabilityCertificate| {
                    for entry in &mut certificate.values {
                        entry.value = ratio(1, 2);
                    }
                },
                crate::route::value_limits(),
            ));
        assert!(
            matches!(
                tampered.terminal().map(|terminal| terminal.value()),
                Some(TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::CertificateRejected {
                        rule: fsl_replay::CertificateRule::InequalityFails,
                        ..
                    }
                ))
            ),
            "{tampered:#?}"
        );
        let mean = document_of(&settle(&world).0);
        let raised = with_key(&mean, |key| {
            let slot = &mut key[4][1][5];
            let Some(w) = slot[2].as_str().and_then(|w| w.parse::<u64>().ok()) else {
                return false;
            };
            if w >= 5 {
                return false;
            }
            slot[2] = json!((w + 1).to_string());
            true
        });
        assert_eq!(
            rejected(&world, &raised),
            ProbabilityCertificateRule::Malformed
        );
        let steps_world = send(
            10,
            COSTS,
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]",
        );
        let steps = document_of(&settle(&steps_world).0);
        let censored = with_key(&steps, |key| {
            if key[5][2] != json!("complete") {
                return false;
            }
            key[5][2] = json!("censored");
            true
        });
        assert_eq!(
            rejected(&steps_world, &censored),
            ProbabilityCertificateRule::Malformed
        );
        for form in ["deadline", "elapsed-quantile"] {
            let mut renamed = mean.clone();
            renamed["objective"]["timed"]["form"] = json!(form);
            assert!(
                matches!(
                    check(&world, &renamed),
                    Err(ProbabilityDocumentError::ObjectiveMismatch)
                ),
                "{form}"
            );
        }
        let mut minimum = mean.clone();
        minimum["objective"]["optimization"] = json!("minimum");
        assert!(matches!(
            check(&world, &minimum),
            Err(ProbabilityDocumentError::OptimizationMismatch)
        ));
    }

    // --- Under every scheduler (FR-204-AC-30 to AC-34, AC-39) -----------------

    use fsl_analyze::exact_probabilistic::{ProbBuild, ProbProduct, ProductAction};
    use fsl_replay::{InconclusiveCause, ProbabilisticCounterexample};

    const STEPS_AT_MOST_2: &str =
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2]";
    const STEPS_AT_MOST_2_UPPER: &str =
        "probability <= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2]";
    const STEPS_AT_LEAST_2: &str =
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms >= 2]";
    const FRACTION_5: &str =
        "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost)";
    const FRACTION_1: &str =
        "mean of (fraction holds(c.phase = 1) over [0, 1 ms] weighted by cost)";
    const SEND_BY: &str = "time invariant SendBy when { self.phase = 0 } { self.x <= 2 ms }\n";

    fn claim_under(scheduler: &str, claim: &str) -> String {
        format!(
            "probabilistic Probe using ev on M over (c: M::Call) under {scheduler} on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.05\n\
             {{ {claim} }}\n"
        )
    }

    /// AC-29's `Send` (`send` given 2 ms at cost 1) with `reply` taking
    /// `reply` at cost 3, and a second operation from `phase = 1`, `name`,
    /// guarded `pre`, setting `post`, given 0 ms at cost `cost`; the claim is
    /// read under every scheduler.
    fn raced(
        reply: &str,
        (name, modifies): (&str, &[&str]),
        pre: &str,
        post: &str,
        cost: u32,
        claim: &str,
    ) -> crate::timed_world::World {
        let upper = format!("{}{}", name[..1].to_uppercase(), &name[1..]);
        timed_world_with(
            &[
                ("send", &["phase"]),
                ("reply", &["phase"]),
                (name, modifies),
            ],
            &format!(
                "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
                 post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
                 delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
                 pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
                 post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
                 delay M::Call::reply ~ discrete {{ {reply} }};\n\
                 pre {upper} using v on M::Call::{name} {{ {pre} }}\n\
                 post {upper}Done using v on M::Call::{name} {{ {post} }}\n\
                 delay M::Call::{name} ~ discrete {{ 0 ms: 1 }};\n\
                 {COSTS}reward cost on M::Call::{name} = {cost};\n\
                 workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; \
                 weight Call::{name} = 1; }}\n\
                 {}",
                claim_under("every scheduler", claim)
            ),
        )
    }

    /// AC-30's tie of `reply` and `retry` (`phase = 1` to itself) at 2 ms.
    fn tie(retry_cost: u32, claim: &str) -> crate::timed_world::World {
        raced(
            "0 ms: 1",
            ("retry", &["phase"]),
            "self.phase = 1",
            "self.phase = 1",
            retry_cost,
            claim,
        )
    }

    /// AC-31's tie of `reply` and `finish` (`phase >= 1` to 2, setting
    /// `late`, so it fires once).
    fn finishing(claim: &str) -> crate::timed_world::World {
        raced(
            "0 ms: 1",
            ("finish", &["phase", "late"]),
            "self.phase >= 1 and not self.late",
            "self.late and self.phase = 2",
            1,
            claim,
        )
    }

    /// AC-33's `Send` with no `delay` line and no clock guard, with
    /// `invariant`, and a free `retry` (`phase = 1` to itself, cost 0) when
    /// `retry`.
    fn free(invariant: &str, retry: bool, claim: &str) -> crate::timed_world::World {
        let mut operations: Vec<(&str, &[&str])> =
            vec![("send", &["phase"]), ("reply", &["phase"])];
        let mut declarations = String::new();
        let mut weight = "";
        if retry {
            operations.push(("retry", &["phase"]));
            declarations = "pre Retry using v on M::Call::retry { self.phase = 1 }\n\
                            post Retried using v on M::Call::retry { self.phase = 1 }\n\
                            reward cost on M::Call::retry = 0;\n"
                .to_owned();
            weight = "weight Call::retry = 1;";
        }
        timed_world_with(
            &operations,
            &format!(
                "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
                 post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
                 pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
                 post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
                 {COSTS}{declarations}{invariant}\
                 workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; {weight} }}\n\
                 {}",
                claim_under("every scheduler", claim)
            ),
        )
    }

    /// The outcome of a settled item and its value: a proof's certified
    /// value or a refuting subsystem's initial value. A path-set refutation
    /// has neither; [`path_mass`] reads its mass.
    fn every(world: &crate::timed_world::World) -> (String, Option<Rational>) {
        let (word, value) = exact_settled(world);
        let by_paths = word == "refuted" && subsystem_value(&settle(world).0).is_none();
        (word, if by_paths { None } else { value })
    }

    /// The mass of the violating paths of a path-set refutation.
    fn path_mass(world: &crate::timed_world::World) -> Rational {
        let (record, mut _record_output_owner) = settle(world);
        assert!(subsystem_value(&record).is_none(), "{record:#?}");
        record
            .probabilistic_counterexample
            .as_ref()
            .unwrap_or_else(|| panic!("a witness: {record:#?}"))
            .mass()
            .expect("replayed path-set mass")
            .fixture_copy()
    }

    fn refuted_by_paths() -> (String, Option<Rational>) {
        ("refuted".to_owned(), None)
    }

    /// FSpec FR-421-AC-18 and FR-204-AC-39: each race state has one drawn
    /// outcome with one winner, so every scheduler reads the workload's
    /// values; the proofs' documents state `minimum` and the checker accepts
    /// them.
    #[trace("TC-709", "FR-204-AC-39", "FSpec-FR-421-AC-18")]
    #[test]
    fn every_scheduler_reads_a_run_with_no_choice() {
        let send = |claim: &str| send_under(Some("10 ms: 1"), "", "every scheduler", claim);
        assert_eq!(every(&send(W1)), refuted(ratio(3, 4)));
        for claim in [
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]",
            "probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 4]",
        ] {
            let world = send(claim);
            assert_eq!(every(&world), proved(ratio(1, 1)), "{claim}");
            let document = document_of(&settle(&world).0);
            assert_eq!(document["objective"]["optimization"], "minimum", "{claim}");
            assert!(
                matches!(
                    check(&world, &document),
                    Ok(ExactProbabilityCertificateCheck::Accepted(_))
                ),
                "{claim}"
            );
        }
    }

    #[trace("TC-639", "FR-204-AC-30")]
    #[test]
    fn every_scheduler_picks_the_order_of_a_tie() {
        let low = tie(0, STEPS_AT_MOST_2);
        assert_eq!(every(&low), refuted_by_paths());
        assert_eq!(path_mass(&low), ratio(1, 1), "value 0 under `>=`");
        let high = tie(0, STEPS_AT_MOST_2_UPPER);
        assert_eq!(every(&high), refuted_by_paths());
        assert_eq!(path_mass(&high), ratio(1, 1), "value 1 under `<=`");
        let fraction = |bound: &str| tie(1, &format!("{FRACTION_5} {bound}"));
        assert_eq!(every(&fraction("<= 0.78")), refuted(ratio(4, 5)));
        assert_eq!(every(&fraction(">= 0.78")), refuted(ratio(3, 4)));
        assert_eq!(every(&fraction(">= 0.7")), proved(ratio(3, 4)));
    }

    #[trace("TC-639", "FR-204-AC-31")]
    #[test]
    fn every_scheduler_weighs_each_picked_step_by_its_own_reward() {
        let accumulate = finishing(
            "probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 4]",
        );
        assert_eq!(every(&accumulate), proved(ratio(1, 1)));
        assert_eq!(
            every(&finishing(&format!("{FRACTION_5} <= 0.58"))),
            refuted(ratio(3, 5))
        );
    }

    #[trace("TC-639", "FR-204-AC-32")]
    #[test]
    fn every_scheduler_decides_a_leaky_tie() {
        let leaky = |bound: &str| {
            raced(
                "0 ms: 1, 1 ms: 1",
                ("retry", &["phase"]),
                "self.phase = 1",
                "self.phase = 1",
                0,
                &format!(
                    "probability {bound} [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 3]"
                ),
            )
        };
        assert_eq!(every(&leaky(">= 0.5")), proved(ratio(1, 2)));
        assert_eq!(every(&leaky("<= 0.75")), proved(ratio(3, 4)));
        // The product has a zero-delay cycle, so the refutation is the
        // `time-window-measure` document, not a path set.
        assert_eq!(every(&leaky(">= 0.6")), refuted(ratio(1, 2)));
    }

    #[trace("TC-639", "FR-204-AC-33")]
    #[test]
    fn every_scheduler_chooses_free_delays() {
        let low = free("", false, STEPS_AT_MOST_2);
        assert_eq!(every(&low), refuted_by_paths());
        assert_eq!(path_mass(&low), ratio(1, 1), "value 0 under `>=`");
        let high = free("", false, STEPS_AT_MOST_2_UPPER);
        assert_eq!(every(&high), refuted_by_paths());
        assert_eq!(path_mass(&high), ratio(1, 1), "value 1 under `<=`");
        assert_eq!(
            every(&free("", true, STEPS_AT_LEAST_2)),
            proved(ratio(1, 1))
        );
    }

    #[trace("TC-639", "FR-204-AC-34")]
    #[test]
    fn every_scheduler_values_a_zero_delay_self_loop_at_its_best_exit() {
        for retry in [false, true] {
            let fraction = |bound: &str| free(SEND_BY, retry, &format!("{FRACTION_1} {bound}"));
            assert_eq!(
                every(&fraction("<= 0.8")),
                proved(ratio(3, 4)),
                "retry {retry}"
            );
            assert_eq!(
                every(&fraction(">= 0.5")),
                refuted(ratio(0, 1)),
                "retry {retry}"
            );
        }
        // `retry` ties the best exit's value at each member of its loop; the
        // witness takes the exit, so its chain is absorbing and replays.
        let high = free(SEND_BY, true, &format!("{FRACTION_1} <= 0.5"));
        assert_eq!(every(&high), refuted(ratio(3, 4)));
        let product = product_of(&high);
        let members: Vec<Vec<u8>> = retry_loops(&product)
            .into_iter()
            .map(|state| key_bytes(&product, state))
            .collect();
        let (record, mut _record_output_owner) = settle(&high);
        let reached: Vec<_> = record
            .probabilistic_counterexample
            .as_ref()
            .expect("a witness")
            .evidence()
            .scheduler
            .iter()
            .filter(|(key, _)| members.iter().any(|member| member == key.as_bytes()))
            .collect();
        assert!(!reached.is_empty(), "the witness enters the loop");
        let retry = retry_loops(&product)[0];
        let (retry, _) = schedule_at(&high, &product, retry, "retry");
        for (_, choice) in reached {
            assert_ne!(
                *choice,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::Identity(retry.clone())
                )
            );
        }
    }

    fn product_of(world: &crate::timed_world::World) -> ProbProduct {
        let request = request(world);
        let root = TestRoot::new();
        let item = fsl_analyze::exact_probabilistic::ItemExec::new(
            root.exec(),
            request.limits.max_state_edge_visits,
        );
        match fsl_analyze::exact_probabilistic::build_product(
            request,
            &item,
            &Cancel::new(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        ) {
            Ok(ProbBuild::Built(product)) => product,
            other => panic!("a product: {other:?}"),
        }
    }

    /// The operation an edge's choice names, or the choice's own name.
    fn choice_name(choice: &ProductAction) -> String {
        match choice {
            ProductAction::Identity(identity) => identity.operation.clone(),
            other => format!("{other:?}"),
        }
    }

    fn choices_of(product: &ProbProduct, state: usize) -> std::collections::BTreeSet<String> {
        product
            .edges
            .iter()
            .filter(|edge| edge.from.index() == state)
            .map(|edge| choice_name(&edge.choice))
            .collect()
    }

    /// Whether an identity's operation text names `operation`.
    fn is_operation(text: &str, operation: &str) -> bool {
        text.contains(&format!("/{operation}\""))
    }

    fn names(choices: &std::collections::BTreeSet<String>, operation: &str) -> bool {
        choices.iter().any(|choice| is_operation(choice, operation))
    }

    fn key_bytes(product: &ProbProduct, state: usize) -> Vec<u8> {
        product.states[state]
            .certificate_state
            .as_ref()
            .expect("a timed key")
            .as_bytes()
            .to_vec()
    }

    /// The states with a `retry` edge back to themselves.
    fn retry_loops(product: &ProbProduct) -> Vec<usize> {
        product
            .edges
            .iter()
            .filter(|edge| {
                edge.from == edge.to && is_operation(&choice_name(&edge.choice), "retry")
            })
            .map(|edge| edge.from.index())
            .collect()
    }

    /// `document` with the value of the state keyed `key` replaced.
    fn with_value(document: &Json, key: &[u8], numerator: &str) -> Json {
        let mut altered = document.clone();
        let state = URL_SAFE_NO_PAD.encode(key);
        let row = altered["values"]
            .as_array_mut()
            .expect("value rows")
            .iter_mut()
            .find(|row| row["state"] == state.as_str())
            .expect("a row of the state");
        row["value"] = json!({ "numerator": numerator, "denominator": "1" });
        altered
    }

    /// The key an `InequalityFails` rejection names.
    fn fails_at(world: &crate::timed_world::World, document: &Json) -> Vec<u8> {
        match check(world, document) {
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => {
                assert_eq!(
                    rejection.rule,
                    ProbabilityCertificateRule::InequalityFails,
                    "{rejection:?}"
                );
                match rejection.at {
                    fsl_replay::ProbabilityCertificateLocus::ProductState(key) => {
                        key.as_bytes().to_vec()
                    }
                    other => panic!("a state locus: {other:?}"),
                }
            }
            other => panic!("expected a rejection, got {other:?}"),
        }
    }

    #[trace("TC-2490", "FR-921-AC-9")]
    #[test]
    fn a_window_document_stating_the_wrong_extremum_is_refused() {
        let steps = send_under(
            Some("10 ms: 1"),
            "",
            "every scheduler",
            "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]",
        );
        let fraction = tie(1, &format!("{FRACTION_5} >= 0.7"));
        for (world, stated) in [(&steps, "workload"), (&fraction, "maximum")] {
            let mut document = document_of(&settle(world).0);
            assert_eq!(document["objective"]["optimization"], "minimum");
            document["objective"]["optimization"] = json!(stated);
            assert!(
                matches!(
                    check(world, &document),
                    Err(ProbabilityDocumentError::OptimizationMismatch)
                ),
                "{stated}"
            );
        }
    }

    #[trace("TC-2490", "FR-921-AC-10")]
    #[test]
    fn a_loop_member_valued_below_its_best_exit_is_rejected_there() {
        let world = free("", true, STEPS_AT_LEAST_2);
        let document = document_of(&settle(&world).0);
        let product = product_of(&world);
        let members = retry_loops(&product);
        // A member another member leads to is checked after that member,
        // whose value then reads the forged one; these have none.
        let entered: Vec<usize> = members
            .iter()
            .copied()
            .filter(|member| {
                !product.edges.iter().any(|edge| {
                    edge.to.index() == *member
                        && edge.from.index() != *member
                        && members.contains(&edge.from.index())
                })
            })
            .collect();
        assert!(!entered.is_empty(), "the retry self-loop");
        for member in entered {
            let key = key_bytes(&product, member);
            let forged = with_value(&document, &key, "0");
            assert_eq!(fails_at(&world, &forged), key);
        }
    }

    /// FR-204-AC-34: only the state of `phase = 1`, `x = 3` and window clock
    /// 2 has neither a unit delay nor anything but `reply` and
    /// `EnterIdleDelay`.
    #[trace("TC-2490", "FR-921-AC-11", "FR-204-AC-34")]
    #[test]
    fn a_forged_capped_state_is_rejected() {
        let world = free(SEND_BY, false, &format!("{FRACTION_1} <= 0.8"));
        let document = document_of(&settle(&world).0);
        let product = product_of(&world);
        let capped: Vec<usize> = (0..product.states.len())
            .filter(|state| {
                let choices = choices_of(&product, *state);
                choices.len() == 2 && names(&choices, "reply") && choices.contains("EnterIdleDelay")
            })
            .collect();
        let [capped] = capped[..] else {
            panic!("one capped state: {capped:?}");
        };
        let before: Vec<usize> = product
            .edges
            .iter()
            .filter(|edge| {
                edge.to.index() == capped && matches!(edge.choice, ProductAction::UnitDelay)
            })
            .map(|edge| edge.from.index())
            .collect();
        let [before] = before[..] else {
            panic!("one predecessor: {before:?}");
        };
        let forged = with_value(&document, &key_bytes(&product, capped), "1");
        let first = key_bytes(&product, capped).min(key_bytes(&product, before));
        assert_eq!(fails_at(&world, &forged), first);
    }

    fn tampered(
        world: &crate::timed_world::World,
        tamper: impl Fn(&mut ProbabilisticCounterexample),
    ) -> AnalyzeRecord {
        analyze(
            fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
                fsl_foundation::RequestIndex::new(0),
                request(world),
                tamper,
                crate::route::value_limits(),
            ),
        )
        .0
    }

    fn replay_parity(record: &AnalyzeRecord) -> bool {
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Inconclusive(
                InconclusiveCause::ReplayParity(_)
            ))
        )
    }

    /// The canonical schedule of the choice at `state` naming `operation`,
    /// and the state its first edge reaches.
    fn schedule_at(
        world: &crate::timed_world::World,
        product: &ProbProduct,
        state: usize,
        operation: &str,
    ) -> (fsl_replay::Schedule, usize) {
        let (identity, to) = product
            .edges
            .iter()
            .filter(|edge| edge.from.index() == state)
            .find_map(|edge| match &edge.choice {
                ProductAction::Identity(identity)
                    if is_operation(&identity.operation, operation) =>
                {
                    Some((identity.clone(), edge.to.index()))
                }
                _ => None,
            })
            .expect("the state offers the operation");
        let schedule =
            fsl_replay::Schedule::of(&world.system(), &identity).expect("a canonical schedule");
        (schedule, to)
    }

    fn row_of(
        product: &ProbProduct,
        state: usize,
        schedule: &fsl_replay::Schedule,
    ) -> (
        fsl_replay::ProbabilityProductKey,
        fsl_replay::ProbabilisticSchedulerChoice,
    ) {
        (
            product.states[state]
                .certificate_state
                .clone()
                .expect("a timed key"),
            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                fsl_replay::ProductAction::Identity(schedule.clone()),
            ),
        )
    }

    /// Rewrite the witness rows at the states `at` of `world`'s product to the
    /// choice naming `operation` there.
    fn picking(world: &crate::timed_world::World, at: &[usize], operation: &str) -> AnalyzeRecord {
        let product = product_of(world);
        let rows: Vec<(Vec<u8>, fsl_replay::Schedule)> = at
            .iter()
            .map(|state| {
                let (schedule, _) = schedule_at(world, &product, *state, operation);
                (key_bytes(&product, *state), schedule)
            })
            .collect();
        let changed = AtomicUsize::new(0);
        let record = tampered(world, |witness| {
            for (key, choice) in &mut witness.scheduler {
                if let Some((_, schedule)) = rows
                    .iter()
                    .find(|(row, _)| row.as_slice() == key.as_bytes())
                {
                    *choice = fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                        fsl_replay::ProductAction::Identity(schedule.clone()),
                    );
                    changed.fetch_add(1, Ordering::Relaxed);
                }
            }
        });
        assert!(changed.load(Ordering::Relaxed) > 0, "a row was rewritten");
        record
    }

    #[trace("TC-2490", "FR-921-AC-13")]
    #[test]
    fn a_window_refutation_with_a_wrong_witness_or_side_is_refused() {
        // `reply` picked first induces 3/4, which does not exceed 0.78.
        let world = tie(1, &format!("{FRACTION_5} <= 0.78"));
        let product = product_of(&world);
        let ties: Vec<usize> = (0..product.states.len())
            .filter(|state| {
                let choices = choices_of(&product, *state);
                names(&choices, "reply") && names(&choices, "retry")
            })
            .collect();
        let record = picking(&world, &ties, "reply");
        assert!(replay_parity(&record), "{record:#?}");
        // `send` at once, then `retry` at a member of the self-loop, never
        // leaves it.
        let looping = free(SEND_BY, true, &format!("{FRACTION_1} >= 0.5"));
        let product = product_of(&looping);
        let (send, member) = schedule_at(&looping, &product, 0, "send");
        assert!(retry_loops(&product).contains(&member), "a loop member");
        let (retry, _) = schedule_at(&looping, &product, member, "retry");
        let record = tampered(&looping, |witness| {
            let mut rows = vec![row_of(&product, 0, &send), row_of(&product, member, &retry)];
            rows.sort_by(|left, right| left.0.cmp(&right.0));
            witness.scheduler = rows;
        });
        assert!(replay_parity(&record), "{record:#?}");
        // The honest certificate restated as an upper bound is on the wrong
        // side of a `<=` claim.
        let record = tampered(&world, |witness| {
            let subsystem = witness.subsystem.as_ref().expect("a subsystem");
            let mut document: Json =
                serde_json::from_slice(subsystem.as_bytes()).expect("a JSON document");
            document["kind"] = json!("upper");
            let bytes = serde_json::to_vec(&document).expect("serializes");
            *witness.subsystem.as_mut().expect("a subsystem").as_mut() =
                fsl_replay::subsystem_from_bytes(
                    &bytes,
                    crate::long_run_support::limits(),
                    &Cancel::new(),
                )
                .expect("the restated document reads");
        });
        assert!(
            matches!(
                record.terminal().map(|terminal| terminal.value()),
                Some(TerminalValue::Inconclusive(
                    InconclusiveCause::CertificateRejected {
                        rule: fsl_replay::CertificateRule::Malformed,
                        ..
                    }
                ))
            ),
            "{record:#?}"
        );
    }
}

/// A `Node` that may fail: `tick` fails a healthy node with one chance in a
/// thousand, `idle` leaves a node as it is, and `back` has weight `back`.
fn faulty_node(back: u32, claim: &str) -> prob_world::Model {
    let mut model = prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 999",
        false,
        claim,
    );
    for name in ["idle", "back"] {
        model.operations.push(prob_world::Operation {
            name,
            parameters: vec![],
            modifies: vec!["healthy"],
            deletes: false,
        });
    }
    model.body = model.body.replace(
        "workload Steady on M { weight Node::tick = 1; }",
        &format!(
            "pre Ticks using v on M::Node::tick {{ self.healthy }}\n\
             pre Idles using v on M::Node::idle {{ not self.healthy }}\n\
             post Idled using v on M::Node::idle {{ self.healthy = pre(self.healthy) }}\n\
             pre Backs using v on M::Node::back {{ not self.healthy }}\n\
             post Backed using v on M::Node::back {{ self.healthy }}\n\
             workload Steady on M {{ weight Node::tick = 1; weight Node::idle = 1; \
             weight Node::back = {back}; }}"
        ),
    );
    model
}

fn long_run_outcome(model: &prob_world::Model) -> StatisticalOutcome {
    run(
        &World::new(model),
        "Up",
        StatisticalMethod::Regenerative { min_cycles: 100 },
        StatisticalLimits::default(),
        DEFAULT_MAX_WITNESSES,
    )
    .expect("the request is checked")
}

const UP_CLAIM: &str = "probabilistic Up using ev on M over (n: M::Node) under Steady on origin \
     with alpha 0.01, beta 0.01, indifference 0.01 \
     { long_run_fraction holds(n.healthy) >= 0.9 }";

/// A return the workload never takes is no return: the weight-0 step back
/// leaves the start transient, so the claim is not accepted.
#[trace("FR-190-AC-4")]
#[test]
fn a_zero_weight_way_back_does_not_make_the_start_recurrent() {
    let outcome = long_run_outcome(&faulty_node(0, UP_CLAIM));
    assert!(
        matches!(outcome, StatisticalOutcome::Stopped { .. }),
        "{outcome:?}"
    );
}

/// A way out the workload never takes does not make the start transient.
#[trace("FR-190-AC-4")]
#[test]
fn a_zero_weight_way_out_leaves_the_start_recurrent() {
    let mut model = faulty_node(1, UP_CLAIM);
    // `tick` never fails, and `idle` is the one way out of the healthy node,
    // with weight 0 and no way back.
    for (from, to) in [
        ("true: 1, false: 999", "false: 1"),
        (
            "weight Node::tick = 1; weight Node::idle = 1",
            "weight Node::tick = 1; weight Node::idle = 0",
        ),
        (
            "pre Idles using v on M::Node::idle { not self.healthy }",
            "pre Idles using v on M::Node::idle { self.healthy }",
        ),
        (
            "post Idled using v on M::Node::idle { self.healthy = pre(self.healthy) }",
            "post Idled using v on M::Node::idle { not self.healthy }",
        ),
        (
            "pre Backs using v on M::Node::back { not self.healthy }",
            "pre Backs using v on M::Node::back { false }",
        ),
    ] {
        assert!(model.body.contains(from), "{from}");
        model.body = model.body.replace(from, to);
    }
    let outcome = long_run_outcome(&model);
    assert!(
        matches!(outcome, StatisticalOutcome::Completed(_)),
        "{outcome:?}"
    );
}

fn timed_long_run(declarations: &str, operations: &[(&str, &[&str])]) -> StatisticalOutcome {
    let world = timed_world_with(operations, declarations);
    run_timed_method(
        &world,
        "Up",
        StatisticalMethod::Regenerative { min_cycles: 100 },
        7,
        fsl_replay::statistical::TimedSampling::default(),
        1,
    )
    .expect("the run ends with an outcome")
}

/// A timeout that always loses its race to the heartbeat is never taken, so
/// the absorbing state behind it does not make the start transient.
#[trace("FR-190-AC-5")]
#[test]
fn a_timed_step_that_never_wins_its_race_is_not_taken() {
    let outcome = timed_long_run(
        &format!(
            "pre Beat using v on M::Call::beat {{ self.phase = 0 }}\n\
             post Beaten using v on M::Call::beat {{ self.phase = 0 and self.x = 0 ms }}\n\
             delay M::Call::beat ~ discrete {{ 1 ms: 1 }};\n\
             pre Out using v on M::Call::expire {{ self.phase = 0 }}\n\
             post Outed using v on M::Call::expire {{ self.phase = 1 }}\n\
             delay M::Call::expire ~ discrete {{ 5 ms: 1 }};\n\
             workload Even on M {{ weight Call::beat = 1; weight Call::expire = 1; }}\n\
             probabilistic Up using ev on M over (c: M::Call) under Even on origin \
             {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 0) >= rational(1, 2) }}\n"
        ),
        &[("beat", &["phase", "x"]), ("expire", &["phase"])],
    );
    assert!(
        matches!(&outcome, StatisticalOutcome::Completed(verdict) if verdict.decision == Decision::Accepted),
        "{outcome:?}"
    );
}

/// A dead state whose `idle` always beats `revive` never returns, so a claim
/// over the chain that enters it is not accepted.
#[trace("FR-190-AC-5")]
#[test]
fn a_timed_way_back_that_never_wins_its_race_does_not_return() {
    let outcome = timed_long_run(
        &format!(
            "pre Ok using v on M::Call::tick {{ self.phase = 0 }}\n\
             post Okd using v on M::Call::tick {{ self.phase = 0 and self.x = 0 ms }}\n\
             delay M::Call::tick ~ discrete {{ 2 ms: 1 }};\n\
             pre Fail using v on M::Call::fail {{ self.phase = 0 }}\n\
             post Failed using v on M::Call::fail {{ self.phase = 1 and self.x = 0 ms }}\n\
             delay M::Call::fail ~ discrete {{ 1 ms: 1, 3 ms: 999 }};\n\
             pre Idle using v on M::Call::idle {{ self.phase = 1 }}\n\
             post Idled using v on M::Call::idle {{ self.phase = 1 and self.x = 0 ms }}\n\
             delay M::Call::idle ~ discrete {{ 1 ms: 1 }};\n\
             pre Revive using v on M::Call::revive {{ self.phase = 1 }}\n\
             post Revived using v on M::Call::revive {{ self.phase = 0 and self.x = 0 ms }}\n\
             delay M::Call::revive ~ discrete {{ 5 ms: 1 }};\n\
             workload Even on M {{ weight Call::tick = 1; weight Call::fail = 1; \
             weight Call::idle = 1; weight Call::revive = 1; }}\n\
             probabilistic Up using ev on M over (c: M::Call) under Even on origin \
             {UP_DOWN_CONFIDENCE} {{ long_run_fraction holds(c.phase = 0) >= rational(1, 2) }}\n"
        ),
        &[
            ("tick", &["phase", "x"]),
            ("fail", &["phase", "x"]),
            ("idle", &["phase", "x"]),
            ("revive", &["phase", "x"]),
        ],
    );
    assert!(
        matches!(outcome, StatisticalOutcome::Stopped { .. }),
        "{outcome:?}"
    );
}
