// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native FR-752 controls and paired CPU timings for the opt-in proposer.

use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use filament_exact::{Bounds, Cancel, CancelCause, NodeKey};
use fsl_eval::simulation::model::{
    run_model_based_test, run_model_based_test_with_cpu_proposals,
    run_model_based_test_with_observed_proposals, ModelBasedTestInput, ModelBasedTestResult,
    ModelCheckInput, ModelPartitionStatus, SeededProposalLimits, SeededProposalStats,
};

use super::*;

pub(super) struct Fixture {
    world: World,
    initial: DocumentRef,
    clause: NodeKey,
    max_steps: u64,
    max_candidates: u64,
}

impl Fixture {
    pub(super) fn cut(max_steps: u64) -> Self {
        Self::new("eventually[0,5] holds(c.value >= 4)", max_steps)
    }

    fn refuted() -> Self {
        Self::new("eventually[0,5] holds(c.value >= 6)", 8)
    }

    fn new(formula: &str, max_steps: u64) -> Self {
        let world = counter_temporal_world(formula);
        let clause = world.package.checked().temporal_clauses()[0]
            .identity()
            .clone();
        Self::with_clause(world, clause, max_steps)
    }

    fn with_clause(mut world: World, clause: NodeKey, max_steps: u64) -> Self {
        let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
        Self {
            world,
            initial,
            clause,
            max_steps,
            max_candidates: 1_000_000,
        }
    }

    pub(super) fn run(
        &self,
        max_cases: u64,
        proposals: Option<SeededProposalLimits>,
        bounds: &Bounds,
    ) -> Result<(ModelBasedTestResult, SeededProposalStats), ModelBasedTestError> {
        self.run_observed(max_cases, proposals, bounds, None)
    }

    fn run_observed(
        &self,
        max_cases: u64,
        proposals: Option<SeededProposalLimits>,
        bounds: &Bounds,
        observer: Option<Arc<dyn Fn(u64) + Send + Sync>>,
    ) -> Result<(ModelBasedTestResult, SeededProposalStats), ModelBasedTestError> {
        let world = &self.world;
        let request = ModelBasedTestRequest {
            clause: Some(self.clause.clone()),
            profile: sampler(),
            seed: 7,
            max_cases,
            max_trace_length: Some(8),
            max_steps: self.max_steps,
            max_value_bits: None,
            subject: Some(ModelBasedTestSubject {
                packages: &world.packages,
                snapshots: &world.snapshots,
                initial: vec![self.initial.clone()],
                universes: universe(&["c1"]),
            }),
            expansion: ExpansionLimits {
                max_candidates: self.max_candidates,
            },
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            emit: fsl_package::EmitLimits::fixture(),
            exploration: ExplorationLimits::default()
                .with_max_states(100)
                .with_max_transitions(1_000),
            position_limit: 10_000,
        };
        let input = ModelBasedTestInput::Source(Box::new(ModelCheckInput::source(&world.package)));
        let ctx = &mut route::root(bounds);
        match (proposals, observer) {
            (Some(limits), Some(observer)) => run_model_based_test_with_observed_proposals(
                input,
                &request,
                &NativeAdmission,
                limits,
                observer,
                ctx,
            ),
            (Some(limits), None) => run_model_based_test_with_cpu_proposals(
                input,
                &request,
                &NativeAdmission,
                limits,
                ctx,
            ),
            (None, _) => run_model_based_test(input, &request, &NativeAdmission, ctx)
                .map(|record| (record, SeededProposalStats::default())),
        }
    }
}

const WIDTHS: [usize; 3] = [1, 2, 4];
const WINDOW: u64 = 4;

fn proposal_limits(workers: usize) -> SeededProposalLimits {
    SeededProposalLimits {
        workers: NonZeroUsize::new(workers).unwrap(),
        window_cases: NonZeroUsize::new(WINDOW as usize).unwrap(),
        scratch_bytes: 256 * 1024 * 1024,
        return_bytes: 1024 * 1024,
        candidate_visits: 40_000_000,
    }
}

fn assert_same_record(actual: &ModelBasedTestResult, expected: &ModelBasedTestResult) {
    // The typed owner record has no Eq or standalone wire serializer here.
    // Compare its complete diagnostic representation, including retained
    // evidence and native replay effects, with timing outside this check.
    assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
}

#[trace("FR-1074-AC-3")]
#[test]
fn native_cut_record_survives_complete_and_discarded_windows_at_each_width() {
    let fixture = Fixture::cut(2);
    let cases = 2 * WINDOW;
    let (native, _) = fixture.run(cases, None, &route::bounds()).unwrap();
    assert_eq!(native.counts.generated, cases);
    assert_eq!(native.evidence, ModelBasedTestEvidence::Incomplete);
    assert_eq!(
        native.cause,
        Some(ModelBasedTestCause::TraceStepLimit { value: 2 })
    );
    assert!(native.counterexample.is_none());

    for width in WIDTHS {
        let limits = proposal_limits(width);
        let (sampled, stats) = fixture.run(cases, Some(limits), &route::bounds()).unwrap();
        assert_same_record(&sampled, &native);
        assert_eq!(stats.matching_cases, cases);
        assert_eq!(stats.validated_windows, 2);
        assert_eq!(stats.discarded_windows, 0);
        assert_eq!(stats.mismatched_cases, 0);

        let too_small = SeededProposalLimits {
            return_bytes: WINDOW as usize,
            ..limits
        };
        let (fallback, stats) = fixture
            .run(cases, Some(too_small), &route::bounds())
            .unwrap();
        assert_same_record(&fallback, &native);
        assert_eq!(stats.matching_cases, 0);
        assert_eq!(stats.validated_windows, 0);
        assert_eq!(stats.discarded_windows, 2);
        assert_eq!(stats.mismatched_cases, 0);
    }
}

#[trace("FR-1074-AC-3", "FR-752-AC-18")]
#[test]
fn native_expansion_stop_keeps_its_typed_cutoff_and_has_no_witness() {
    for formula in [
        "always[0,5] holds(c.value <= 5)",
        "eventually[0,5] holds(c.value >= 4)",
    ] {
        let fixture = Fixture {
            max_candidates: 1,
            ..Fixture::new(formula, 8)
        };
        let (native, _) = fixture.run(WINDOW, None, &route::bounds()).unwrap();
        assert_eq!(native.evidence, ModelBasedTestEvidence::Incomplete);
        assert_eq!(
            native.cause,
            Some(ModelBasedTestCause::LimitReached {
                limit: fsl_eval::simulation::ExpansionLimit::MaxCandidates,
                value: 1,
                setting: "expansion.max_candidates".to_owned(),
            })
        );
        assert!(native.counterexample.is_none());
        assert_eq!(native.counts.generated, 0);
        for width in WIDTHS {
            let (sampled, stats) = fixture
                .run(WINDOW, Some(proposal_limits(width)), &route::bounds())
                .unwrap();
            assert_same_record(&sampled, &native);
            assert_eq!(stats.validated_windows, 1);
            assert_eq!(stats.matching_cases, WINDOW);
            assert_eq!(stats.mismatched_cases, 0);
        }
    }
}

#[trace("FR-1074-AC-3")]
#[test]
fn native_refutation_leaves_later_speculative_cases_unpublished_at_each_width() {
    let fixture = Fixture::refuted();
    let cases = 2 * WINDOW;
    let (native, _) = fixture.run(cases, None, &route::bounds()).unwrap();
    assert_eq!(native.evidence, ModelBasedTestEvidence::Refuted);
    assert_eq!(native.counts.generated, 1);
    assert!(matches!(
        native.counterexample.as_ref(),
        Some(ModelBasedCounterexample::Trace(_))
    ));

    for width in WIDTHS {
        let (sampled, stats) = fixture
            .run(cases, Some(proposal_limits(width)), &route::bounds())
            .unwrap();
        assert_same_record(&sampled, &native);
        // A validated window holds all four rows. Only its first row is
        // consumed, then the native oracle settles and shrinks the failure.
        assert_eq!(stats.validated_windows, 1);
        assert_eq!(stats.matching_cases, 1);
        assert_eq!(stats.mismatched_cases, 0);
    }
}

#[trace("FR-1074-AC-1")]
#[test]
fn reversed_worker_completion_keeps_boundary_prefix_and_first_shrunk_failure() {
    let document = counters_document(
        vec![
            operation("inc", &[], None, frame(&["value"], false, false)),
            operation("probe", &[], None, frame(&[], false, false)),
        ],
        false,
    );
    // The boundary search reaches 2 via inc. Only a sampled execution of
    // probe at the interior state can exercise its undefined postcondition.
    let world = build_world_document_checked(
        document,
        &format!(
            "{QUOTIENT}\n\
            pre CanInc using v on M::Counter::inc {{ self.value < 2 }}\n\
            post Inc using v on M::Counter::inc {{ self.value = pre(self.value) + 1 }}\n\
            pre CanProbe using v on M::Counter::probe {{ self.value = 1 }}\n\
            post Probe using v on M::Counter::probe {{ quotient(1 - self.value) >= 0 }}"
        ),
        "profile d = \"filament.value.integer-division.truncating/v1\";\n",
        false,
        false,
        CheckMode::Kernel,
    )
    .expect("the native Kernel checks the known partial quotient");
    let clause = world
        .package
        .checked()
        .state_clause("Probe")
        .unwrap()
        .identity()
        .clone();
    let fixture = Fixture::with_clause(world, clause, 8);
    let cases = 4 * WINDOW;
    let (native, _) = fixture.run(cases, None, &route::bounds()).unwrap();
    assert_eq!(native.evidence, ModelBasedTestEvidence::Refuted);
    let first_sampled = native
        .provenance
        .cases
        .iter()
        .position(|case| case.sample.is_some())
        .unwrap();
    assert!(first_sampled > 0);
    assert!(native
        .partitions
        .iter()
        .any(|partition| matches!(partition.status, Some(ModelPartitionStatus::Refused { .. }))));
    let evidence = native
        .trace_evidence
        .as_ref()
        .unwrap()
        .contract
        .as_ref()
        .unwrap();
    assert_eq!(evidence.operation.1, "probe");
    let Some(ModelBasedCounterexample::Trace(trace)) = &native.counterexample else {
        panic!("the native replay retains the shrunk contract trace");
    };
    assert_eq!(trace.trace.steps.len(), 2);
    assert!(native.retained.is_some());

    if !std::thread::available_parallelism().is_ok_and(|width| width.get() >= 2) {
        let (sampled, stats) = fixture
            .run(cases, Some(proposal_limits(1)), &route::bounds())
            .unwrap();
        assert!(stats.matching_cases > 0);
        assert_eq!(stats.mismatched_cases, 0);
        assert_same_record(&sampled, &native);
        eprintln!("One available CPU: native and single-worker records match; forced reversal requires two workers");
        return;
    }

    let first = first_sampled as u64;
    let completed = Arc::new((Mutex::new(Vec::new()), Condvar::new()));
    let observe = Arc::clone(&completed);
    let observer = Arc::new(move |ordinal| {
        let (sequence, changed) = &*observe;
        let mut sequence = sequence.lock().unwrap();
        if ordinal == first {
            let (ready, timeout) = changed
                .wait_timeout_while(sequence, Duration::from_secs(10), |sequence| {
                    !sequence.contains(&(first + 1))
                })
                .unwrap();
            assert!(
                !timeout.timed_out(),
                "the later scratch case must finish first"
            );
            sequence = ready;
        }
        sequence.push(ordinal);
        changed.notify_all();
    });
    let (sampled, stats) = fixture
        .run_observed(
            cases,
            Some(proposal_limits(2)),
            &route::bounds(),
            Some(observer),
        )
        .unwrap();
    let sequence = completed.0.lock().unwrap();
    assert_eq!(&sequence[..2], &[first + 1, first]);
    assert!(stats.matching_cases > 0);
    assert_eq!(stats.mismatched_cases, 0);
    assert_same_record(&sampled, &native);
}

fn observed_run(
    fixture: &Fixture,
    cases: u64,
    proposals: Option<SeededProposalLimits>,
    interruption: Option<(usize, CancelCause)>,
) -> (
    Result<(ModelBasedTestResult, SeededProposalStats), ModelBasedTestError>,
    usize,
    Option<CancelCause>,
) {
    let polls = Arc::new(AtomicUsize::new(0));
    let owner = Arc::new(Mutex::new(None::<Cancel>));
    let cancel = Cancel::observing({
        let polls = Arc::clone(&polls);
        let owner = Arc::clone(&owner);
        move || {
            let ordinal = polls.fetch_add(1, Ordering::Relaxed) + 1;
            if let Some((at, cause)) = interruption {
                if ordinal == at {
                    owner.lock().unwrap().take().unwrap().cancel(cause);
                }
            }
        }
    });
    *owner.lock().unwrap() = Some(cancel.clone());
    let bounds = Bounds::new(route::LIMITS, cancel.clone());
    let outcome = fixture.run(cases, proposals, &bounds);
    // Also release the captured handle if no cancellation was scheduled.
    owner.lock().unwrap().take();
    (outcome, polls.load(Ordering::Relaxed), cancel.tripped())
}

#[trace("FR-1074-AC-3")]
#[test]
fn scratch_workers_preserve_native_cancellation_poll_order_and_cause() {
    let fixture = Fixture::cut(2);
    let cases = 3 * WINDOW;
    let (prefix, prefix_polls, _) = observed_run(&fixture, 1, None, None);
    assert_eq!(prefix.unwrap().0.counts.generated, 1);
    let (native, native_polls, _) = observed_run(&fixture, cases, None, None);
    let native = native.unwrap().0;
    let interrupt_at = prefix_polls + 1;
    assert!(native_polls >= interrupt_at);
    for width in WIDTHS {
        let limits = Some(proposal_limits(width));
        let (proposal, polls, _) = observed_run(&fixture, cases, limits, None);
        let (proposal, stats) = proposal.unwrap();
        assert_same_record(&proposal, &native);
        assert_eq!(stats.matching_cases, cases);
        assert_eq!(
            polls, native_polls,
            "scratch work used the native poll path"
        );
    }
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let interruption = Some((interrupt_at, cause));
        let (stopped, stopped_polls, tripped) = observed_run(&fixture, cases, None, interruption);
        let refusal = stopped.expect_err("interrupted native execution published a record");
        assert_eq!(tripped, Some(cause));
        for width in WIDTHS {
            let (stopped, polls, tripped) =
                observed_run(&fixture, cases, Some(proposal_limits(width)), interruption);
            let actual = stopped.expect_err("interrupted proposal execution published a record");
            assert_eq!(format!("{actual:?}"), format!("{refusal:?}"));
            assert_eq!(tripped, Some(cause));
            assert_eq!(polls, stopped_polls, "interrupt shifted at width {width}");
        }
    }
}

#[trace("FR-1074-AC-3")]
#[test]
fn cancellation_during_scratch_completion_settles_at_the_first_native_poll() {
    let fixture = Fixture::cut(2);
    let cases = 2 * WINDOW;
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let polls = Arc::new(AtomicUsize::new(0));
        let at = Arc::new(AtomicUsize::new(0));
        let denied = Arc::new(AtomicUsize::new(0));
        let cancel = Cancel::observing({
            let polls = Arc::clone(&polls);
            let at = Arc::clone(&at);
            let denied = Arc::clone(&denied);
            move || {
                let ordinal = polls.fetch_add(1, Ordering::Relaxed) + 1;
                if at.load(Ordering::Relaxed) != 0 {
                    let _ =
                        denied.compare_exchange(0, ordinal, Ordering::Relaxed, Ordering::Relaxed);
                }
            }
        });
        let observer = Arc::new({
            let polls = Arc::clone(&polls);
            let at = Arc::clone(&at);
            let cancel = cancel.clone();
            move |ordinal| {
                if ordinal == 0 {
                    assert_eq!(cancel.tripped(), None);
                    at.store(polls.load(Ordering::Relaxed) + 1, Ordering::Relaxed);
                    cancel.cancel(cause);
                }
            }
        });
        let stopped = fixture
            .run_observed(
                cases,
                Some(proposal_limits(2)),
                &Bounds::new(route::LIMITS, cancel.clone()),
                Some(observer),
            )
            .unwrap_err();
        let first_denial = at.load(Ordering::Relaxed);
        assert!(first_denial > 0);
        assert_eq!(denied.load(Ordering::Relaxed), first_denial);
        let (native, native_polls, tripped) =
            observed_run(&fixture, cases, None, Some((first_denial, cause)));
        assert_eq!(format!("{stopped:?}"), format!("{:?}", native.unwrap_err()));
        assert_eq!(polls.load(Ordering::Relaxed), native_polls);
        assert_eq!(tripped, Some(cause));
        assert_eq!(cancel.tripped(), Some(cause));
    }
}

#[test]
#[ignore = "paired native CPU measurement"]
fn paired_native_cpu_proposals() {
    const PAIRS: usize = 11;
    const CASES: u64 = 16;
    eprintln!("pairs={PAIRS} case_limit={CASES} window={WINDOW} available_workers={:?} debug_assertions={}", std::thread::available_parallelism(), cfg!(debug_assertions));
    eprintln!("elapsed includes fresh request/context, native admission/model setup, worker setup and buffering, sampling, replay, oracle, coverage and any shrink; excludes fixture source checking and result comparison");
    for (label, fixture, evidence) in [
        (
            "step-cut",
            Fixture::cut(2),
            ModelBasedTestEvidence::Incomplete,
        ),
        (
            "refutation",
            Fixture::refuted(),
            ModelBasedTestEvidence::Refuted,
        ),
    ] {
        let timed = |proposals| {
            let start = Instant::now();
            let (record, stats) = fixture.run(CASES, proposals, &route::bounds()).unwrap();
            (record, stats, start.elapsed())
        };
        let (warm, _, _) = timed(None);
        assert_eq!(warm.evidence, evidence);
        for width in WIDTHS {
            let limits = Some(proposal_limits(width));
            let (other, _, _) = timed(limits);
            assert_same_record(&other, &warm);
            let mut pairs = Vec::with_capacity(PAIRS);
            for pair in 0..PAIRS {
                let ((native, _, serial), (sampled, stats, proposal)) = if pair % 2 == 0 {
                    (timed(None), timed(limits))
                } else {
                    let optimized = timed(limits);
                    (timed(None), optimized)
                };
                assert_same_record(&sampled, &native);
                assert_eq!(stats.matching_cases, native.counts.generated);
                assert_eq!(stats.discarded_windows, 0);
                assert_eq!(stats.mismatched_cases, 0);
                pairs.push((serial.as_micros(), proposal.as_micros()));
            }
            let mut serial: Vec<_> = pairs.iter().map(|pair| pair.0).collect();
            let mut proposal: Vec<_> = pairs.iter().map(|pair| pair.1).collect();
            serial.sort_unstable();
            proposal.sort_unstable();
            eprintln!("{label} width={width} generated={} serial_median_us={} opt_in_median_us={} (serial_us, opt_in_us)={pairs:?}", warm.counts.generated, serial[PAIRS / 2], proposal[PAIRS / 2]);
        }
    }
}
