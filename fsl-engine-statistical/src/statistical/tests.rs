// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-4 over behaviour samplers that draw ADR-024 §7's distributions with
//! FR-188's weighted choice: `Service`'s latency (§7.2), `Avail`'s up and
//! down chain (§7.3), and the `Coin` and `Wide` draws of FR-189-AC-6 and
//! AC-7. Each sampler draws exactly the values its model's sampler draws
//! at each (seed, trace, step, choice), so these tests exercise the
//! engine's statistics, budgets, trace indices and provenance on the
//! spec's own distributions.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use filament_exact::{Cancel, CancelCause, Integer, Rational};
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::simulation::{weighted_choice, ChoicePoint, TotalAboveDrawRange, WeightsRefusal};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::statistical::{
    BoundComparison, ClaimForm, Coverage, Decision, MeasureValue, StatisticalConfidence,
    StatisticalLimit, StatisticalLimits, StatisticalMethod, StatisticalOutcome, StatisticalRefusal,
    StatisticalStop, StatisticalUnsupported, StatisticalVerdict, TestResult, UndecidedCause,
    VerdictBound, WitnessValue,
};
use fsl_replay::{UndefinedEvaluation, UndefinedLocus, UndefinedSite};
use ix_trace_rs::trace;

use super::bounds::{int, normal_quantile_upper, quotient, sqrt};
use super::*;

/// The one-sample batch of a sampler that draws serially.
fn serial_sample_batch<S: BehaviourSampler>(
    sampler: &mut S,
    test: &TestSubject,
    seed: u64,
    traces: &[u64],
) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
    traces
        .first()
        .copied()
        .map(|trace| (trace, sampler.sample(test, seed, trace)))
        .into_iter()
        .collect()
}

/// A `tick` with no argument and no post-state.
fn not_markov() -> NotMarkov {
    let transition = fsl_eval::simulation::model::ScheduledIdentity {
        operation: r#""tick""#.to_owned(),
        receiver: filament_exact::ObjectReference::new(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            filament_exact::ObjectId::new("n").expect("a key"),
        ),
        arguments: Vec::new(),
    };
    let drawn_transition = filament_semantic_value::model_transition::ModelTransition::new(
        transition.operation.clone(),
        Some(
            fsl_eval::simulation::model::reference_canonical_text(&transition.receiver)
                .expect("a receiver"),
        ),
        Vec::new(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a transition");
    NotMarkov {
        state: fsl_eval::simulation::StateKey::from_canonical_bytes(b"\"healthy\"".to_vec()),
        transition,
        drawn_transition,
        random: Vec::new(),
        post_states: 0,
        post_state_examples: Vec::new(),
    }
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    quotient(&int(numerator), &int(denominator)).expect("nonzero denominator")
}

fn weights(values: &[i64]) -> Vec<Rational> {
    values.iter().map(|value| int(*value)).collect()
}

fn draw(seed: u64, trace: u64, step: u64, choice: u32, weights: &[Rational]) -> usize {
    weighted_choice(
        ChoicePoint {
            seed,
            trace,
            step,
            choice,
        },
        weights,
    )
    .expect("positive weights within the draw range")
}

fn sampler_ref() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("sampler reference")
}

fn confidence(iota: Rational) -> StatisticalConfidence {
    StatisticalConfidence::new(ratio(1, 100), ratio(1, 100), iota).expect("confidence")
}

fn claim(
    form: ClaimForm,
    comparison: Comparison,
    threshold: Rational,
    iota: Rational,
) -> StatisticalClaim {
    StatisticalClaim::new(
        form,
        ClaimBound {
            comparison,
            threshold,
        },
        confidence(iota),
    )
    .expect("claim")
}

/// ADR-024 §7.2's `P95` at `c` milliseconds: `quantile 0.95 of M <= c`,
/// reduced to `Pr(M <= c) >= 0.95` at `ι = 1/100`.
fn p95() -> StatisticalClaim {
    StatisticalClaim::quantile(
        ratio(95, 100),
        QuantileComparison::AtMost,
        int(5),
        confidence(ratio(1, 100)),
    )
    .expect("P95")
}

fn one_test() -> Vec<TestSubject> {
    vec![TestSubject {
        initial: 0,
        binding: None,
        reference: None,
    }]
}

fn request<'a>(
    claim: &'a StatisticalClaim,
    tests: &'a [TestSubject],
    method: StatisticalMethod,
    sampler: &'a DefinitionRef,
) -> SampledRequest<'a> {
    SampledRequest {
        workers: 1,
        claim,
        tests,
        method,
        seed: 7,
        sampler,
        limits: StatisticalLimits::default(),
        max_witnesses: DEFAULT_MAX_WITNESSES,
        timed_sampling: fsl_replay::statistical::TimedSampling::default(),
    }
}

fn run<S: BehaviourSampler>(request: SampledRequest<'_>, sampler: &mut S) -> StatisticalOutcome {
    check_sampled(request, sampler, &Cancel::new()).expect("a statistical outcome")
}

fn completed(outcome: StatisticalOutcome) -> StatisticalVerdict {
    match outcome {
        StatisticalOutcome::Completed(verdict) => *verdict,
        other => panic!("expected a completed run, got {other:?}"),
    }
}

fn assert_fixed_stop(actual: StatisticalStop, expected: StatisticalStop) {
    match (actual, expected) {
        (
            StatisticalStop::AutomatonStates { value },
            StatisticalStop::AutomatonStates { value: expected },
        ) => assert_eq!(value, expected),
        (
            StatisticalStop::Limit { limit, value },
            StatisticalStop::Limit {
                limit: expected_limit,
                value: expected_value,
            },
        ) => {
            assert_eq!(limit, expected_limit);
            assert_eq!(value, expected_value);
        }
        (
            StatisticalStop::PreflightLimit {
                limit,
                value,
                required,
            },
            StatisticalStop::PreflightLimit {
                limit: expected_limit,
                value: expected_value,
                required: expected_required,
            },
        ) => {
            assert_eq!(limit, expected_limit);
            assert_eq!(value, expected_value);
            assert_eq!(required, expected_required);
        }
        (StatisticalStop::Cancelled(source), StatisticalStop::Cancelled(expected)) => {
            assert_eq!(source, expected)
        }
        _ => panic!("the fixture requires its exact fixed native stop variant and fields"),
    }
}

fn assert_refused(
    actual: Result<StatisticalOutcome, StatisticalRefusal>,
    expected: StatisticalRefusal,
) {
    let actual = actual.expect_err("the sampled request must retain its native refusal");
    match (actual, expected) {
        (StatisticalRefusal::NoTest, StatisticalRefusal::NoTest)
        | (StatisticalRefusal::FractionForEvent, StatisticalRefusal::FractionForEvent) => {}
        (
            StatisticalRefusal::NotStatistical { method, form },
            StatisticalRefusal::NotStatistical {
                method: expected_method,
                form: expected_form,
            },
        ) => {
            assert_eq!(method, expected_method);
            assert_eq!(form, expected_form);
        }
        (
            StatisticalRefusal::TraceIndexRange { max_draws, tests },
            StatisticalRefusal::TraceIndexRange {
                max_draws: expected_draws,
                tests: expected_tests,
            },
        ) => {
            assert_eq!(max_draws, expected_draws);
            assert_eq!(tests, expected_tests);
        }
        (
            StatisticalRefusal::GeneratorMismatch { supplied },
            StatisticalRefusal::GeneratorMismatch { supplied: expected },
        ) => assert_eq!(supplied, expected),
        (
            StatisticalRefusal::PredicateRefused(ClauseOutcome::NotBoolean),
            StatisticalRefusal::PredicateRefused(ClauseOutcome::NotBoolean),
        ) => {}
        _ => panic!("the fixture requires its exact native refusal variant and fields"),
    }
}

/// A stub sampler that reads the claim's sample with no steps: the
/// samplers of the engine's statistics, which keep witnesses with empty
/// paths.
pub trait ClaimSampler {
    /// A regeneration walk.
    type Walk: RegenerationWalk;

    /// The sample at `trace`, as the claim reads it.
    fn read(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Sample, SampleHalt>;

    /// A regeneration walk.
    fn walk(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Self::Walk;
}

impl<T: ClaimSampler> BehaviourSampler for T {
    type Walk = T::Walk;

    fn sample_batch_width(&self) -> usize {
        1
    }

    fn sample(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Drawn, SampleHalt> {
        self.read(test, seed, trace).map(|sample| Drawn {
            sample,
            steps: Vec::new(),
            end: None,
        })
    }

    fn sample_batch(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
    ) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
        serial_sample_batch(self, test, seed, traces)
    }

    fn walk(&mut self, test: &TestSubject, seed: u64, trace: u64) -> T::Walk {
        ClaimSampler::walk(self, test, seed, trace)
    }
}

/// No walk: the Bernoulli samplers never run the regenerative method.
struct NoWalk;

impl RegenerationWalk for NoWalk {
    fn step(&mut self) -> Result<WalkStep, SampleHalt> {
        Err(SampleHalt::NotMarkov(Box::new(not_markov())))
    }
}

/// ADR-024 §7.2's `Service` latency: per attempt `d ~ {1: 90, 3: 7, 12: 3}`
/// ms at choice 0 and `outcome ~ {Ok: 98, Fail: 2}` at choice 1; a failed
/// first attempt is followed by a second, and `M` is the summed `d`. With
/// `activation`, `request` first sets `phase = Busy` with probability 1/2
/// (FR-189-AC-4's variant), otherwise the sample is not activated.
struct Service {
    threshold: i64,
    activation: bool,
    durations: Vec<Rational>,
    outcomes: Vec<Rational>,
    coin: Vec<Rational>,
    /// Each drawn sample's (initial state, trace index) in draw order.
    drawn: Vec<(u32, u64)>,
    /// Each activated sample's `M`, by trace index.
    latencies: BTreeMap<u64, i64>,
    /// Each activated sample's attempts, by trace index: the index of `d`
    /// drawn and whether the attempt failed.
    attempts: BTreeMap<u64, Vec<(usize, bool)>>,
}

impl Service {
    fn new(threshold: i64) -> Self {
        Self {
            threshold,
            activation: false,
            durations: weights(&[90, 7, 3]),
            outcomes: weights(&[98, 2]),
            coin: weights(&[1, 1]),
            drawn: Vec::new(),
            latencies: BTreeMap::new(),
            attempts: BTreeMap::new(),
        }
    }

    fn activated(threshold: i64) -> Self {
        Self {
            activation: true,
            ..Self::new(threshold)
        }
    }
}

const MILLISECONDS: [i64; 3] = [1, 3, 12];

impl ClaimSampler for Service {
    type Walk = NoWalk;

    fn read(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Sample, SampleHalt> {
        self.drawn.push((test.initial, trace));
        let mut step = 0;
        if self.activation {
            if draw(seed, trace, step, 0, &self.coin) == 1 {
                return Ok(Sample::NotActivated);
            }
            step += 1;
        }
        let mut latency = 0;
        let mut attempts = Vec::new();
        for _attempt in 0..2 {
            let duration = draw(seed, trace, step, 0, &self.durations);
            latency += MILLISECONDS[duration];
            let failed = draw(seed, trace, step, 1, &self.outcomes) == 1;
            attempts.push((duration, failed));
            step += 1;
            if !failed {
                break;
            }
        }
        self.latencies.insert(trace, latency);
        self.attempts.insert(trace, attempts);
        let (event, _) = reduce_quantile(
            ratio(95, 100),
            QuantileComparison::AtMost,
            int(self.threshold),
        );
        let value = MeasureValue::Value(int(latency));
        Ok(Sample::Measured {
            holds: event.holds(&value),
            value,
        })
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

/// A bounded batch seam that returns the highest trace index first. The
/// completion order is intentionally different from the logical merge order.
struct WorkerSampler {
    service: Service,
    workers: usize,
    balanced_p95: bool,
    completion_batches: Vec<Vec<u64>>,
}

impl WorkerSampler {
    fn service(workers: usize, threshold: i64) -> Self {
        Self {
            service: Service::new(threshold),
            workers,
            balanced_p95: false,
            completion_batches: Vec::new(),
        }
    }

    fn balanced_p95(workers: usize) -> Self {
        Self {
            service: Service::new(5),
            workers,
            balanced_p95: true,
            completion_batches: Vec::new(),
        }
    }
}

impl BehaviourSampler for WorkerSampler {
    type Walk = NoWalk;

    fn sample_batch_width(&self) -> usize {
        self.workers
    }

    fn sample(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Drawn, SampleHalt> {
        let sample = if self.balanced_p95 {
            let holds = trace % 20 != 19;
            Sample::Measured {
                holds,
                value: MeasureValue::Value(int(if holds { 5 } else { 12 })),
            }
        } else {
            self.service.read(test, seed, trace)?
        };
        Ok(Drawn {
            sample,
            steps: Vec::new(),
            end: None,
        })
    }

    fn sample_batch(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
    ) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
        let completion_order: Vec<_> = traces.iter().rev().copied().collect();
        self.completion_batches.push(completion_order.clone());
        completion_order
            .into_iter()
            .map(|trace| (trace, self.sample(test, seed, trace)))
            .collect()
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

/// FR-189-AC-1: `P95` with Okamoto accepts at 5 ms over `N = 23,026`
/// samples with an interval of half-width 1/100 whose lower end is at least
/// 19/20, and rejects at 2 ms with an upper end below 19/20; SPRT accepts
/// at 5 ms and rejects at 2 ms, each below 23,026 samples.
#[trace("TC-624")]
#[test]
fn p95_settles_by_okamoto_and_by_sprt() {
    let tests = one_test();
    let sampler = sampler_ref();
    let at = |milliseconds: i64| {
        StatisticalClaim::quantile(
            ratio(95, 100),
            QuantileComparison::AtMost,
            int(milliseconds),
            confidence(ratio(1, 100)),
        )
        .expect("P95")
    };
    let five = at(5);
    let two = at(2);
    let nineteen_twentieths = ratio(19, 20);

    let accepted = completed(run(
        request(&five, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::new(5),
    ));
    assert_eq!(accepted.decision, Decision::Accepted);
    assert_eq!(accepted.basis.samples, 23_026);
    assert_eq!(accepted.basis.coverage, Coverage::FiniteSample);
    let (lower, upper) = accepted.interval.clone().expect("an Okamoto interval");
    assert_eq!(upper.sub(&lower), ratio(2, 100));
    assert!(lower >= nineteen_twentieths);

    let rejected = completed(run(
        request(&two, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::new(2),
    ));
    assert_eq!(rejected.decision, Decision::Rejected);
    let (_, upper) = rejected.interval.expect("an Okamoto interval");
    assert!(upper < nineteen_twentieths);

    for (claim, threshold, decision) in [
        (&five, 5, Decision::Accepted),
        (&two, 2, Decision::Rejected),
    ] {
        let verdict = completed(run(
            request(claim, &tests, StatisticalMethod::Sprt, &sampler),
            &mut Service::new(threshold),
        ));
        assert_eq!(verdict.decision, decision);
        assert!(verdict.basis.samples < 23_026);
        assert_eq!(verdict.interval, None);
    }
}

/// FR-189-AC-2: two runs of one request give equal outcomes.
#[trace("TC-624", "FR-189-AC-2")]
#[test]
fn one_request_twice_gives_equal_outcomes() {
    let claim = p95();
    let tests = one_test();
    let sampler = sampler_ref();
    let first = run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::new(5),
    );
    let second = run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::new(5),
    );
    let (StatisticalOutcome::Completed(first), StatisticalOutcome::Completed(second)) =
        (&first, &second)
    else {
        panic!("both identical requests must complete");
    };
    assert_eq!(first, second);
}

/// FR-189-AC-3: two initial states run `m = 2` tests at `α' = β' = 1/200`,
/// sample `i` of test `j` at trace index `2i + j`.
#[trace("TC-624")]
#[test]
fn two_initial_states_run_two_bonferroni_tests_at_interleaved_traces() {
    let claim = p95();
    let tests = vec![
        TestSubject {
            initial: 0,
            binding: None,
            reference: None,
        },
        TestSubject {
            initial: 1,
            binding: None,
            reference: None,
        },
    ];
    let sampler = sampler_ref();
    let mut service = Service::new(5);
    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::Sprt, &sampler),
        &mut service,
    ));
    assert_eq!(verdict.basis.tests, 2);
    assert_eq!(verdict.basis.alpha_per_test, ratio(1, 200));
    assert_eq!(verdict.basis.beta_per_test, ratio(1, 200));
    for (initial, j) in [(0_u32, 0_u64), (1, 1)] {
        let traces: Vec<u64> = service
            .drawn
            .iter()
            .filter(|(state, _)| *state == initial)
            .map(|(_, trace)| *trace)
            .collect();
        assert!(!traces.is_empty());
        for (i, trace) in (0_u64..).zip(traces) {
            assert_eq!(trace, 2 * i + j);
        }
    }
}

/// FR-189-AC-4: activation counts only activated samples; a censored
/// sample exceeds the threshold; `quantile 0.5 of M >= 3` reduces to the
/// strict `Pr(M < 3) < 1/2`, which `Pr(M < 3) = 1/2` does not meet.
#[trace("TC-624", "FR-189-AC-4")]
#[test]
fn a_quantile_claim_counts_only_activated_samples() {
    let claim = p95();
    let tests = one_test();
    let sampler = sampler_ref();
    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::activated(5),
    ));
    assert_eq!(verdict.tests[0].samples, 23_026);
    assert!(verdict.tests[0].draws > verdict.tests[0].samples);

    let (event, _) = reduce_quantile(ratio(95, 100), QuantileComparison::AtMost, int(5));
    assert!(!event.holds(&MeasureValue::Censored { horizon: None }));

    let (event, bound) = reduce_quantile(ratio(1, 2), QuantileComparison::AtLeast, int(3));
    assert_eq!(
        event,
        MeasureEvent {
            strict: true,
            threshold: int(3)
        }
    );
    assert!(event.holds(&MeasureValue::Value(int(1))));
    assert!(!event.holds(&MeasureValue::Value(int(3))));
    assert_eq!(bound.comparison, Comparison::Below);
    assert!(
        !bound.holds(&ratio(1, 2)),
        "Pr(M < 3) = 1/2 meets the strict bound"
    );
}

/// A sampler that reports one fixed stop or sample for every draw.
struct Fixed {
    sample: Option<Result<Sample, SampleHalt>>,
    calls: u64,
}

impl ClaimSampler for Fixed {
    type Walk = NoWalk;

    fn read(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> Result<Sample, SampleHalt> {
        self.calls += 1;
        match self.sample.as_ref() {
            Some(Ok(sample)) => Ok(sample.clone()),
            Some(Err(_)) => self
                .sample
                .take()
                .expect("a stopped fixture draw is consumed once"),
            None => panic!("the sampled run must stop after its original fixture refusal"),
        }
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

fn fixed(sample: Result<Sample, SampleHalt>) -> Fixed {
    Fixed {
        sample: Some(sample),
        calls: 0,
    }
}

/// ADR-024 §7.1's `NoFault`: `probability >= 0.999` at `ι = 1/2000`.
fn no_fault() -> StatisticalClaim {
    claim(
        ClaimForm::Probability,
        Comparison::AtLeast,
        ratio(999, 1000),
        ratio(1, 2000),
    )
}

/// A bounded event's automaton over its state limit stops the run on that
/// limit, as FR-126's `ResourceExhausted` (incomplete, not failed); a
/// refused predicate read is EN-5's `PredicateRefused` refusal.
#[trace("TC-626")]
#[test]
fn an_automaton_over_its_limit_stops_and_a_refused_read_refuses() {
    let claim = no_fault();
    let tests = one_test();
    let sampler = sampler_ref();
    let outcome = run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut fixed(Err(SampleHalt::AutomatonStates { value: 1 << 20 })),
    );
    let StatisticalOutcome::Stopped { stop, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(stop, StatisticalStop::AutomatonStates { value: 1 << 20 });
    assert_refused(
        check_sampled(
            request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
            &mut fixed(Err(SampleHalt::PredicateRefused(ClauseOutcome::NotBoolean))),
            &Cancel::new(),
        ),
        StatisticalRefusal::PredicateRefused(ClauseOutcome::NotBoolean),
    );
}

/// FR-189-AC-5: a non-unique post-state is `Unsupported(NotMarkov)`; an
/// undecided contract conjunction ends its test Undecided,
/// `UndecidedSuccessor`; a `mean of` claim with SPRT is refused
/// `NotStatistical`.
#[trace("TC-624")]
#[test]
fn not_markov_undecided_successor_and_sequential_mean_settle_as_stated() {
    let claim = no_fault();
    let tests = one_test();
    let sampler = sampler_ref();
    let outcome = run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut fixed(Err(SampleHalt::NotMarkov(Box::new(not_markov())))),
    );
    let StatisticalOutcome::Unsupported { cause, provenance } = outcome else {
        panic!("expected Unsupported, got {outcome:?}");
    };
    assert_eq!(
        cause,
        StatisticalUnsupported::NotMarkov(Box::new(not_markov()))
    );
    assert_eq!(provenance.tests[0].traces.count, 1);

    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut fixed(Ok(Sample::UndecidedSuccessor)),
    ));
    let undecided = Decision::Undecided(UndecidedCause::UndecidedSuccessor);
    assert_eq!(verdict.tests[0].decision, undecided);
    assert_eq!(verdict.decision, undecided);

    let mean = claim_of_mean();
    assert_refused(
        check_sampled(
            request(&mean, &tests, StatisticalMethod::Sprt, &sampler),
            &mut fixed(Ok(Sample::Event(true))),
            &Cancel::new(),
        ),
        StatisticalRefusal::NotStatistical {
            method: StatisticalMethod::Sprt,
            form: ClaimForm::MeanOfFraction,
        },
    );
}

fn claim_of_mean() -> StatisticalClaim {
    claim(
        ClaimForm::MeanOfFraction,
        Comparison::AtLeast,
        ratio(1, 2),
        ratio(1, 10),
    )
}

/// FR-189 "Methods": a mean of a fraction is decided by the fixed-sample
/// method over the sample mean.
#[trace("TC-624")]
#[test]
fn okamoto_decides_a_mean_of_a_fraction_over_the_sample_mean() {
    let claim = claim_of_mean();
    let tests = one_test();
    let sampler = sampler_ref();
    let three_quarters = UnitFraction::try_from(ratio(3, 4)).expect("a fraction");
    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut fixed(Ok(Sample::Fraction(three_quarters))),
    ));
    assert_eq!(verdict.decision, Decision::Accepted);
    assert_eq!(verdict.estimate, Some(ratio(3, 4)));
    assert_eq!(UnitFraction::try_from(ratio(5, 4)), Err(NotAFraction));
}

/// FR-189-AC-13: a sampler that returns event samples for a mean-of-fraction
/// claim with Okamoto, `θ = 1/2`, `α = β = 1/3`, `ι = 2/5` and a non-strict
/// bound needs `N = ⌈ln 3 / (2ι²)⌉ = 4` samples; with 3 of the 4 counted
/// holding, the estimate is `3/4` and nothing is refused. A strict `Below`
/// bound on a mean of a fraction is refused `StrictBound`.
#[trace("TC-624", "FR-189-AC-13")]
#[test]
fn event_samples_of_a_mean_of_a_fraction_estimate_their_holding_share() {
    let confidence =
        StatisticalConfidence::new(ratio(1, 3), ratio(1, 3), ratio(2, 5)).expect("confidence");
    let bound = |comparison| ClaimBound {
        comparison,
        threshold: ratio(1, 2),
    };
    let claim = StatisticalClaim::new(
        ClaimForm::MeanOfFraction,
        bound(Comparison::AtLeast),
        confidence.clone(),
    )
    .expect("a non-strict mean of a fraction");
    let tests = one_test();
    let sampler = sampler_ref();
    let outcome = check_sampled(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut ByInitial(|_, trace| Sample::Event(trace != 3)),
        &Cancel::new(),
    )
    .expect("no refusal");
    let verdict = completed(outcome);
    assert_eq!(verdict.tests[0].samples, 4);
    assert_eq!(verdict.tests[0].estimate, Some(ratio(3, 4)));
    assert_eq!(verdict.estimate, Some(ratio(3, 4)));

    assert_eq!(
        StatisticalClaim::new(
            ClaimForm::MeanOfFraction,
            bound(Comparison::Below),
            confidence
        ),
        Err(ClaimRefusal::StrictBound)
    );
}

/// FR-189-AC-6's `Coin`: `v` starts 0 and each `flip` draws `b ~ {0: 1,
/// 1: 1}` at choice 0; `1 / (1 − c.v)` is undefined at the first position
/// with `v = 1`.
struct Coin {
    bit: Vec<Rational>,
    calls: u64,
}

fn coin_position(seed: u64, trace: u64, bit: &[Rational]) -> Option<u64> {
    (0_u64..3)
        .find(|step| draw(seed, trace, *step, 0, bit) == 1)
        .map(|step| step + 1)
}

impl ClaimSampler for Coin {
    type Walk = NoWalk;

    fn read(&mut self, _test: &TestSubject, seed: u64, trace: u64) -> Result<Sample, SampleHalt> {
        self.calls += 1;
        Ok(match coin_position(seed, trace, &self.bit) {
            Some(position) => Sample::Undefined(UndefinedEvaluation {
                site: UndefinedSite {
                    position,
                    state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(
                        b"\"v = 1\"".to_vec(),
                    ),
                    locus: UndefinedLocus::Contract("holds(1 / (1 - c.v) = 1)".to_owned()),
                    transition: None,
                    time: None,
                },
                cause: UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
            }),
            None => Sample::Event(true),
        })
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

/// FR-189-AC-6: the test is rejected at the first sample in trace-index
/// order that reaches `v = 1`, no further sample is drawn, and the result
/// names test 0, that trace index and the first position with `v = 1`,
/// cause division by zero; the claim settles `Completed` Rejected.
#[trace("TC-640", "FR-189-AC-6")]
#[test]
fn a_sampled_undefined_evaluation_rejects_at_once() {
    let claim = claim(
        ClaimForm::Probability,
        Comparison::AtLeast,
        ratio(1, 2),
        ratio(1, 10),
    );
    let tests = one_test();
    let sampler = sampler_ref();
    let bit = weights(&[1, 1]);
    let (first, position) = (0_u64..)
        .find_map(|trace| coin_position(7, trace, &bit).map(|position| (trace, position)))
        .expect("some trace reaches v = 1");
    let mut coin = Coin { bit, calls: 0 };
    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut coin,
    ));
    assert_eq!(verdict.decision, Decision::Rejected);
    assert_eq!(
        coin.calls,
        first + 1,
        "a sample was drawn after the undefined one"
    );
    let undefined = verdict.tests[0]
        .undefined
        .clone()
        .expect("the undefined evaluation");
    assert_eq!(undefined.test, 0);
    assert_eq!(undefined.trace, first);
    assert_eq!(undefined.evaluation.site.position, position);
    assert_eq!(
        undefined.evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
}

/// FR-189-AC-7's `Wide`: `spin(x) ~ {true: 1, false: 2^256}`.
struct Wide {
    calls: u64,
}

impl ClaimSampler for Wide {
    type Walk = NoWalk;

    fn read(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> Result<Sample, SampleHalt> {
        self.calls += 1;
        let two_256 = Rational::from_integer(Integer::one().shifted_left(256));
        let spin = [int(1), two_256];
        let at = ChoicePoint {
            seed: 7,
            trace: 0,
            step: 0,
            choice: 0,
        };
        match weighted_choice(at, &spin) {
            Err(WeightsRefusal::TotalAboveDrawRange(TotalAboveDrawRange { total })) => {
                Err(SampleHalt::TotalAboveDrawRange { total })
            }
            other => panic!("expected the draw range refusal, got {other:?}"),
        }
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

/// FR-189-AC-7: the run stops at the first sample and returns
/// `Unsupported(TotalAboveDrawRange{total})` with `total = 2^256 + 1`.
#[trace("TC-624", "FR-189-AC-7")]
#[test]
fn a_weight_total_above_the_draw_range_is_unsupported_at_the_first_sample() {
    let claim = claim(
        ClaimForm::Probability,
        Comparison::AtLeast,
        ratio(1, 2),
        ratio(1, 10),
    );
    let tests = one_test();
    let sampler = sampler_ref();
    let mut wide = Wide { calls: 0 };
    let outcome = run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut wide,
    );
    let StatisticalOutcome::Unsupported {
        cause: StatisticalUnsupported::TotalAboveDrawRange { total },
        ..
    } = outcome
    else {
        panic!("expected TotalAboveDrawRange, got {outcome:?}");
    };
    assert_eq!(wide.calls, 1);
    assert_eq!(
        total.to_string(),
        "115792089237316195423570985008687907853269984665640564039457584007913129639937"
    );
}

/// Each closed cycle's `(Y, L)`, as a walk recorded it.
type CycleLog = Rc<RefCell<Vec<(Rational, Rational)>>>;

/// ADR-024 §7.3's `Avail`: at `up`, `tick` draws `fail ~ {true: 1, false:
/// 1999}`; at `down`, `repair` draws `ok ~ {true: 9, false: 1}`; each at
/// choice 0, the one random parameter of the one enabled operation. With
/// `transient`, the walk starts at a start state no step re-enters; with
/// `duration`, an up position weighs 1 (`tick`) and a down position 3
/// (`repair`).
#[derive(Default)]
struct Avail {
    transient: bool,
    duration: bool,
    cycles: CycleLog,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Node {
    Start,
    Up,
    Down,
}

struct AvailWalk {
    seed: u64,
    trace: u64,
    step: u64,
    node: Node,
    initial: Node,
    duration: bool,
    fail: Vec<Rational>,
    repair: Vec<Rational>,
    open: (Rational, Rational),
    cycles: CycleLog,
}

impl RegenerationWalk for AvailWalk {
    fn step(&mut self) -> Result<WalkStep, SampleHalt> {
        let (holds, weight, next) = match self.node {
            Node::Start => (false, 1, Node::Up),
            Node::Up => {
                let failed = draw(self.seed, self.trace, self.step, 0, &self.fail) == 0;
                (true, 1, if failed { Node::Down } else { Node::Up })
            }
            Node::Down => {
                let repaired = draw(self.seed, self.trace, self.step, 0, &self.repair) == 0;
                let weight = if self.duration { 3 } else { 1 };
                (false, weight, if repaired { Node::Up } else { Node::Down })
            }
        };
        self.step += 1;
        self.node = next;
        let weight = int(weight);
        if holds {
            self.open.0 = self.open.0.add(&weight);
        }
        self.open.1 = self.open.1.add(&weight);
        let returned = next == self.initial;
        if returned {
            let cycle = std::mem::replace(&mut self.open, (int(0), int(0)));
            self.cycles.borrow_mut().push(cycle);
        }
        Ok(WalkStep::Position {
            holds,
            weight: Weight::try_from(weight).expect("a non-negative weight"),
            returned,
        })
    }
}

impl ClaimSampler for Avail {
    type Walk = AvailWalk;

    fn read(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> Result<Sample, SampleHalt> {
        Err(SampleHalt::NotMarkov(Box::new(not_markov())))
    }

    fn walk(&mut self, _test: &TestSubject, seed: u64, trace: u64) -> AvailWalk {
        let initial = if self.transient {
            Node::Start
        } else {
            Node::Up
        };
        AvailWalk {
            seed,
            trace,
            step: 0,
            node: initial,
            initial,
            duration: self.duration,
            fail: weights(&[1, 1999]),
            repair: weights(&[9, 1]),
            open: (int(0), int(0)),
            cycles: Rc::clone(&self.cycles),
        }
    }
}

/// ADR-024 §7.3's `LongRun`: `long-run fraction holds(v.up) >= 0.999` at
/// `ι = 1/5000`, or `<= 0.9995` with the same confidence.
fn long_run(comparison: Comparison, threshold: Rational) -> StatisticalClaim {
    claim(
        ClaimForm::LongRunFraction,
        comparison,
        threshold,
        ratio(1, 5000),
    )
}

/// The half-width after each recorded cycle, recomputed from the cycles
/// by `z · √(S² + 1/n) / (L̄ · √n)` with the same outward bounds, `S²` from
/// running sums of `Y`, `L`, `Y²`, `Y·L` and `L²`; `None` before an estimate
/// exists or below two cycles.
fn recomputed_half_widths(cycles: &[(Rational, Rational)], z: &Rational) -> Vec<Option<Rational>> {
    let zero = || int(0);
    let (mut y, mut l, mut yy, mut yl, mut ll) = (zero(), zero(), zero(), zero(), zero());
    let mut widths = Vec::with_capacity(cycles.len());
    for (count, (yk, lk)) in (1_i64..).zip(cycles) {
        y = y.add(yk);
        l = l.add(lk);
        yy = yy.add(&yk.mul(yk));
        yl = yl.add(&yk.mul(lk));
        ll = ll.add(&lk.mul(lk));
        let n = int(count);
        let width = (|| {
            let estimate = y.div(&l)?;
            let squares = yy
                .sub(&int(2).mul(&estimate).mul(&yl))
                .add(&estimate.mul(&estimate).mul(&ll));
            let variance = squares.div(&n.sub(&int(1)))?;
            let root = sqrt(&variance.add(&int(1).div(&n)?)).ok()?.upper;
            let mean = l.div(&n)?;
            z.mul(&root).div(&mean.mul(&sqrt(&n).ok()?.lower))
        })();
        widths.push(width);
    }
    widths
}

/// FR-190-AC-1: `LongRun` with `Regenerative{min_cycles: 100}` is accepted
/// with an estimate within 1/5000 of 1800/1801, a half-width at most 1/5000
/// and a lower end at least 999/1000, after the first `n >= 100` cycles at
/// which the half-width recomputed from the recorded cycles is at most
/// 1/5000, with asymptotic coverage; `<= 0.9995` is Undecided; two runs are
/// equal.
#[trace("TC-625", "FR-190-AC-1")]
#[test]
fn long_run_is_accepted_by_regeneration_with_asymptotic_coverage() {
    let claim = long_run(Comparison::AtLeast, ratio(999, 1000));
    let tests = one_test();
    let sampler = sampler_ref();
    let method = StatisticalMethod::Regenerative { min_cycles: 100 };
    let mut avail = Avail::default();
    let outcome = run(request(&claim, &tests, method, &sampler), &mut avail);
    let verdict = completed(outcome);
    assert_eq!(verdict.decision, Decision::Accepted);
    assert_eq!(verdict.basis.coverage, Coverage::Asymptotic);
    assert_eq!(verdict.basis.method, method);
    let estimate = verdict.estimate.clone().expect("an estimate");
    let exact = ratio(1800, 1801);
    let iota = ratio(1, 5000);
    let distance = if estimate > exact {
        estimate.sub(&exact)
    } else {
        exact.sub(&estimate)
    };
    assert!(distance <= iota);
    let (lower, upper) = verdict.interval.clone().expect("an interval");
    assert!(upper.sub(&lower) <= ratio(2, 5000));
    assert!(lower >= ratio(999, 1000));

    let cycles = avail.cycles.borrow().clone();
    let n = usize::try_from(verdict.basis.samples).expect("a cycle count");
    assert_eq!(cycles.len(), n);
    assert!(n > 100, "the run stopped at min_cycles");
    let z = normal_quantile_upper(&ratio(1, 100)).expect("z");
    let widths = recomputed_half_widths(&cycles, &z);
    let first = (100..=n)
        .find(|count| {
            widths[count - 1]
                .as_ref()
                .is_some_and(|width| *width <= iota)
        })
        .expect("some cycle count meets the half-width");
    assert_eq!(first, n);

    let again = run(
        request(&claim, &tests, method, &sampler),
        &mut Avail::default(),
    );
    assert_eq!(verdict, completed(again));

    let tight = long_run(Comparison::AtMost, ratio(9995, 10000));
    let undecided = completed(run(
        request(&tight, &tests, method, &sampler),
        &mut Avail::default(),
    ));
    assert_eq!(
        undecided.decision,
        Decision::Undecided(UndecidedCause::IndifferenceRegion)
    );
}

/// A walk whose every cycle is one position where `P` holds (FSpec
/// FR-408-AC-12's degenerate fixture).
struct Identical;

struct IdenticalWalk;

impl RegenerationWalk for IdenticalWalk {
    fn step(&mut self) -> Result<WalkStep, SampleHalt> {
        Ok(WalkStep::Position {
            holds: true,
            weight: Weight::unit(),
            returned: true,
        })
    }
}

impl ClaimSampler for Identical {
    type Walk = IdenticalWalk;

    fn read(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> Result<Sample, SampleHalt> {
        Err(SampleHalt::NotMarkov(Box::new(not_markov())))
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> IdenticalWalk {
        IdenticalWalk
    }
}

/// FR-190-AC-2: a start state no step re-enters stops `ResourceExhausted`
/// on `max_cycle_steps` with no decision; with `min_cycles` above what the
/// half-width rule needs, the run closes exactly `min_cycles` cycles. A
/// degenerate sample's half-width is `z / n`, so with `min_cycles` 1000 it
/// stops at exactly 11,632 cycles (FSpec FR-408-AC-12).
#[trace("TC-625", "TC-627", "FR-190-AC-2", "FR-191-AC-2")]
#[test]
fn a_transient_start_stops_on_max_cycle_steps_and_min_cycles_is_a_floor() {
    let claim = long_run(Comparison::AtLeast, ratio(999, 1000));
    let tests = one_test();
    let sampler = sampler_ref();
    let mut transient = request(
        &claim,
        &tests,
        StatisticalMethod::Regenerative { min_cycles: 100 },
        &sampler,
    );
    transient.limits.max_cycle_steps = 10_000;
    let mut avail = Avail {
        transient: true,
        ..Avail::default()
    };
    let outcome = run(transient, &mut avail);
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::Limit {
            limit: StatisticalLimit::MaxCycleSteps,
            value: 10_000,
        },
    );
    assert_eq!(
        StatisticalLimit::MaxCycleSteps.setting(),
        "statistical.max_cycle_steps"
    );
    assert_eq!(partial.samples, 0);
    assert_eq!(partial.draws, 10_000);

    let floor = |min_cycles| {
        completed(run(
            request(
                &claim,
                &tests,
                StatisticalMethod::Regenerative { min_cycles },
                &sampler,
            ),
            &mut Identical,
        ))
    };
    let degenerate = floor(1000);
    assert_eq!(degenerate.basis.samples, 11_632);
    assert_eq!(degenerate.decision, Decision::Accepted);
    assert_eq!(floor(20_000).basis.samples, 20_000);
}

/// FR-190-AC-3: under `weighted by duration` a down position weighs 3 in
/// `L_k`, the weight of the `repair` step that leaves it; `Regenerative`
/// for `P95` and `Okamoto` for `LongRun` are refused `NotStatistical`.
#[trace("TC-625", "FR-190-AC-3")]
#[test]
fn a_weighted_long_run_reads_each_position_weight_from_its_leaving_step() {
    let claim = claim(
        ClaimForm::LongRunFraction,
        Comparison::AtLeast,
        ratio(99, 100),
        ratio(1, 1000),
    );
    let tests = one_test();
    let sampler = sampler_ref();
    let method = StatisticalMethod::Regenerative { min_cycles: 100 };
    let mut avail = Avail {
        duration: true,
        ..Avail::default()
    };
    let verdict = completed(run(request(&claim, &tests, method, &sampler), &mut avail));
    let cycles = avail.cycles.borrow().clone();
    let failed = cycles
        .iter()
        .find(|(y, l)| l != y)
        .expect("some cycle visits down");
    // One up position (weight 1) and `k` down positions (weight 3 each).
    let down = failed.1.sub(&failed.0);
    assert_eq!(failed.0, int(1));
    assert!(quotient(&down, &int(3)).expect("a third").is_integer());
    let (y, l) = cycles
        .iter()
        .fold((int(0), int(0)), |(y, l), (yk, lk)| (y.add(yk), l.add(lk)));
    assert_eq!(verdict.estimate, y.div(&l));

    let p95 = p95();
    assert_refused(
        check_sampled(
            request(&p95, &tests, method, &sampler),
            &mut Service::new(5),
            &Cancel::new(),
        ),
        StatisticalRefusal::NotStatistical {
            method,
            form: ClaimForm::Quantile,
        },
    );
    assert_refused(
        check_sampled(
            request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
            &mut Avail::default(),
            &Cancel::new(),
        ),
        StatisticalRefusal::NotStatistical {
            method: StatisticalMethod::Okamoto,
            form: ClaimForm::LongRunFraction,
        },
    );
}

/// FR-191-AC-1: `NoFault` with Okamoto and `max_samples` 1,000,000 stops
/// before drawing, naming `statistical.max_samples`, the configured
/// 1,000,000 and the required 9,210,341, with no sample counted or drawn;
/// with 9,210,341 it completes and decides; the default is 16,777,216.
#[trace("TC-626", "TC-627", "FR-191-AC-1")]
#[test]
fn max_samples_stops_a_run_before_its_method_completes() {
    let claim = no_fault();
    let tests = one_test();
    let sampler = sampler_ref();
    let mut limited = request(&claim, &tests, StatisticalMethod::Okamoto, &sampler);
    limited.limits.max_samples = 1_000_000;
    let mut probe = fixed(Ok(Sample::Event(true)));
    let outcome = run(limited, &mut probe);
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::PreflightLimit {
            limit: StatisticalLimit::MaxSamples,
            value: 1_000_000,
            required: Integer::from(9_210_341_u64),
        },
    );
    assert_eq!(
        StatisticalLimit::MaxSamples.setting(),
        "statistical.max_samples"
    );
    assert_eq!((partial.samples, partial.draws, probe.calls), (0, 0, 0));

    let mut drawn = request(&claim, &tests, StatisticalMethod::Okamoto, &sampler);
    drawn.limits.max_draws = 1_000_000;
    let mut probe = fixed(Ok(Sample::Event(true)));
    let outcome = run(drawn, &mut probe);
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::PreflightLimit {
            limit: StatisticalLimit::MaxDraws,
            value: 1_000_000,
            required: Integer::from(9_210_341_u64),
        },
    );
    assert_eq!((partial.samples, partial.draws, probe.calls), (0, 0, 0));

    limited.limits.max_samples = 9_210_341;
    let verdict = completed(run(limited, &mut fixed(Ok(Sample::Event(true)))));
    assert_eq!(verdict.decision, Decision::Accepted);
    assert_eq!(verdict.basis.samples, 9_210_341);
    assert_eq!(StatisticalLimits::default().max_samples, 16_777_216);
}

/// FR-191-AC-1: a `max_draws` equal to `N` admits the run, which draws `N`
/// samples and settles; one below `N` stops before any draw.
#[trace("TC-624", "FR-191-AC-1")]
#[test]
fn a_max_draws_equal_to_the_sample_count_admits_the_run() {
    let claim = p95();
    let tests = one_test();
    let sampler = sampler_ref();
    let mut equal = request(&claim, &tests, StatisticalMethod::Okamoto, &sampler);
    equal.limits.max_draws = 23_026;
    let verdict = completed(run(equal, &mut Service::new(5)));
    assert_eq!(verdict.decision, Decision::Accepted);
    assert_eq!(
        (verdict.basis.samples, verdict.basis.draws),
        (23_026, 23_026)
    );

    let mut below = request(&claim, &tests, StatisticalMethod::Okamoto, &sampler);
    below.limits.max_draws = 23_025;
    let mut probe = fixed(Ok(Sample::Event(true)));
    let outcome = run(below, &mut probe);
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::PreflightLimit {
            limit: StatisticalLimit::MaxDraws,
            value: 23_025,
            required: Integer::from(23_026_u64),
        },
    );
    assert_eq!((partial.samples, partial.draws, probe.calls), (0, 0, 0));
}

/// FR-191-AC-6: fixed-N results are byte-identical across worker counts,
/// batches merge in trace order, and speculative samples stay out of a
/// max-samples result.
#[trace("FR-191-AC-6")]
#[test]
fn fixed_n_workers_preserve_results_and_merge_in_trace_order() {
    let output_limits = fsl_foundation::budget::OutputAdmissionLimits {
        work_units: fsl_replay::spine::DEFAULT_WORK_UNITS,
        output_bytes: fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT,
    };
    let mut output_admission = fsl_foundation::budget::OutputAdmission::new(output_limits);
    let tests = one_test();
    let sampler = sampler_ref();
    let p95 = p95();

    let mut serial_request = request(&p95, &tests, StatisticalMethod::Sprt, &sampler);
    serial_request.workers = 1;
    let serial = run(serial_request, &mut WorkerSampler::service(1, 5));
    let StatisticalOutcome::Completed(verdict) = &serial else {
        panic!("P95 with SPRT must complete");
    };
    assert_eq!(
        verdict.decision,
        Decision::Accepted,
        "P95 with SPRT should settle on the known service distribution"
    );
    let mut serial = fsl_replay::settle::statistical_terminal_record(
        settle(serial),
        fsl_replay::RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-4"),
    );
    let serial_bytes = serde_json::to_vec(&item(&mut serial, &mut output_admission))
        .expect("serial outcome bytes");

    for workers in [2, 4, 64] {
        let mut parallel_request = request(&p95, &tests, StatisticalMethod::Sprt, &sampler);
        parallel_request.workers = workers;
        let mut parallel_sampler = WorkerSampler::service(workers, 5);
        let parallel = run(parallel_request, &mut parallel_sampler);
        let mut parallel = fsl_replay::settle::statistical_terminal_record(
            settle(parallel),
            fsl_replay::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-4"),
        );
        let parallel_bytes = serde_json::to_vec(&item(&mut parallel, &mut output_admission))
            .expect("parallel outcome bytes");
        assert_eq!(parallel_bytes, serial_bytes, "workers={workers}");
        assert!(
            parallel_sampler
                .completion_batches
                .iter()
                .any(|batch| batch.len() > 1 && batch[0] > batch[batch.len() - 1]),
            "workers={workers} must exercise a higher trace finishing first"
        );
    }

    let no_fault = no_fault();
    let mut serial_limit = request(&no_fault, &tests, StatisticalMethod::Okamoto, &sampler);
    serial_limit.workers = 1;
    serial_limit.limits.max_samples = 1_000;
    let serial_limited = run(serial_limit, &mut WorkerSampler::service(1, 5));
    let StatisticalOutcome::Stopped {
        stop:
            StatisticalStop::PreflightLimit {
                limit: StatisticalLimit::MaxSamples,
                value: 1_000,
                required,
            },
        partial,
        ..
    } = &serial_limited
    else {
        panic!("expected the serial Okamoto preflight limit, got {serial_limited:?}");
    };
    assert_eq!(*required, Integer::from(9_210_341_u64));
    assert_eq!((partial.samples, partial.draws), (0, 0));
    let mut serial_limited = fsl_replay::settle::statistical_terminal_record(
        settle(serial_limited),
        fsl_replay::RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-4"),
    );
    let serial_limit_bytes = serde_json::to_vec(&item(&mut serial_limited, &mut output_admission))
        .expect("serial preflight bytes");

    for workers in [2, 4, 64] {
        let mut limited_request = request(&no_fault, &tests, StatisticalMethod::Okamoto, &sampler);
        limited_request.workers = workers;
        limited_request.limits.max_samples = 1_000;
        let mut limited_sampler = WorkerSampler::service(workers, 5);
        let limited = run(limited_request, &mut limited_sampler);
        let mut limited = fsl_replay::settle::statistical_terminal_record(
            settle(limited),
            fsl_replay::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-4"),
        );
        let limited_bytes = serde_json::to_vec(&item(&mut limited, &mut output_admission))
            .expect("preflight bytes");
        assert_eq!(limited_bytes, serial_limit_bytes, "workers={workers}");
        assert!(limited_sampler.completion_batches.is_empty());
    }

    let mut serial_limit_request = request(&p95, &tests, StatisticalMethod::Sprt, &sampler);
    serial_limit_request.workers = 1;
    serial_limit_request.limits.max_samples = 100;
    let serial_limited = run(serial_limit_request, &mut WorkerSampler::balanced_p95(1));
    let StatisticalOutcome::Stopped {
        stop:
            StatisticalStop::Limit {
                limit: StatisticalLimit::MaxSamples,
                value: 100,
            },
        partial: serial_partial,
        ..
    } = &serial_limited
    else {
        panic!("expected the serial max-samples stop, got {serial_limited:?}");
    };
    assert_eq!((serial_partial.samples, serial_partial.draws), (100, 100));
    let mut serial_limited = fsl_replay::settle::statistical_terminal_record(
        settle(serial_limited),
        fsl_replay::RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-4"),
    );
    let serial_limit_bytes = serde_json::to_vec(&item(&mut serial_limited, &mut output_admission))
        .expect("serial stopped bytes");

    let mut parallel_limit_request = request(&p95, &tests, StatisticalMethod::Sprt, &sampler);
    parallel_limit_request.workers = 4;
    parallel_limit_request.limits.max_samples = 100;
    let mut parallel_sampler = WorkerSampler::balanced_p95(4);
    let parallel_limited = run(parallel_limit_request, &mut parallel_sampler);
    let StatisticalOutcome::Stopped {
        stop:
            StatisticalStop::Limit {
                limit: StatisticalLimit::MaxSamples,
                value: 100,
            },
        partial: parallel_partial,
        ..
    } = &parallel_limited
    else {
        panic!("expected the parallel max-samples stop, got {parallel_limited:?}");
    };
    assert_eq!(
        (parallel_partial.samples, parallel_partial.draws),
        (100, 100)
    );
    let mut parallel_limited = fsl_replay::settle::statistical_terminal_record(
        settle(parallel_limited),
        fsl_replay::RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-4"),
    );
    let parallel_limit_bytes =
        serde_json::to_vec(&item(&mut parallel_limited, &mut output_admission))
            .expect("parallel stopped bytes");
    assert_eq!(parallel_limit_bytes, serial_limit_bytes);
    let mut physical_traces: Vec<_> = parallel_sampler
        .completion_batches
        .iter()
        .flatten()
        .copied()
        .collect();
    physical_traces.sort_unstable();
    assert_eq!(physical_traces, (0..100).collect::<Vec<_>>());
    assert!(physical_traces.len() <= 103);
}

/// FR-191-AC-2: the activation variant with SPRT and `max_draws` 1,000 stops
/// naming `statistical.max_draws`, with the draws reached in `partial`; a
/// cancelled handle stops `Cancelled`; neither carries a decision.
#[trace("TC-626", "TC-627", "FR-191-AC-2")]
#[test]
fn max_draws_and_cancellation_stop_with_no_decision() {
    let claim = p95();
    let tests = one_test();
    let sampler = sampler_ref();
    let mut limited = request(&claim, &tests, StatisticalMethod::Sprt, &sampler);
    limited.limits.max_draws = 1_000;
    let outcome = run(limited, &mut ByInitial(|_, _| Sample::NotActivated));
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::Limit {
            limit: StatisticalLimit::MaxDraws,
            value: 1_000,
        },
    );
    assert_eq!(
        StatisticalLimit::MaxDraws.setting(),
        "statistical.max_draws"
    );
    assert_eq!((partial.draws, partial.samples), (1_000, 0));

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let outcome = check_sampled(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::new(5),
        &cancel,
    )
    .expect("an outcome");
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(stop, StatisticalStop::Cancelled(CancelCause::Requested));
    assert_eq!(partial.draws, 0);
}

/// FR-191-AC-3: `P95` with SPRT and seed 7 twice gives equal results; the
/// run stopped by `max_samples` 100 and the rerun with the default limit
/// draw equal samples at trace indices 0 to 99; seed 8 is recorded and
/// draws a different sample at some trace index.
#[trace("TC-626")]
#[test]
fn a_rerun_reproduces_every_sample_from_its_seed() {
    let claim = p95();
    let tests = one_test();
    let sampler = sampler_ref();
    let sprt = request(&claim, &tests, StatisticalMethod::Sprt, &sampler);
    let first = run(sprt, &mut Service::new(5));
    let second = run(sprt, &mut Service::new(5));
    let (StatisticalOutcome::Completed(first), StatisticalOutcome::Completed(second)) =
        (&first, &second)
    else {
        panic!("both seeded reruns must complete");
    };
    assert_eq!(first, second);
    assert_eq!(first.provenance, second.provenance);

    let mut stopped = sprt;
    stopped.limits.max_samples = 100;
    let mut short = Service::new(5);
    assert!(matches!(
        run(stopped, &mut short),
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::Limit {
                limit: StatisticalLimit::MaxSamples,
                value: 100
            },
            ..
        }
    ));
    let mut full = Service::new(5);
    let _ = run(sprt, &mut full);
    let prefix = |service: &Service| -> Vec<(u64, i64)> {
        service
            .latencies
            .range(0..100)
            .map(|(trace, latency)| (*trace, *latency))
            .collect()
    };
    assert_eq!(prefix(&short).len(), 100);
    assert_eq!(prefix(&short), prefix(&full));

    let mut reseeded = sprt;
    reseeded.seed = 8;
    let mut other = Service::new(5);
    let outcome = run(reseeded, &mut other);
    let seed = match outcome {
        StatisticalOutcome::Completed(verdict) => verdict.provenance.seed,
        StatisticalOutcome::Stopped { provenance, .. }
        | StatisticalOutcome::Unsupported { provenance, .. } => provenance.seed,
    };
    assert_eq!(seed, 8);
    assert!(other.latencies.iter().any(|(trace, latency)| full
        .latencies
        .get(trace)
        .is_some_and(|seven| seven != latency)));
}

/// FR-191-AC-4: a two-test run records per test its initial state index,
/// binding and trace-index range, test 1 starting at trace 1 in steps of 2;
/// changing the method from Okamoto to SPRT changes the result's method.
#[trace("TC-626")]
#[test]
fn provenance_records_each_test_and_its_trace_range() {
    let claim = p95();
    let tests = vec![
        TestSubject {
            initial: 0,
            binding: None,
            reference: None,
        },
        TestSubject {
            initial: 1,
            binding: None,
            reference: None,
        },
    ];
    let sampler = sampler_ref();
    let okamoto = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::new(5),
    ));
    let provenance = &okamoto.provenance;
    assert_eq!(provenance.seed, 7);
    assert_eq!(provenance.sampler, sampler);
    assert_eq!(provenance.tests.len(), 2);
    let second = &provenance.tests[1];
    assert_eq!(
        (second.index, second.initial, &second.binding),
        (1, 1, &None)
    );
    assert_eq!((second.traces.first, second.traces.step), (1, 2));
    assert_eq!(second.traces.count, okamoto.tests[1].draws);
    let sprt = completed(run(
        request(&claim, &tests, StatisticalMethod::Sprt, &sampler),
        &mut Service::new(5),
    ));
    assert_eq!(okamoto.basis.method, StatisticalMethod::Okamoto);
    assert_eq!(sprt.basis.method, StatisticalMethod::Sprt);
}

/// FR-189-AC-16: Clopper–Pearson is selectable for an event claim, uses
/// Okamoto's fixed sample count, and records its finite-sample interval.
#[trace("TC-624", "FR-189-AC-16")]
#[test]
fn clopper_pearson_selectable() {
    let claim = claim(
        ClaimForm::Probability,
        Comparison::AtLeast,
        ratio(4, 5),
        ratio(1, 10),
    );
    let sampler = sampler_ref();
    let tests = one_test();
    let mut always_holds = fixed(Ok(Sample::Event(true)));
    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::ClopperPearson, &sampler),
        &mut always_holds,
    ));

    assert_eq!(verdict.decision, Decision::Accepted);
    assert_eq!(verdict.basis.method, StatisticalMethod::ClopperPearson);
    assert_eq!(verdict.basis.coverage, Coverage::FiniteSample);
    assert_eq!(verdict.basis.samples, 231);
    assert_eq!(verdict.tests[0].samples, 231);
    assert!(verdict.tests[0].interval.is_some());
    assert_eq!(always_holds.calls, 231);
}

/// A request is refused before any draw for no test (FR-189-AC-11's
/// refusal; its `no-initial-state` settlement is FR-192's) or a trace-index
/// overflow, and on the sampler's generator mismatch; a claim whose
/// indifference region leaves `(0, 1)`, or a strict bound off a quantile,
/// is not a claim EN-4 decides.
#[trace("TC-624")]
#[test]
fn requests_and_claims_outside_the_method_are_refused() {
    let claim = p95();
    let sampler = sampler_ref();
    let none: Vec<TestSubject> = Vec::new();
    let mut probe = fixed(Ok(Sample::Event(true)));
    assert_refused(
        check_sampled(
            request(&claim, &none, StatisticalMethod::Okamoto, &sampler),
            &mut probe,
            &Cancel::new(),
        ),
        StatisticalRefusal::NoTest,
    );
    let tests = vec![
        TestSubject {
            initial: 0,
            binding: None,
            reference: None,
        };
        2
    ];
    let mut overflowing = request(&claim, &tests, StatisticalMethod::Okamoto, &sampler);
    overflowing.limits.max_draws = u64::MAX;
    assert_refused(
        check_sampled(overflowing, &mut probe, &Cancel::new()),
        StatisticalRefusal::TraceIndexRange {
            max_draws: u64::MAX,
            tests: 2,
        },
    );
    assert_eq!(probe.calls, 0);

    let other =
        DefinitionRef::new("agent-ix", "filament.simulation.sampler/v2").expect("reference");
    let mut mismatch = fixed(Err(SampleHalt::GeneratorMismatch {
        supplied: other.clone(),
    }));
    assert_refused(
        check_sampled(
            request(&claim, &one_test(), StatisticalMethod::Okamoto, &sampler),
            &mut mismatch,
            &Cancel::new(),
        ),
        StatisticalRefusal::GeneratorMismatch { supplied: other },
    );

    let wide = ClaimBound {
        comparison: Comparison::AtLeast,
        threshold: ratio(1, 20),
    };
    assert_eq!(
        StatisticalClaim::new(ClaimForm::Probability, wide, confidence(ratio(1, 10))),
        Err(ClaimRefusal::NoIndifferenceRegion)
    );
    let strict = ClaimBound {
        comparison: Comparison::Below,
        threshold: ratio(1, 2),
    };
    assert_eq!(
        StatisticalClaim::new(ClaimForm::Probability, strict, confidence(ratio(1, 10))),
        Err(ClaimRefusal::StrictBound)
    );
}

/// A sampler whose sample is a function of the test's initial state and
/// the trace index.
struct ByInitial(fn(u32, u64) -> Sample);

impl ClaimSampler for ByInitial {
    type Walk = UndefinedWalk;

    fn read(&mut self, test: &TestSubject, _seed: u64, trace: u64) -> Result<Sample, SampleHalt> {
        Ok((self.0)(test.initial, trace))
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> UndefinedWalk {
        UndefinedWalk
    }
}

/// A walk whose first position evaluates `P` undefined.
struct UndefinedWalk;

impl RegenerationWalk for UndefinedWalk {
    fn step(&mut self) -> Result<WalkStep, SampleHalt> {
        Ok(WalkStep::Undefined {
            evaluation: undefined_evaluation(0),
            steps: Vec::new(),
            timed: false,
        })
    }
}

fn two_tests() -> Vec<TestSubject> {
    (0..2)
        .map(|initial| TestSubject {
            initial,
            binding: None,
            reference: None,
        })
        .collect()
}

fn half_claim() -> StatisticalClaim {
    claim(
        ClaimForm::Probability,
        Comparison::AtLeast,
        ratio(1, 2),
        ratio(1, 10),
    )
}

/// The undefined evaluation a sampler stub reports at `position`: a division
/// by zero (FR-189-AC-8).
fn undefined_evaluation(position: u64) -> UndefinedEvaluation {
    UndefinedEvaluation {
        site: UndefinedSite {
            position,
            state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(
                b"\"z.v = 1\"".to_vec(),
            ),
            locus: UndefinedLocus::Contract("holds(1 / (1 - z.v) = 1)".to_owned()),
            transition: None,
            time: None,
        },
        cause: UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
    }
}

fn undefined_at(position: u64) -> Sample {
    Sample::Undefined(undefined_evaluation(position))
}

/// FR-189-AC-8: an undefined first sample rejects the one test with no
/// estimate, no counted sample and the undefined evaluation at test 0,
/// trace 0, position 0, and the verdict has no estimate; with two initial
/// states, test 1 undefined keeps test 0's Accepted result beside it.
#[trace("TC-624", "TC-627", "FR-189-AC-8")]
#[test]
fn an_undefined_first_sample_rejects_with_no_estimate() {
    let claim = half_claim();
    let sampler = sampler_ref();
    let tests = one_test();
    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut ByInitial(|_, _| undefined_at(0)),
    ));
    assert_eq!(verdict.decision, Decision::Rejected);
    assert_eq!(verdict.estimate, None);
    let test = &verdict.tests[0];
    assert_eq!(
        (test.decision, &test.estimate, test.samples),
        (Decision::Rejected, &None, 0)
    );
    let undefined = test.undefined.as_ref().expect("the undefined evaluation");
    assert_eq!((undefined.test, undefined.trace), (0, 0));
    assert_eq!(undefined.evaluation.site.position, 0);

    let pair = two_tests();
    let kept = completed(run(
        request(&claim, &pair, StatisticalMethod::Okamoto, &sampler),
        &mut ByInitial(|initial, _| {
            if initial == 1 {
                undefined_at(0)
            } else {
                Sample::Event(true)
            }
        }),
    ));
    assert_eq!(kept.tests.len(), 2);
    assert_eq!(kept.tests[0].decision, Decision::Accepted);
    assert_eq!(kept.tests[1].decision, Decision::Rejected);
    assert_eq!(kept.decision, Decision::Rejected);
}

/// `Service` with an undefined second sample: trace 1's event evaluates
/// undefined.
struct SecondUndefined(Service);

impl ClaimSampler for SecondUndefined {
    type Walk = NoWalk;

    fn read(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Sample, SampleHalt> {
        if trace == 1 {
            Ok(undefined_at(1))
        } else {
            self.0.read(test, seed, trace)
        }
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

/// FR-189-AC-9: a P95 Okamoto test ended by an undefined second sample has
/// the first sample's value as its estimate and no interval; a decided
/// Okamoto test has an interval and an SPRT test none; a mean of a fraction
/// ended the same way has its first sample as its estimate; a regenerative
/// test that ends before its first positive-weight cycle has no estimate.
#[trace("TC-624", "FR-189-AC-9")]
#[test]
fn a_test_ended_early_keeps_the_estimate_its_counts_define() {
    let claim = p95();
    let tests = one_test();
    let sampler = sampler_ref();
    let mut service = SecondUndefined(Service::new(5));
    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut service,
    ));
    let first = service.0.latencies[&0];
    let expected = int(i64::from(first <= 5));
    assert_eq!(verdict.tests[0].estimate, Some(expected));
    assert_eq!(verdict.tests[0].interval, None);

    let decided = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::new(5),
    ));
    assert!(decided.tests[0].interval.is_some());
    let sequential = completed(run(
        request(&claim, &tests, StatisticalMethod::Sprt, &sampler),
        &mut Service::new(5),
    ));
    assert_eq!(sequential.tests[0].interval, None);

    let mean = claim_of_mean();
    let fraction = completed(run(
        request(&mean, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut ByInitial(|_, trace| {
            if trace == 0 {
                Sample::Fraction(UnitFraction::try_from(ratio(3, 4)).expect("a fraction"))
            } else {
                undefined_at(1)
            }
        }),
    ));
    assert_eq!(fraction.tests[0].estimate, Some(ratio(3, 4)));
    assert_eq!(fraction.tests[0].interval, None);

    let long = long_run(Comparison::AtLeast, ratio(999, 1000));
    let regenerative = completed(run(
        request(
            &long,
            &tests,
            StatisticalMethod::Regenerative { min_cycles: 100 },
            &sampler,
        ),
        &mut ByInitial(|_, _| Sample::NotActivated),
    ));
    assert_eq!(regenerative.tests[0].estimate, None);
}

fn finished(index: u32, decision: Decision, estimate: Option<Rational>) -> TestResult {
    TestResult {
        index,
        initial: index,
        binding: None,
        reference: None,
        decision,
        estimate,
        interval: None,
        quantile: None,
        samples: 1,
        draws: 1,
        undefined: None,
    }
}

/// FR-189-AC-10: the least favourable test is the worst decision, then the
/// smallest margin to the threshold, then the lowest index, a test with no
/// estimate having the worst margin.
#[trace("TC-624", "FR-189-AC-10")]
#[test]
fn the_least_favourable_test_follows_decision_margin_and_index() {
    let rejected = Decision::Rejected;
    let accepted = Decision::Accepted;
    let undecided = Decision::Undecided(UndecidedCause::IndifferenceRegion);
    let at_least = ClaimBound {
        comparison: Comparison::AtLeast,
        threshold: ratio(19, 20),
    };
    let chosen = |tests: &[TestResult], bound: &ClaimBound| {
        least_favourable(tests, bound.comparison).map(|test| test.index)
    };
    let cases = [
        (
            (rejected, Some(ratio(9, 10))),
            (rejected, Some(ratio(4, 5))),
            1,
        ),
        (
            (rejected, Some(ratio(9, 10))),
            (rejected, Some(ratio(9, 10))),
            0,
        ),
        ((accepted, Some(ratio(97, 100))), (rejected, None), 1),
        (
            (undecided, Some(ratio(19, 20))),
            (accepted, Some(ratio(99, 100))),
            0,
        ),
        (
            (accepted, Some(ratio(97, 100))),
            (accepted, Some(ratio(99, 100))),
            0,
        ),
    ];
    for ((first, first_estimate), (second, second_estimate), expected) in cases {
        let tests = [
            finished(0, first, first_estimate),
            finished(1, second, second_estimate),
        ];
        assert_eq!(chosen(&tests, &at_least), Some(expected));
    }
    let at_most = ClaimBound {
        comparison: Comparison::AtMost,
        threshold: ratio(1, 20),
    };
    let tests = [
        finished(0, accepted, Some(ratio(1, 100))),
        finished(1, accepted, Some(ratio(3, 100))),
    ];
    assert_eq!(chosen(&tests, &at_most), Some(1));
    let (_, below) = reduce_quantile(ratio(1, 2), QuantileComparison::AtLeast, int(3));
    let tests = [
        finished(0, accepted, Some(ratio(2, 5))),
        finished(1, accepted, Some(ratio(9, 20))),
    ];
    assert_eq!(chosen(&tests, &below), Some(1));
}

/// FR-189-AC-12: the activation variant with activation probability 0 and
/// `max_draws` 1,000 stops `MaxDraws` with no sample counted and no
/// decision.
#[trace("TC-624", "TC-627", "FR-189-AC-12")]
#[test]
fn a_quantile_claim_never_activated_stops_at_max_draws() {
    let claim = p95();
    let tests = one_test();
    let sampler = sampler_ref();
    let mut limited = request(&claim, &tests, StatisticalMethod::Okamoto, &sampler);
    limited.limits.max_draws = 30_000;
    let outcome = run(limited, &mut ByInitial(|_, _| Sample::NotActivated));
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::Limit {
            limit: StatisticalLimit::MaxDraws,
            value: 30_000,
        },
    );
    assert_eq!((partial.samples, partial.draws), (0, 30_000));
}

/// FR-191-AC-5: `NoFault` one sample short of `N` stops
/// `PreflightLimit{MaxSamples, 9,210,340, required 9,210,341}`
/// without drawing; a
/// `Stopped` and an `Unsupported` (`Wide`) outcome each carry the run's
/// provenance; a cancelled handle stops `Cancelled`.
#[trace("TC-626", "TC-627", "FR-191-AC-5")]
#[test]
fn max_samples_stops_before_the_next_draw_and_stops_carry_provenance() {
    let claim = no_fault();
    let tests = one_test();
    let sampler = sampler_ref();
    let mut limited = request(&claim, &tests, StatisticalMethod::Okamoto, &sampler);
    limited.limits.max_samples = 9_210_340;
    let mut probe = fixed(Ok(Sample::Event(true)));
    let outcome = run(limited, &mut probe);
    let StatisticalOutcome::Stopped {
        stop,
        partial,
        provenance,
    } = outcome
    else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::PreflightLimit {
            limit: StatisticalLimit::MaxSamples,
            value: 9_210_340,
            required: Integer::from(9_210_341_u64),
        },
    );
    assert_eq!(partial.samples, 0);
    assert_eq!(probe.calls, 0);
    assert_eq!(provenance.tests[0].traces.count, 0);

    let activation = p95();
    let mut activated = request(&activation, &tests, StatisticalMethod::Okamoto, &sampler);
    activated.limits.max_draws = 1_000;
    let mut service = Service::activated(5);
    let outcome = run(activated, &mut service);
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::PreflightLimit {
            limit: StatisticalLimit::MaxDraws,
            value: 1_000,
            required: Integer::from(23_026_u64),
        },
    );
    assert_eq!((partial.samples, partial.draws), (0, 0));

    let wide_claim = half_claim();
    let outcome = run(
        request(&wide_claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Wide { calls: 0 },
    );
    let StatisticalOutcome::Unsupported { provenance, .. } = outcome else {
        panic!("expected Unsupported, got {outcome:?}");
    };
    assert_eq!((provenance.seed, provenance.tests.len()), (7, 1));
    assert_eq!(provenance.tests[0].traces.count, 1);

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let outcome = check_sampled(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut fixed(Ok(Sample::Event(true))),
        &cancel,
    )
    .expect("an outcome");
    assert!(matches!(
        outcome,
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::Cancelled(CancelCause::Requested),
            ..
        }
    ));
}

/// FR-191-AC-1: Clopper-Pearson, which also has a fixed `N` (9,210,341 for
/// `NoFault`), stops before drawing with
/// the required `N` and the configured budget, as Okamoto does.
#[trace("TC-626", "TC-627", "FR-191-AC-1")]
#[test]
fn clopper_pearson_compares_its_sample_count_with_the_budgets_before_drawing() {
    let claim = no_fault();
    let tests = one_test();
    let sampler = sampler_ref();
    let mut limited = request(&claim, &tests, StatisticalMethod::ClopperPearson, &sampler);
    limited.limits.max_draws = 5_000_000;
    let mut probe = fixed(Ok(Sample::Event(true)));
    let outcome = run(limited, &mut probe);
    let StatisticalOutcome::Stopped { stop, partial, .. } = outcome else {
        panic!("expected Stopped, got {outcome:?}");
    };
    assert_fixed_stop(
        stop,
        StatisticalStop::PreflightLimit {
            limit: StatisticalLimit::MaxDraws,
            value: 5_000_000,
            required: Integer::from(9_210_341_u64),
        },
    );
    assert_eq!((partial.samples, partial.draws, probe.calls), (0, 0, 0));
}

/// FR-192-AC-2, FR-410: an accepted, a rejected and an undecided verdict
/// each carry the claim's own bound as written (its comparison, its
/// threshold, and a quantile's level beside them), not the reduced
/// probability bound.
#[trace("TC-627", "FR-192-AC-2")]
#[test]
fn a_verdict_carries_the_claims_own_bound() {
    let tests = one_test();
    let sampler = sampler_ref();
    let quantile = |comparison: QuantileComparison, c: i64| {
        StatisticalClaim::quantile(
            ratio(95, 100),
            comparison,
            int(c),
            confidence(ratio(1, 100)),
        )
        .expect("quantile claim")
    };

    let at_most = quantile(QuantileComparison::AtMost, 5);
    let accepted = completed(run(
        request(&at_most, &tests, StatisticalMethod::Sprt, &sampler),
        &mut Service::new(5),
    ));
    assert_eq!(accepted.decision, Decision::Accepted);
    assert_eq!(
        accepted.bound,
        VerdictBound {
            form: ClaimForm::Quantile,
            comparison: BoundComparison::LessOrEqual,
            threshold: int(5),
            level: Some(ratio(19, 20)),
        }
    );

    let at_least = quantile(QuantileComparison::AtLeast, 2);
    let rejected = completed(run(
        request(&at_least, &tests, StatisticalMethod::Sprt, &sampler),
        &mut Service::new(5),
    ));
    assert_eq!(rejected.decision, Decision::Rejected);
    assert_eq!(
        rejected.bound,
        VerdictBound {
            form: ClaimForm::Quantile,
            comparison: BoundComparison::GreaterOrEqual,
            threshold: int(2),
            level: Some(ratio(19, 20)),
        }
    );

    let tight = long_run(Comparison::AtMost, ratio(9995, 10000));
    let undecided = completed(run(
        request(
            &tight,
            &tests,
            StatisticalMethod::Regenerative { min_cycles: 100 },
            &sampler,
        ),
        &mut Avail::default(),
    ));
    assert_eq!(
        undecided.decision,
        Decision::Undecided(UndecidedCause::IndifferenceRegion)
    );
    assert_eq!(
        undecided.bound,
        VerdictBound {
            form: ClaimForm::LongRunFraction,
            comparison: BoundComparison::LessOrEqual,
            threshold: ratio(1999, 2000),
            level: None,
        }
    );

    for verdict in [accepted, rejected, undecided] {
        let expected = verdict.bound.clone();
        let record = settle(StatisticalOutcome::Completed(Box::new(verdict)));
        assert_eq!(measured(&record).bound, expected);
    }
}

/// Okamoto refuses a fraction for a Bernoulli test, as SPRT does.
#[test]
fn okamoto_refuses_a_fraction_for_a_probability_claim() {
    let claim = half_claim();
    let tests = one_test();
    let sampler = sampler_ref();
    let fraction = UnitFraction::try_from(ratio(1, 2)).expect("a fraction");
    assert_refused(
        check_sampled(
            request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
            &mut fixed(Ok(Sample::Fraction(fraction))),
            &Cancel::new(),
        ),
        StatisticalRefusal::FractionForEvent,
    );
}

/// FR-189-AC-14: the `max_draws · m` trace-index check applies only to the
/// interleaved methods. Over two tests, a regenerative request with
/// `max_draws` `u64::MAX` is not refused `TraceIndexRange`, since test `j`
/// uses trace index `j` alone, and the same `max_draws` under Okamoto is.
#[trace("TC-624", "FR-189-AC-14")]
#[test]
fn a_regenerative_request_is_not_refused_for_the_interleaved_trace_range() {
    let claim = long_run(Comparison::AtLeast, ratio(999, 1000));
    let tests = two_tests();
    let sampler = sampler_ref();
    let mut huge = request(
        &claim,
        &tests,
        StatisticalMethod::Regenerative { min_cycles: 1000 },
        &sampler,
    );
    huge.limits.max_draws = u64::MAX;
    let verdict = completed(run(huge, &mut Identical));
    assert_eq!(verdict.decision, Decision::Accepted);
    assert_eq!(verdict.provenance.tests[1].traces.first, 1);

    let event = p95();
    let mut interleaved = request(&event, &tests, StatisticalMethod::Okamoto, &sampler);
    interleaved.limits.max_draws = u64::MAX;
    let mut probe = fixed(Ok(Sample::Event(true)));
    assert_refused(
        check_sampled(interleaved, &mut probe, &Cancel::new()),
        StatisticalRefusal::TraceIndexRange {
            max_draws: u64::MAX,
            tests: 2,
        },
    );
    assert_eq!(probe.calls, 0);
}

/// `Service` with the steps of each sample: one step per attempt, drawing
/// `d` and `outcome`, with the step probability `w(d) · w(outcome)`.
struct ServiceSteps(Service);

/// The step probability of an attempt that drew `d` at `duration` and
/// failed or not: `w(d)/100 · w(outcome)/100`.
fn attempt_probability(duration: usize, failed: bool) -> Rational {
    let d = [90, 7, 3][duration];
    let outcome = if failed { 2 } else { 98 };
    ratio(d * outcome, 10_000)
}

impl BehaviourSampler for ServiceSteps {
    type Walk = NoWalk;

    fn sample_batch_width(&self) -> usize {
        1
    }

    fn sample(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Drawn, SampleHalt> {
        let sample = self.0.read(test, seed, trace)?;
        let attempts = self.0.attempts.get(&trace).cloned().unwrap_or_default();
        let steps = attempts
            .into_iter()
            .map(|(duration, failed)| SampledStep {
                transition: fsl_eval::simulation::model::TransitionId::Stutter,
                delay: None,
                post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(
                    b"\"attempt\"".to_vec(),
                ),
                draws: [u32::try_from(duration).expect("small"), u32::from(failed)]
                    .into_iter()
                    .zip(0..)
                    .map(|(selected, choice)| fsl_eval::simulation::Draw {
                        choice: Some(choice),
                        value: fsl_eval::simulation::DrawValue::Item { selected },
                    })
                    .collect(),
                random: vec![
                    filament_exact::Value::Integer(Integer::from(MILLISECONDS[duration])),
                    filament_exact::Value::Boolean(!failed),
                ],
                probability: attempt_probability(duration, failed),
                rewards: Vec::new(),
            })
            .collect();
        Ok(Drawn {
            sample,
            steps,
            end: None,
        })
    }

    fn sample_batch(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
    ) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
        serial_sample_batch(self, test, seed, traces)
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

fn settle(outcome: StatisticalOutcome) -> fsl_replay::statistical::StatisticalRecord {
    let meter = filament_exact::ScalarLimits {
        integer_bits: 64,
        decimal_digits: 64,
        scale_expansion: 64,
        text_input_bytes: 64,
        text_scalars: 64,
        normalized_scalars: 64,
        unit_edges: 64,
        value_occurrences: 64,
        work_units: 4_096,
        result_units: 64,
        projection_bytes: 64,
    };
    fsl_replay::settle::settle_statistical(
        outcome,
        fsl_replay::statistical::SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits {
                max_candidates: 512,
            },
            meter: &meter,
        },
    )
    .expect("the statistical fixture settles without a native construction failure")
}

fn measured(record: &fsl_replay::statistical::StatisticalRecord) -> &StatisticalVerdict {
    match record.value.native_value() {
        fsl_replay::TerminalValue::Measured(verdict) => verdict,
        other => panic!("expected a measured record, got {other:?}"),
    }
}

fn item(
    record: &mut fsl_replay::TerminalRecord,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> fsl_replay::OutcomeItem {
    fsl_replay::OutcomeItem::from_terminal_using(record, output_owner)
        .expect("the fixture's actual parent request admits its original terminal projection")
}

/// FR-192-AC-2: FR-189-AC-1's Okamoto result at 5 ms settles `measured`,
/// accepted, with an interval, finite-sample coverage, 23,026 samples, one
/// test and `α' = 1/100`; the SPRT result at 2 ms settles `measured`,
/// rejected, with no interval; FR-190-AC-1's result settles accepted with
/// asymptotic coverage.
#[trace("TC-627", "FR-192-AC-2")]
#[test]
fn okamoto_sprt_and_regenerative_results_settle_measured() {
    let tests = one_test();
    let sampler = sampler_ref();
    let at = |milliseconds: i64| {
        StatisticalClaim::quantile(
            ratio(95, 100),
            QuantileComparison::AtMost,
            int(milliseconds),
            confidence(ratio(1, 100)),
        )
        .expect("P95")
    };
    let five = at(5);
    let two = at(2);

    let okamoto = settle(run(
        request(&five, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Service::new(5),
    ));
    assert_eq!(okamoto.measured(), Some(Decision::Accepted));
    assert_eq!(
        okamoto.category(),
        filament_semantic_value::catalog::Category::Success
    );
    let verdict = measured(&okamoto);
    assert!(verdict.interval.is_some());
    assert_eq!(verdict.basis.coverage, Coverage::FiniteSample);
    assert_eq!(verdict.basis.samples, 23_026);
    assert_eq!(verdict.basis.tests, 1);
    assert_eq!(verdict.basis.alpha_per_test, ratio(1, 100));

    let sprt = settle(run(
        request(&two, &tests, StatisticalMethod::Sprt, &sampler),
        &mut Service::new(2),
    ));
    assert_eq!(sprt.measured(), Some(Decision::Rejected));
    assert_eq!(
        sprt.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(measured(&sprt).interval, None);

    let long = long_run(Comparison::AtLeast, ratio(999, 1000));
    let regenerative = settle(run(
        request(
            &long,
            &tests,
            StatisticalMethod::Regenerative { min_cycles: 100 },
            &sampler,
        ),
        &mut Avail::default(),
    ));
    assert_eq!(regenerative.measured(), Some(Decision::Accepted));
    assert_eq!(measured(&regenerative).basis.coverage, Coverage::Asymptotic);
}

/// FR-192-AC-3: a request with `P95` accepted and the 2 ms claim rejected
/// fails the pipeline gate with the status of a request holding one O-16
/// violation; without the rejected item it passes; its proof summary counts
/// no proved item.
#[trace("TC-627", "FR-192-AC-3")]
#[test]
fn a_rejected_measurement_fails_the_gate_as_a_violation() {
    use filament_semantic_value::catalog::Category;
    use fsl_replay::{Operation, OutcomeDocument, OutcomeItem, RequestIndex};
    let output_limits = fsl_foundation::budget::OutputAdmissionLimits {
        work_units: fsl_replay::spine::DEFAULT_WORK_UNITS,
        output_bytes: fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT,
    };
    let mut output_admission = fsl_foundation::budget::OutputAdmission::new(output_limits);

    let tests = one_test();
    let sampler = sampler_ref();
    let at = |milliseconds: i64| {
        StatisticalClaim::quantile(
            ratio(95, 100),
            QuantileComparison::AtMost,
            int(milliseconds),
            confidence(ratio(1, 100)),
        )
        .expect("P95")
    };
    let (five, two) = (at(5), at(2));
    let accepted = run(
        request(&five, &tests, StatisticalMethod::Sprt, &sampler),
        &mut Service::new(5),
    );
    let rejected = run(
        request(&two, &tests, StatisticalMethod::Sprt, &sampler),
        &mut Service::new(2),
    );
    let mut accepted = fsl_replay::settle::statistical_terminal_record(
        settle(accepted),
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-4"),
    );
    let mut rejected = fsl_replay::settle::statistical_terminal_record(
        settle(rejected),
        RequestIndex::new(1),
        fsl_foundation::BackendId::new("en-4"),
    );

    let both = OutcomeDocument::settled(
        Operation::Analyze,
        None,
        vec![
            item(&mut accepted, &mut output_admission),
            item(&mut rejected, &mut output_admission),
        ],
    );
    let violation = OutcomeDocument::settled(
        Operation::Analyze,
        None,
        vec![
            item(&mut accepted, &mut output_admission),
            OutcomeItem::undefined_evaluation(RequestIndex::new(1), "at", "cause"),
        ],
    );
    assert_eq!(violation.category(), Category::Violation);
    assert_eq!(both.category(), violation.category());
    assert_eq!(
        both.category().exit_code(),
        violation.category().exit_code()
    );
    let passing = OutcomeDocument::settled(
        Operation::Analyze,
        None,
        vec![item(&mut accepted, &mut output_admission)],
    );
    assert_eq!(passing.category(), Category::Success);

    let json = serde_json::to_value(both.items()).expect("items");
    let proved = json
        .as_array()
        .expect("an array")
        .iter()
        .filter(|item| item["result"] == "proved")
        .count();
    assert_eq!(proved, 0);
}

/// FR-192-AC-5: FR-189-AC-6's result settles `measured`, rejected, category
/// violation, with the test's `UndefinedEvaluation` in the record, and fails
/// the pipeline gate as a violation does.
#[trace("TC-640", "FR-192-AC-5")]
#[test]
fn an_undefined_sample_settles_measured_rejected() {
    let output_limits = fsl_foundation::budget::OutputAdmissionLimits {
        work_units: fsl_replay::spine::DEFAULT_WORK_UNITS,
        output_bytes: fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT,
    };
    let mut output_admission = fsl_foundation::budget::OutputAdmission::new(output_limits);
    let claim = claim(
        ClaimForm::Probability,
        Comparison::AtLeast,
        ratio(1, 2),
        ratio(1, 10),
    );
    let tests = one_test();
    let sampler = sampler_ref();
    let outcome = run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &sampler),
        &mut Coin {
            bit: weights(&[1, 1]),
            calls: 0,
        },
    );
    let record = settle(outcome);
    assert_eq!(record.measured(), Some(Decision::Rejected));
    assert_eq!(
        record.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    let undefined = measured(&record).tests[0]
        .undefined
        .clone()
        .expect("the record keeps the undefined evaluation");
    assert_eq!(
        undefined.evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );

    let mut terminal = fsl_replay::settle::statistical_terminal_record(
        record,
        fsl_replay::RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-4"),
    );
    let entry = item(&mut terminal, &mut output_admission);
    let json = serde_json::to_value(&entry).expect("an item");
    assert_eq!(json["measured"], "rejected");
    assert_eq!(json["cause"]["kind"], "undefined-evaluation");
    assert_eq!(
        json["cause"]["where"],
        format!(
            "test 0, trace {}, position {}",
            undefined.trace, undefined.evaluation.site.position
        )
    );
    assert_eq!(json["cause"]["cause"], "division-by-zero");
    let gate =
        fsl_replay::OutcomeDocument::settled(fsl_replay::Operation::Analyze, None, vec![entry]);
    assert_eq!(
        gate.category(),
        filament_semantic_value::catalog::Category::Violation
    );
}

/// FR-193 "Keeping witnesses" over `Service` and the 2 ms claim with seed
/// 7 and `max_witnesses` 3: the three violating samples first in trace
/// order, each with latency above 2 ms, its measure that latency and its path
/// probability the product of its steps'; an attempt that drew `d = 3 ms`
/// and `Ok` has probability `343/5000`.
#[trace("TC-628")]
#[test]
fn the_first_violating_samples_are_kept_in_trace_order() {
    let two = StatisticalClaim::quantile(
        ratio(95, 100),
        QuantileComparison::AtMost,
        int(2),
        confidence(ratio(1, 100)),
    )
    .expect("P95 at 2 ms");
    let tests = one_test();
    let sampler = sampler_ref();
    let mut witnessed = ServiceSteps(Service::new(2));
    let verdict = completed(run(
        SampledRequest {
            workers: 1,
            max_witnesses: 3,
            ..request(&two, &tests, StatisticalMethod::Sprt, &sampler)
        },
        &mut witnessed,
    ));
    let latencies = &witnessed.0.latencies;
    let expected: Vec<u64> = latencies
        .iter()
        .filter(|(_, latency)| **latency > 2)
        .map(|(trace, _)| *trace)
        .take(3)
        .collect();
    let kept: Vec<u64> = verdict
        .witnesses
        .iter()
        .map(|witness| witness.trace)
        .collect();
    assert_eq!(kept, expected);
    for witness in &verdict.witnesses {
        assert_eq!(witness.test, 0);
        let latency = latencies[&witness.trace];
        assert_eq!(
            witness.value,
            WitnessValue::Measure(MeasureValue::Value(int(latency)))
        );
        let product = witness
            .steps
            .iter()
            .fold(int(1), |product, step| product.mul(&step.probability));
        assert_eq!(witness.path_probability, product);
        assert!(!witness.steps.is_empty());
    }
    assert_eq!(attempt_probability(1, false), ratio(343, 5000));
}

/// FR-193: witnesses are kept first in trace-index order across tests, not
/// in the order the tests ran.
#[trace("TC-628")]
#[test]
fn witnesses_interleave_across_tests_by_trace_index() {
    let two = StatisticalClaim::quantile(
        ratio(95, 100),
        QuantileComparison::AtMost,
        int(2),
        confidence(ratio(1, 100)),
    )
    .expect("P95 at 2 ms");
    let tests = two_tests();
    let sampler = sampler_ref();
    let mut witnessed = ServiceSteps(Service::new(2));
    let verdict = completed(run(
        SampledRequest {
            workers: 1,
            max_witnesses: 4,
            ..request(&two, &tests, StatisticalMethod::Sprt, &sampler)
        },
        &mut witnessed,
    ));
    let expected: Vec<u64> = witnessed
        .0
        .latencies
        .iter()
        .filter(|(_, latency)| **latency > 2)
        .map(|(trace, _)| *trace)
        .take(4)
        .collect();
    let kept: Vec<(u32, u64)> = verdict
        .witnesses
        .iter()
        .map(|witness| (witness.test, witness.trace))
        .collect();
    assert_eq!(
        kept.iter().map(|(_, trace)| *trace).collect::<Vec<_>>(),
        expected
    );
    for (test, trace) in &kept {
        assert_eq!(
            u64::from(*test),
            trace % 2,
            "trace i · 2 + j belongs to test j"
        );
    }
    for test in 0..2 {
        assert!(
            kept.iter().any(|(kept, _)| *kept == test),
            "test {test} contributes a witness: {kept:?}"
        );
    }
}

/// FR-193: a sample on which the claim evaluates undefined is kept as a
/// witness with value `Undefined(UndefinedEvaluation)` whatever
/// `max_witnesses` is.
#[trace("TC-640")]
#[test]
fn an_undefined_sample_is_kept_whatever_max_witnesses_is() {
    let claim = claim(
        ClaimForm::Probability,
        Comparison::AtLeast,
        ratio(1, 2),
        ratio(1, 10),
    );
    let tests = one_test();
    let sampler = sampler_ref();
    let verdict = completed(run(
        SampledRequest {
            workers: 1,
            max_witnesses: 0,
            ..request(&claim, &tests, StatisticalMethod::Okamoto, &sampler)
        },
        &mut Coin {
            bit: weights(&[1, 1]),
            calls: 0,
        },
    ));
    let undefined = verdict.tests[0].undefined.clone().expect("undefined");
    let [witness] = &verdict.witnesses[..] else {
        panic!("one witness: {:?}", verdict.witnesses)
    };
    assert_eq!(witness.trace, undefined.trace);
    assert_eq!(witness.value, WitnessValue::Undefined(undefined.evaluation));
}

/// FR-193: `LongRun` keeps no witness.
#[trace("TC-628")]
#[test]
fn a_long_run_fraction_keeps_no_witness() {
    let claim = long_run(Comparison::AtLeast, ratio(999, 1000));
    let tests = one_test();
    let sampler = sampler_ref();
    let verdict = completed(run(
        request(
            &claim,
            &tests,
            StatisticalMethod::Regenerative { min_cycles: 100 },
            &sampler,
        ),
        &mut Avail::default(),
    ));
    assert_eq!(verdict.decision, Decision::Accepted);
    assert!(verdict.witnesses.is_empty());
}

/// FR-193: a sample is on the violating side of its bound when its event is
/// false against `>= θ` and true against `<= θ` or the strict `< θ`, and
/// when its fraction is below `θ` against `>= θ` or above it against `<= θ`;
/// an unactivated sample is no witness.
#[trace("TC-628")]
#[test]
fn the_violating_side_follows_the_bound_direction() {
    let bound = |comparison| ClaimBound {
        comparison,
        threshold: ratio(1, 2),
    };
    let fraction =
        |value: Rational| Sample::Fraction(UnitFraction::try_from(value).expect("a fraction"));
    for (comparison, sample, value) in [
        (
            Comparison::AtLeast,
            Sample::Event(false),
            Some(WitnessValue::Event(false)),
        ),
        (Comparison::AtLeast, Sample::Event(true), None),
        (
            Comparison::AtMost,
            Sample::Event(true),
            Some(WitnessValue::Event(true)),
        ),
        (
            Comparison::Below,
            Sample::Event(true),
            Some(WitnessValue::Event(true)),
        ),
        (Comparison::Below, Sample::Event(false), None),
        (
            Comparison::AtLeast,
            fraction(ratio(1, 4)),
            Some(WitnessValue::Fraction(ratio(1, 4))),
        ),
        (Comparison::AtLeast, fraction(ratio(1, 2)), None),
        (
            Comparison::AtMost,
            fraction(ratio(3, 4)),
            Some(WitnessValue::Fraction(ratio(3, 4))),
        ),
        (Comparison::AtMost, fraction(ratio(1, 4)), None),
        (Comparison::AtLeast, Sample::NotActivated, None),
    ] {
        assert_eq!(
            violating(&bound(comparison), &sample),
            value,
            "{comparison:?} {sample:?}"
        );
    }
}

/// A claim of `form` at threshold `theta` whose Okamoto sample count is 4:
/// `α = β = alpha` and `ι = iota` give `N = ⌈ln(1/α) / (2 ι²)⌉ = 4`, so the
/// test ends after exactly 4 counted samples.
fn four_sample_claim(
    form: ClaimForm,
    at_most: i64,
    theta: Rational,
    alpha: Rational,
    iota: Rational,
) -> StatisticalClaim {
    let confidence = StatisticalConfidence::new(alpha.clone(), alpha, iota).expect("confidence");
    match form {
        ClaimForm::Quantile => {
            StatisticalClaim::quantile(theta, QuantileComparison::AtMost, int(at_most), confidence)
        }
        _ => StatisticalClaim::new(
            form,
            ClaimBound {
                comparison: Comparison::AtLeast,
                threshold: theta,
            },
            confidence,
        ),
    }
    .expect("claim")
}

/// A stub whose sample at trace index `i` is the `i`-th of `measures`, a
/// censored sample for `None`.
struct Measures(&'static [Option<i64>]);

impl ClaimSampler for Measures {
    type Walk = UndefinedWalk;

    fn read(&mut self, _test: &TestSubject, _seed: u64, trace: u64) -> Result<Sample, SampleHalt> {
        let measure = usize::try_from(trace)
            .ok()
            .and_then(|index| self.0.get(index))
            .copied()
            .flatten();
        Ok(Sample::Measured {
            holds: true,
            value: measure.map_or(MeasureValue::Censored { horizon: None }, |v| {
                MeasureValue::Value(ratio(v, 1))
            }),
        })
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> UndefinedWalk {
        UndefinedWalk
    }
}

/// The only test of a completed run over `claim`.
fn only_test(claim: &StatisticalClaim, sampler: &mut impl BehaviourSampler) -> TestResult {
    let tests = one_test();
    let reference = sampler_ref();
    let verdict = completed(run(
        request(claim, &tests, StatisticalMethod::Okamoto, &reference),
        sampler,
    ));
    verdict.tests.into_iter().next().expect("one test")
}

/// FR-189-AC-15: through the sampler seam, a quantile test over 4 counted
/// samples reports the nearest-rank quantile (the `⌈q · n⌉`-th smallest, a
/// censored sample after every value), `Censored` when that rank is among
/// the censored samples, and none for a probability-bound test or a test
/// that counted no sample.
#[trace("TC-624", "FR-189-AC-15")]
#[test]
fn a_quantile_test_reports_its_nearest_rank_quantile() {
    const FINITE: &[Option<i64>] = &[Some(1), Some(3), Some(2), Some(5)];
    const CENSORED: &[Option<i64>] = &[Some(1), Some(3), Some(2), None];
    let half = four_sample_claim(
        ClaimForm::Quantile,
        3,
        ratio(1, 2),
        ratio(3, 10),
        ratio(2, 5),
    );
    let test = only_test(&half, &mut Measures(FINITE));
    assert_eq!(test.samples, 4);
    assert_eq!(test.quantile, Some(MeasureValue::Value(ratio(2, 1))));

    // `⌈9/10 · 4⌉ = 4` lies among the censored samples.
    let ninety = four_sample_claim(
        ClaimForm::Quantile,
        3,
        ratio(9, 10),
        ratio(981, 1000),
        ratio(1, 20),
    );
    let test = only_test(&ninety, &mut Measures(CENSORED));
    assert_eq!(test.samples, 4);
    assert_eq!(
        test.quantile,
        Some(MeasureValue::Censored { horizon: None })
    );
    // `⌈1/2 · 4⌉ = 2` is the 2nd smallest, 2.
    let test = only_test(&half, &mut Measures(CENSORED));
    assert_eq!(test.quantile, Some(MeasureValue::Value(ratio(2, 1))));

    // A probability-bound test has no quantile.
    let probability = four_sample_claim(
        ClaimForm::Probability,
        3,
        ratio(1, 2),
        ratio(3, 10),
        ratio(2, 5),
    );
    let test = only_test(&probability, &mut fixed(Ok(Sample::Event(true))));
    assert_eq!(test.samples, 4);
    assert_eq!(test.quantile, None);

    // A quantile test that counted no sample has no estimate and no quantile.
    let subject = &one_test()[0];
    let decided = Decided {
        decision: Decision::Undecided(UndecidedCause::IndifferenceRegion),
        estimate: None,
        interval: None,
        undefined: None,
    };
    let empty = test_result(0, subject, decided, &Tally::new(), Some(&ratio(1, 2)));
    assert_eq!(empty.estimate, None);
    assert_eq!(empty.quantile, None);
}

/// A stub with one constant measure per test, by the test's initial state.
struct PerInitial {
    event: MeasureEvent,
    measures: [Option<i64>; 2],
}

impl ClaimSampler for PerInitial {
    type Walk = UndefinedWalk;

    fn read(&mut self, test: &TestSubject, _seed: u64, _trace: u64) -> Result<Sample, SampleHalt> {
        let measure = usize::try_from(test.initial)
            .ok()
            .and_then(|index| self.measures.get(index))
            .copied()
            .flatten();
        let value = measure.map_or(MeasureValue::Censored { horizon: None }, |v| {
            MeasureValue::Value(ratio(v, 1))
        });
        Ok(Sample::Measured {
            holds: self.event.holds(&value),
            value,
        })
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> UndefinedWalk {
        UndefinedWalk
    }
}

/// FR-192-AC-6: a quantile claim's verdict carries the least favourable
/// test's `quantile` -- a value, or censored -- and the verdict of a
/// probability-bound claim carries none.
#[trace("TC-627", "FR-192-AC-6")]
#[test]
fn the_verdict_carries_the_least_favourable_tests_quantile() {
    let two_tests = [
        TestSubject {
            initial: 0,
            binding: None,
            reference: None,
        },
        TestSubject {
            initial: 1,
            binding: None,
            reference: None,
        },
    ];
    let reference = sampler_ref();
    // `m = 2` at `α = β = 3/5`, `ι = 2/5`: `α' = 3/10` and `N = 4` per test.
    let verdict_of = |claim: &StatisticalClaim, event, measures| {
        completed(run(
            request(claim, &two_tests, StatisticalMethod::Okamoto, &reference),
            &mut PerInitial { event, measures },
        ))
    };
    let claim_at = |at_most: i64| {
        four_sample_claim(
            ClaimForm::Quantile,
            at_most,
            ratio(1, 2),
            ratio(3, 5),
            ratio(2, 5),
        )
    };

    // `quantile 1/2 of M <= 3`: test 0 measures 2 and holds, test 1 is
    // censored and fails, so the censored test is least favourable.
    let claim = claim_at(3);
    let (event, _) = reduce_quantile(ratio(1, 2), QuantileComparison::AtMost, int(3));
    let verdict = verdict_of(&claim, event, [Some(2), None]);
    assert_eq!(
        verdict.tests[0].quantile,
        Some(MeasureValue::Value(ratio(2, 1)))
    );
    assert_eq!(verdict.tests[1].decision, Decision::Rejected);
    assert_eq!(
        verdict.quantile,
        Some(MeasureValue::Censored { horizon: None })
    );

    // `quantile 1/2 of M <= 1`: test 0 measures 2 and fails, test 1 measures
    // 0 and holds, so test 0 is least favourable and its value is carried.
    let claim = claim_at(1);
    let (event, _) = reduce_quantile(ratio(1, 2), QuantileComparison::AtMost, int(1));
    let verdict = verdict_of(&claim, event, [Some(2), Some(0)]);
    assert_eq!(verdict.tests[0].decision, Decision::Rejected);
    assert_eq!(verdict.quantile, Some(MeasureValue::Value(ratio(2, 1))));

    // A probability-bound claim carries no quantile.
    let probability = four_sample_claim(
        ClaimForm::Probability,
        3,
        ratio(1, 2),
        ratio(3, 5),
        ratio(2, 5),
    );
    let verdict = completed(run(
        request(
            &probability,
            &two_tests,
            StatisticalMethod::Okamoto,
            &reference,
        ),
        &mut fixed(Ok(Sample::Event(true))),
    ));
    assert_eq!(verdict.quantile, None);
}

/// A stub for `m = 2` tests of a `>= 3` quantile claim: test `j` draws a
/// measure below 3 on its first `below[j]` samples and 4 after, so its
/// estimate of `Pr(M < 3 | activated)` is `below[j] / N`.
struct BelowThree {
    event: MeasureEvent,
    below: [u64; 2],
}

impl ClaimSampler for BelowThree {
    type Walk = UndefinedWalk;

    fn read(&mut self, _test: &TestSubject, _seed: u64, trace: u64) -> Result<Sample, SampleHalt> {
        let (index, test) = (trace / 2, usize::try_from(trace % 2).unwrap_or(0));
        let value = MeasureValue::Value(ratio(if index < self.below[test] { 2 } else { 4 }, 1));
        Ok(Sample::Measured {
            holds: self.event.holds(&value),
            value,
        })
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> UndefinedWalk {
        UndefinedWalk
    }
}

/// FR-192-AC-6: for `quantile 1/2 of (M) >= 3` over two tests whose
/// estimates of `Pr(M < 3 | activated)` are `2/5` and `9/20`, the verdict's
/// `estimate` is `9/20`.
#[trace("TC-627", "FR-192-AC-6")]
#[test]
fn an_at_least_quantile_claims_estimate_is_its_strict_probability() {
    let (event, _) = reduce_quantile(ratio(1, 2), QuantileComparison::AtLeast, int(3));
    // `m = 2`: `α' = 21/100`, `ι = 1/5` give `N = ⌈ln(100/21) / (2/25)⌉ = 20`.
    let confidence =
        StatisticalConfidence::new(ratio(21, 50), ratio(21, 50), ratio(1, 5)).expect("confidence");
    let claim =
        StatisticalClaim::quantile(ratio(1, 2), QuantileComparison::AtLeast, int(3), confidence)
            .expect("claim");
    let tests = [
        TestSubject {
            initial: 0,
            binding: None,
            reference: None,
        },
        TestSubject {
            initial: 1,
            binding: None,
            reference: None,
        },
    ];
    let reference = sampler_ref();
    let verdict = completed(run(
        request(&claim, &tests, StatisticalMethod::Okamoto, &reference),
        &mut BelowThree {
            event,
            below: [8, 9],
        },
    ));
    assert_eq!(verdict.tests[0].estimate, Some(ratio(2, 5)));
    assert_eq!(verdict.tests[1].estimate, Some(ratio(9, 20)));
    assert_eq!(verdict.estimate, Some(ratio(9, 20)));
}

/// FR-192-AC-6: the verdict copies the least favourable test's `quantile`;
/// when that test has no estimate (and so no quantile) the verdict carries
/// none, even beside a test that has one.
#[trace("TC-627", "FR-192-AC-6")]
#[test]
fn a_least_favourable_test_without_an_estimate_gives_no_quantile() {
    let (_, bound) = reduce_quantile(ratio(1, 2), QuantileComparison::AtMost, int(3));
    let mut with_quantile = finished(0, Decision::Accepted, Some(ratio(3, 5)));
    with_quantile.quantile = Some(MeasureValue::Value(ratio(2, 1)));
    let without = finished(1, Decision::Accepted, None);
    let tests = [with_quantile, without];
    let chosen = least_favourable(&tests, bound.comparison).expect("a test");
    assert_eq!(chosen.index, 1);
    assert_eq!(chosen.quantile, None);
}

/// A tally of `values` and `censored` censored measures.
fn tally_of(values: &[i64], censored: u64) -> Tally {
    let mut tally = Tally::new();
    for value in values {
        tally.measured(&MeasureValue::Value(ratio(*value, 1)));
    }
    for _ in 0..censored {
        tally.measured(&MeasureValue::Censored { horizon: None });
    }
    tally
}

/// FR-192 "estimate": the nearest-rank quantile is the `⌈q · n⌉`-th
/// smallest of the `n` counted measures. An exact-integer rank takes that
/// value and not the next (`q = 1/2`, `n = 4`: the 2nd), a fractional rank
/// rounds up, a rank past the finite values lands among the censored
/// samples, which count in `n` and exceed every value, and no sample gives
/// none.
#[trace("TC-624")]
#[test]
fn the_quantile_is_the_nearest_rank_with_censored_samples_last() {
    let half = ratio(1, 2);
    let value = |v: i64| Some(MeasureValue::Value(ratio(v, 1)));
    // Unsorted input; the 2nd smallest of 4 is 2, not the 3rd.
    assert_eq!(tally_of(&[3, 1, 4, 2], 0).quantile(&half), value(2));
    // Repeated values: ⌈0.95 · 20⌉ = 19th smallest.
    let mut twenty = vec![1; 18];
    twenty.extend([5, 9]);
    assert_eq!(tally_of(&twenty, 0).quantile(&ratio(19, 20)), value(5));
    // ⌈0.3 · 4⌉ = 2 rounds the rank 1.2 up.
    assert_eq!(tally_of(&[1, 2, 3, 4], 0).quantile(&ratio(3, 10)), value(2));
    // Two finite and two censored: rank 2 is finite, rank 3 is censored.
    assert_eq!(tally_of(&[1, 2], 2).quantile(&half), value(2));
    assert_eq!(
        tally_of(&[1, 2], 2).quantile(&ratio(3, 4)),
        Some(MeasureValue::Censored { horizon: None })
    );
    assert_eq!(
        tally_of(&[], 3).quantile(&half),
        Some(MeasureValue::Censored { horizon: None })
    );
    assert_eq!(tally_of(&[], 0).quantile(&half), None);
}

/// A quantile claim is built only through `StatisticalClaim::quantile`, which
/// takes its written level: `new` refuses the quantile form with exactly
/// `QuantileWithoutLevel`, whatever bound it is given, so no quantile claim
/// reaches a verdict without the level it writes.
#[test]
fn a_quantile_claim_is_refused_without_its_written_level() {
    let reduced = ClaimBound {
        comparison: Comparison::AtLeast,
        threshold: ratio(19, 20),
    };
    assert_eq!(
        StatisticalClaim::new(ClaimForm::Quantile, reduced, confidence(ratio(1, 100))),
        Err(ClaimRefusal::QuantileWithoutLevel)
    );
    let (_, strict) = reduce_quantile(ratio(1, 2), QuantileComparison::AtLeast, int(3));
    assert_eq!(
        StatisticalClaim::new(ClaimForm::Quantile, strict, confidence(ratio(1, 10))),
        Err(ClaimRefusal::QuantileWithoutLevel)
    );
}

/// FSpec FR-420 "Delay-weighted cycles": under a timed claim a cycle of total
/// delay 0 stays out of the weighted tally, so it counts toward neither
/// `min_cycles` nor the half-width, and the estimate reads the unweighted
/// cycles only until the first positive-delay cycle closes.
#[ix_trace_rs::trace("FSpec-TC-374", "FSpec-FR-420-AC-11")]
#[test]
fn zero_delay_cycles_stay_out_of_the_weighted_tally() {
    let mut run = Run::new();
    for _ in 0..3 {
        run.position(true, &int(0));
        run.position(false, &int(0));
        run.close(true);
    }
    assert_eq!(run.cycles.count(), 0);
    assert_eq!(run.counted(true).count(), 3);
    assert_eq!(
        run.estimate(true),
        Some(quotient(&int(1), &int(2)).unwrap())
    );
    run.position(true, &int(2));
    run.position(false, &int(2));
    run.close(true);
    assert_eq!(run.cycles.count(), 1);
    assert_eq!(run.counted(true).count(), 1);
    assert_eq!(
        run.estimate(true),
        Some(quotient(&int(1), &int(2)).unwrap())
    );
    let mut untimed = Run::new();
    untimed.position(true, &int(0));
    untimed.close(false);
    assert_eq!(untimed.cycles.count(), 1);
}
