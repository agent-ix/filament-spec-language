// SPDX-License-Identifier: AGPL-3.0-or-later
//! Statistical settlement and document integration through the public sampler seam.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use filament_exact::{Rational, StorageBox};
use filament_semantic_value::selection::DefinitionRef;
use fsl_analyze::statistical::{
    check_sampled, reduce_quantile, BehaviourSampler, ClaimBound, Comparison, Drawn,
    QuantileComparison, RegenerationWalk, Sample, SampleHalt, SampledRequest, StatisticalClaim,
    TestSubject, WalkStep, Weight, DEFAULT_MAX_WITNESSES,
};
use fsl_engine_statistical::statistical::Numbers;
use fsl_eval::simulation::model::NotMarkov;
use fsl_eval::simulation::{weighted_choice, ChoicePoint};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::statistical::{
    BoundComparison, ClaimForm, Coverage, Decision, MeasureValue, StatisticalConfidence,
    StatisticalLimit, StatisticalLimits, StatisticalMethod, StatisticalOutcome, StatisticalStop,
    StatisticalVerdict, TimedSampling, UndecidedCause, VerdictBound,
};
use fsl_replay::{UndefinedEvaluation, UndefinedLocus, UndefinedSite};
use fsl_replay_base::test_support::prelude::{
    fixture_add as add, fixture_integer_value, fixture_rational, FixtureCheckedCopy, FixtureContext,
};
use ix_trace_rs::trace;

#[path = "../../src/test_ids.rs"]
mod test_ids;

fn int(value: i64) -> Rational {
    fixture_rational(value, 1)
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn run_context() -> &'static FixtureContext {
    static RUN: std::sync::OnceLock<FixtureContext> = std::sync::OnceLock::new();
    RUN.get_or_init(FixtureContext::new)
}

fn num() -> Numbers<'static> {
    let fixture = run_context();
    Numbers::under(fixture.bounds(), fixture.storage())
}

fn boxed(value: Rational) -> StorageBox<Rational> {
    num()
        .boxed(value)
        .expect("the fixture rational fits storage")
}

include!("../../../fsl-engine-statistical/src/statistical/tests/sampler_fixtures.rs");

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

fn settle(outcome: StatisticalOutcome) -> fsl_replay::statistical::StatisticalRecord {
    let limits = filament_exact::ValueLimits {
        integer_bits: 64,
        decimal_digits: 64,
        scale_expansion: 64,
        text_input_bytes: 64,
        text_scalars: 64,
        normalized_scalars: 64,
        unit_edges: 64,
        value_occurrences: 64,
    };
    let fixture = FixtureContext::new().with_limits(limits);
    fsl_replay::settle::settle_statistical(
        outcome,
        fsl_replay::statistical::SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits {
                max_candidates: 512,
            },
            meter: fixture.bounds().limits(),
        },
        &fixture.exec(),
    )
    .expect("the statistical fixture settles without a native construction failure")
}

fn measured(record: &fsl_replay::statistical::StatisticalRecord) -> &StatisticalVerdict {
    match record.value().native_value() {
        fsl_replay::TerminalValue::Measured(verdict) => verdict,
        other => panic!("expected a measured record, got {other:?}"),
    }
}

fn item(
    record: &mut fsl_replay::TerminalRecord,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> fsl_replay::OutcomeItem {
    let fixture = run_context();
    fsl_replay::OutcomeItem::from_terminal_using(
        record,
        output_owner,
        &fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage()),
    )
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
            boxed(ratio(95, 100)),
            QuantileComparison::AtMost,
            boxed(int(milliseconds)),
            confidence(ratio(1, 100)),
            &num(),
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
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
    };
    let mut output_admission = fsl_foundation::budget::OutputAdmission::new(output_limits);

    let tests = one_test();
    let sampler = sampler_ref();
    let at = |milliseconds: i64| {
        StatisticalClaim::quantile(
            boxed(ratio(95, 100)),
            QuantileComparison::AtMost,
            boxed(int(milliseconds)),
            confidence(ratio(1, 100)),
            &num(),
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
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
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
        .as_ref()
        .expect("the record keeps the undefined evaluation");
    assert_eq!(
        undefined.evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    let (trace, position) = (undefined.trace, undefined.evaluation.site.position);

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
        format!("test 0, trace {}, position {}", trace, position)
    );
    assert_eq!(json["cause"]["cause"], "division-by-zero");
    let gate =
        fsl_replay::OutcomeDocument::settled(fsl_replay::Operation::Analyze, None, vec![entry]);
    assert_eq!(
        gate.category(),
        filament_semantic_value::catalog::Category::Violation
    );
}

/// FR-191-AC-6: fixed-N results are byte-identical across worker counts,
/// batches merge in trace order, and speculative samples stay out of a
/// max-samples result.
#[trace("FR-191-AC-6")]
#[test]
fn fixed_n_workers_preserve_results_and_merge_in_trace_order() {
    let output_limits = fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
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
        stop: StatisticalStop::Stopped(stop),
        partial,
        ..
    } = &serial_limited
    else {
        panic!("expected the serial Okamoto preflight limit, got {serial_limited:?}");
    };
    assert_eq!(stop.setting, Some(StatisticalLimit::MaxSamples.setting()));
    assert_eq!(stop.bound, Some(1_000));
    assert!(stop
        .needed
        .as_ref()
        .is_some_and(|needed| needed.amount == filament_exact::Needed::Exact(9_210_341)));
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
        stop: StatisticalStop::Stopped(stop),
        partial: serial_partial,
        ..
    } = &serial_limited
    else {
        panic!("expected the serial max-samples stop, got {serial_limited:?}");
    };
    assert_eq!(stop.setting, Some(StatisticalLimit::MaxSamples.setting()));
    assert_eq!(stop.bound, Some(100));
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
        stop: StatisticalStop::Stopped(stop),
        partial: parallel_partial,
        ..
    } = &parallel_limited
    else {
        panic!("expected the parallel max-samples stop, got {parallel_limited:?}");
    };
    assert_eq!(stop.setting, Some(StatisticalLimit::MaxSamples.setting()));
    assert_eq!(stop.bound, Some(100));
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
            boxed(ratio(95, 100)),
            comparison,
            boxed(int(c)),
            confidence(ratio(1, 100)),
            &num(),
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
        let expected = VerdictBound {
            form: verdict.bound.form,
            comparison: verdict.bound.comparison,
            threshold: verdict.bound.threshold.fixture_copy(),
            level: verdict
                .bound
                .level
                .as_ref()
                .map(FixtureCheckedCopy::fixture_copy),
        };
        let record = settle(StatisticalOutcome::Completed(Box::new(verdict)));
        assert_eq!(measured(&record).bound, expected);
    }
}
