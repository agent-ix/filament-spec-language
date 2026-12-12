// SPDX-License-Identifier: AGPL-3.0-or-later
//! Statistical settlement and document integration through the public sampler seam.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use filament_exact::{Cancel, Integer, Rational};
use filament_semantic_value::selection::DefinitionRef;
use fsl_analyze::statistical::{
    check_sampled, reduce_quantile, BehaviourSampler, ClaimBound, Comparison, Drawn,
    QuantileComparison, RegenerationWalk, Sample, SampleHalt, SampledRequest, StatisticalClaim,
    TestSubject, WalkStep, Weight, DEFAULT_MAX_WITNESSES,
};
use fsl_eval::simulation::model::NotMarkov;
use fsl_eval::simulation::{weighted_choice, ChoicePoint};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::statistical::{
    ClaimForm, Coverage, Decision, MeasureValue, StatisticalConfidence, StatisticalLimits,
    StatisticalMethod, StatisticalOutcome, StatisticalVerdict,
};
use fsl_replay::{UndefinedEvaluation, UndefinedLocus, UndefinedSite};
use ix_trace_rs::trace;

#[path = "../../src/test_ids.rs"]
mod test_ids;

fn int(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator))
        .expect("nonzero denominator")
}

include!("../../../fsl-engine-statistical/src/statistical/tests/sampler_fixtures.rs");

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
