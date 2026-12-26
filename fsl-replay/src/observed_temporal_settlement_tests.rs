// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original observed-temporal settlement and wire retention oracle.
use crate::observed_temporal_fixture::{
    observed_replay_request, replay_observed, rewrite_observed_payload, ObservedReplayExpectation,
};
use crate::temporal_input_fixture::Unit;
use filament_semantic_value::catalog::Category;
use fsl_replay_settle::result::wire::replay::replay_result_function_json;
use ix_trace_rs::trace;
#[trace("TC-847", "FR-331-AC-8")]
#[test]
fn observed_temporal_replay_retains_short_incomplete_and_mismatched_values() {
    let cause =
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero);
    let mut wrong_cause = observed_replay_request(
        "Undefined",
        Unit::Undefined,
        &[0, 1, 2],
        None,
        2,
        ObservedReplayExpectation::Undefined {
            cause: cause.clone(),
            atom_index: None,
        },
    );
    wrong_cause = rewrite_observed_payload(wrong_cause, |payload| {
        let crate::ObservedTemporalKind::UndefinedEvaluation { cause, .. } = &mut payload.kind
        else {
            unreachable!("the packet describes an undefined evaluation");
        };
        *cause = fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::NoneValue);
    });
    let replay = replay_observed(wrong_cause, crate::ReplayLimits::default())
        .expect("the mismatched undefined packet is admissible");
    let crate::ReplayResult::ObservedTemporal(replayed) = &replay else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert!(matches!(
        replayed.outcome(),
        fsl_eval::temporal::TemporalOutcome::Undefined(undefined)
            if undefined.at.index() == 2 && undefined.cause == cause
    ));
    let parity = replayed.parity().expect("the cause mismatch has parity");
    let crate::ObservedTemporalKind::UndefinedEvaluation {
        locus: fsl_eval::temporal::ObservedLocus::Atom(expected_locus),
        ..
    } = parity.expected()
    else {
        panic!("the packet's undefined-evaluation expectation is retained");
    };
    let expected_locus = expected_locus.index();
    assert_eq!(
        Some(expected_locus),
        replayed.undefined_locus().map(|locus| locus.index())
    );
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(
        crate::test_support::fixture_bounds(),
        crate::test_support::fixture_storage(),
    );
    let row = replay_result_function_json(&replay, None, &wire_limits)
        .expect("the undefined-evaluation parity row serializes");
    let row: serde_json::Value = serde_json::from_str(&row).expect("the result row is JSON");
    assert_eq!(
        row,
        serde_json::json!({
            "arm": "observed-temporal",
            "settlement": "inconclusive",
            "category": "violation",
            "position": "2",
            "outcome": {"kind": "undefined", "position": 2, "reason": "division-by-zero"},
            "undefined_locus": replayed.undefined_locus().map(|locus| locus.index()),
            "parity": {
                "expected": {
                    "kind": "undefined-evaluation",
                    "locus": {"formula_node": expected_locus},
                    "cause": "none-value",
                },
                "expected_position": "2",
                "actual_locus": replayed.undefined_locus().map(|locus| locus.index()),
            },
        }),
        "undefined-evaluation parity row"
    );
    let insufficient = fsl_eval::temporal::TemporalOutcome::InsufficientData(
        fsl_eval::temporal::InsufficientDataEvaluation {
            at: fsl_eval::temporal::TemporalPosition::new(0),
            atom: filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                replayed
                    .undefined_locus()
                    .expect("the replay records its checked atom")
                    .index(),
            ),
            data: fsl_eval::temporal::InsufficientData {
                count: 1,
                min_count: 2,
            },
        },
    );
    let settled = crate::ObservedTemporalResult::settle(
        crate::ObservedTemporalKind::Formula,
        fsl_eval::temporal::TemporalPosition::new(0),
        insufficient,
        None,
    );
    assert_eq!(
        settled.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    let fsl_eval::temporal::TemporalOutcome::InsufficientData(actual) = settled.outcome() else {
        panic!("the original insufficient-data outcome is retained");
    };
    assert_eq!(actual.at.index(), 0);
    assert_eq!(
        actual.atom.index(),
        replayed.undefined_locus().unwrap().index()
    );
    assert_eq!(actual.data.count, 1);
    assert_eq!(actual.data.min_count, 2);

    let wrong_locus = observed_replay_request(
        "Undefined",
        Unit::Undefined,
        &[0, 1, 2],
        None,
        2,
        ObservedReplayExpectation::Undefined {
            cause: cause.clone(),
            atom_index: Some(0),
        },
    );
    let replayed = replay_observed(wrong_locus, crate::ReplayLimits::default())
        .expect("the mismatched-locus packet is admissible");
    let crate::ReplayResult::ObservedTemporal(replayed) = replayed else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert!(replayed.undefined_locus().is_some());

    let mut limited = observed_replay_request(
        "Undefined",
        Unit::Undefined,
        &[-i64::from(u32::MAX), 1, 2],
        None,
        0,
        ObservedReplayExpectation::Formula,
    );
    // Package reading and every observed value fit 32 bits. At the first
    // position, temporal_mod_undefined computes 2 + u32::MAX, which needs 33.
    limited.value_limits.integer_bits = 32;
    let replayed = replay_observed(limited, crate::ReplayLimits::default())
        .expect("the limited temporal packet is admissible");
    let crate::ReplayResult::ObservedTemporal(replayed) = replayed else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert!(matches!(
        replayed.outcome(),
        fsl_eval::temporal::TemporalOutcome::Incomplete(_)
    ));
    assert_eq!(replayed.category(), Category::Incomplete);
    let stop = replayed.stop().expect("the stop is retained");
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::ValueLimit
    );
    assert_eq!(stop.setting, Some("value.integer_bits"));
}
