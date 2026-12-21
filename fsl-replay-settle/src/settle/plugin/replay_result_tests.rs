// SPDX-License-Identifier: AGPL-3.0-or-later
//! The private result fold cannot be used as a public native issuer.

use super::record_plugin_replay;
use filament_semantic_value::catalog::{Category, InternalFault};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
use fsl_replay_base::result::{
    EvaluatedValue, InputArmResult, InputSettlement, ReplayResult, ReplayResultVerdict,
    WitnessArmResult, WitnessCheck,
};
use fsl_replay_engine::execute::ReplayRefusal;
use ix_trace_rs::trace;

fn input_replay(replayed: Category, value: Option<EvaluatedValue>) -> ReplayResult {
    ReplayResult::Input(InputArmResult::settle(
        ReplayResultVerdict::from_category(Category::Violation),
        ReplayResultVerdict::from_category(replayed),
        replayed,
        value,
        WitnessCheck::Agrees(None),
        Vec::new(),
    ))
}

#[trace("TC-773", "FR-289-AC-4", "FR-289-AC-5", "FR-289-AC-6", "FR-289-AC-7")]
#[test]
fn plugin_counterexample_settles_by_its_replay() {
    let plugin = || BackendId::new("acme-prover");
    let index = RequestIndex::new(3);
    let reproduced = Ok(input_replay(
        Category::Violation,
        Some(EvaluatedValue::Boolean(false)),
    ));
    let record = record_plugin_replay(index, plugin(), reproduced)
        .expect("a reproduced counterexample settles a terminal record");
    assert!(matches!(record.value(), TerminalValue::Refuted));
    assert_eq!(record.backend(), Some(&plugin()));
    let Some(ReplayResult::Input(actual)) = record.replay_result() else {
        panic!("the reproduced input arm must be retained");
    };
    assert_eq!(
        actual.settlement(),
        InputSettlement::ReproducedWithoutWitness
    );
    assert_eq!(actual.category(), Category::Violation);
    assert_eq!(actual.value(), Some(EvaluatedValue::Boolean(false)));
    assert!(actual.disagreement().is_none());
    assert!(actual.resolved_regions().is_empty());
    assert!(actual.function_parameter_paths().is_empty());

    for replayed in [
        input_replay(Category::Success, Some(EvaluatedValue::Boolean(true))),
        input_replay(Category::Violation, None),
    ] {
        let record = record_plugin_replay(index, plugin(), Ok(replayed))
            .expect("a replay disagreement settles a terminal record");
        assert!(matches!(
            record.value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
        ));
        assert_eq!(record.value().category(), Category::Inconclusive);
        assert!(record.replay_result().is_none());
    }

    let refusal = ReplayRefusal::Fault(InternalFault::new("plugin-arm", "replay"));
    let record = record_plugin_replay(index, plugin(), Err(refusal))
        .expect("an internal replay fault settles a failed record");
    assert!(matches!(record.value(), TerminalValue::Failed));

    let witness = ReplayResult::Witness(WitnessArmResult::settle_range_violation(None, Vec::new()));
    let record = record_plugin_replay(index, plugin(), Ok(witness))
        .expect("a witness replay settles a failed record");
    assert!(matches!(record.value(), TerminalValue::Failed));
}

#[trace("TC-773", "FR-289-AC-6")]
#[test]
fn plugin_counterexample_refusal_matches_the_replay_refusal_conversion() {
    let refusal = || {
        ReplayRefusal::OutputAdmission(
            fsl_foundation::budget::OutputAdmissionFailure::ProjectedNodes {
                limit: 0,
                consumed: 0,
                requested: 1,
            },
        )
    };
    let record = record_plugin_replay(
        RequestIndex::new(0),
        BackendId::new("acme-prover"),
        Err(refusal()),
    )
    .expect("output admission refusal settles a replay-refused record");
    let TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(expected)) =
        TerminalValue::from(&refusal())
    else {
        panic!("the non-fault refusal must settle replay-refused");
    };
    assert!(matches!(record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(actual))
            if *actual == expected));
}

#[trace("TC-773", "FR-289-AC-6")]
#[test]
fn plugin_counterexample_returns_the_original_materialization_stop() {
    use filament_exact::{PhysicalStop, Stop};

    let result = record_plugin_replay(
        RequestIndex::new(0),
        BackendId::new("acme-prover"),
        Err(ReplayRefusal::ValueMaterialization(Stop::Physical(
            PhysicalStop::Allocation {
                requested_bytes: 64,
            },
        ))),
    );
    assert!(matches!(
        result,
        Err(ReplayRefusal::ValueMaterialization(Stop::Physical(
            PhysicalStop::Allocation {
                requested_bytes: 64
            }
        )))
    ));
}

#[trace("TC-773", "FR-289-AC-8")]
#[test]
fn reproduced_non_violation_settles_failed() {
    let success = ReplayResultVerdict::from_category(Category::Success);
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    // Matching verdicts cannot refute when the arm's category is success.
    for (proved, replayed) in [(success, success), (violation, violation)] {
        let replay = ReplayResult::Input(InputArmResult::settle(
            proved,
            replayed,
            Category::Success,
            Some(EvaluatedValue::Boolean(true)),
            WitnessCheck::Agrees(None),
            Vec::new(),
        ));
        let record = record_plugin_replay(
            RequestIndex::new(0),
            BackendId::new("acme-prover"),
            Ok(replay),
        )
        .expect("a replayed non-violation settles a failed record");
        assert!(matches!(record.value(), TerminalValue::Failed));
        assert!(record.replay_result().is_none());
    }
}
