// SPDX-License-Identifier: AGPL-3.0-or-later
//! The semantic adapter for native refinement transfer (ADR-043).

use filament_semantic_value::fairness::FairnessConstraint;
use fsl_replay::planner::{read_premise_item, read_result_entry, EntryOrigin, ItemKey};
use fsl_replay::planner::{strength_implies, PlannerValue, StepArm, StepForStep, StepRow};
use fsl_replay::{Certification, ItemLabel};
use fsl_semantics::check::{CheckedRefinement, StepClass, StepTarget};
use ix_trace_rs::implements;
use serde_json::Value;

/// A supplied transfer premise and its selected slot value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SuppliedPremise {
    /// The settled result value used by the transfer planner.
    pub value: fsl_replay::planner::TransferPremiseValue,
    /// Whether the supplied item was checked over stutter closure.
    pub stutter_closure: bool,
}

/// A refusal while admitting a caller supplied transfer premise.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{message}")]
pub struct SuppliedPremiseRefusal {
    /// The member path to report.
    pub member: String,
    /// The FR-272 code.
    pub code: &'static str,
    /// The FR-272 cause.
    pub cause: &'static str,
    /// The reader's diagnostic message.
    pub message: String,
}

/// Read the result value from a settled analyze record.
#[implements("FSpec-FR-1030-AC-3")]
pub fn analyze_record_value(
    value: &Value,
) -> Result<fsl_replay::planner::TransferPremiseValue, ()> {
    let label: ItemLabel = value
        .pointer("/record/result")
        .cloned()
        .and_then(|result| serde_json::from_value(result).ok())
        .ok_or(())?;
    if label != ItemLabel::Proved {
        return Ok(fsl_replay::planner::TransferPremiseValue::Other(label));
    }
    let certification = value
        .pointer("/record/certification")
        .cloned()
        .and_then(|certification| serde_json::from_value(certification).ok())
        .unwrap_or(Certification::Uncertified);
    Ok(fsl_replay::planner::TransferPremiseValue::Proved(
        certification,
    ))
}

/// Admit a supplied transfer premise against its selected result slot.
#[implements("FSpec-FR-1030-AC-3")]
pub fn admit_supplied_premise(
    value: &Value,
    expected_key: &ItemKey,
    expected_wire: &Value,
    pointer: &str,
) -> Result<SuppliedPremise, SuppliedPremiseRefusal> {
    let refused = |member: String, message: &str| SuppliedPremiseRefusal {
        member,
        code: "invalid_runtime_input",
        cause: "invalid-value",
        message: message.to_owned(),
    };
    let request = value.get("request").ok_or_else(|| {
        refused(
            pointer.to_owned(),
            "premise result is missing its request item",
        )
    })?;
    let item = read_premise_item(request).map_err(|fault| SuppliedPremiseRefusal {
        member: format!("{pointer}/request{}", fault.pointer),
        code: fault.cause.code(),
        cause: fault.cause.as_str(),
        message: fault.to_string(),
    })?;
    let stutter_closure = item
        .key
        .temporal
        .as_ref()
        .is_some_and(|temporal| temporal.stutter_closure);
    let slot_key = |mut key: ItemKey| {
        if let Some(temporal) = key.temporal.as_mut() {
            temporal.stutter_closure = false;
        }
        key
    };
    if slot_key(item.key) != slot_key(expected_key.clone()) {
        return Err(refused(
            pointer.to_owned(),
            "premise item identity does not match its slot",
        ));
    }
    if request.pointer("/temporal/subject") != expected_wire.pointer("/temporal/subject") {
        return Err(refused(
            pointer.to_owned(),
            "premise item subject does not match the selected subject",
        ));
    }
    let result = value.get("result").ok_or_else(|| {
        refused(
            pointer.to_owned(),
            "premise result is missing its result entry",
        )
    })?;
    let entry = read_result_entry(result, 0, EntryOrigin::FirstParty)
        .map_err(|fault| SuppliedPremiseRefusal {
            member: format!("{pointer}/result{}", fault.pointer),
            code: fault.cause.code(),
            cause: fault.cause.as_str(),
            message: fault.to_string(),
        })?
        .read_from_bytes();
    Ok(SuppliedPremise {
        value: fsl_replay::planner::TransferPremiseValue::of(entry.record.value()),
        stutter_closure,
    })
}

/// FSpec FR-1030-AC-2: explain the first checked-refinement row that prevents
/// step-for-step correspondence, after accounting for dense time.
#[implements("FR-1030-AC-2")]
pub fn step_for_step_fact(refinement: &CheckedRefinement, dense: bool) -> StepForStep {
    step_for_step_value(refinement.is_step_for_step(dense), dense, || {
        let row = refinement.steps().iter().find(|row| {
            !matches!(&row.class, StepClass::Operation(_))
                || !matches!(&row.target, StepTarget::Abstract { .. })
        })?;
        let operation = row.concrete_operation().map(|(ty, name)| {
            let node = ty.original().node();
            format!(
                "{}::{}::{name}",
                refinement.concrete_model(),
                node.rsplit('/').next().unwrap_or(node)
            )
        });
        let arm = match &row.target {
            StepTarget::Stutter => StepArm::Stutter,
            StepTarget::Any => StepArm::Any,
            StepTarget::Node { .. } => StepArm::Node,
            StepTarget::Abstract { .. } => StepArm::Abstract,
        };
        Some(StepRow { operation, arm })
    })
}

fn step_for_step_value(
    holds: bool,
    dense: bool,
    row: impl FnOnce() -> Option<StepRow>,
) -> StepForStep {
    if holds {
        return StepForStep::Holds;
    }
    if dense {
        return StepForStep::Dense;
    }
    match row() {
        Some(row) => StepForStep::Row(row),
        None => StepForStep::Unexplained,
    }
}

/// Whether the refinement's abstract operation fairness implies `needed`.
pub fn fairness_implies(refinement: &CheckedRefinement, needed: &FairnessConstraint) -> bool {
    refinement.abstract_operation_fairness().any(|supplied| {
        supplied.operation() == needed.operation()
            && strength_implies(
                (supplied.kind(), supplied.granularity()),
                (needed.kind(), needed.granularity()),
            )
    })
}

/// FR-1030-AC-1: a transfer succeeds only when every clause is proved.
#[implements("FR-1030-AC-1")]
pub fn exit_code(mut values: impl Iterator<Item = PlannerValue>) -> u8 {
    if values.all(|value| value == PlannerValue::Proved) {
        0
    } else {
        22
    }
}

#[cfg(test)]
mod tests {
    use fsl_replay::planner::{PlannerValue, StepArm, StepForStep, StepRow};
    use ix_trace_rs::trace;

    use super::{exit_code, step_for_step_value};

    #[trace("TC-2920", "FR-1030-AC-2")]
    #[test]
    fn dense_time_takes_precedence_without_reading_step_rows() {
        assert_eq!(
            step_for_step_value(false, true, || panic!("no row is read")),
            StepForStep::Dense
        );
    }

    #[trace("TC-2920", "FR-1030-AC-2")]
    #[test]
    fn a_failed_fact_names_only_the_first_supplied_row() {
        let row = StepRow {
            operation: Some("Third::Counter::inc".to_owned()),
            arm: StepArm::Any,
        };
        assert_eq!(
            step_for_step_value(false, false, || Some(row.clone())),
            StepForStep::Row(row)
        );
        assert_eq!(
            step_for_step_value(false, false, || None),
            StepForStep::Unexplained
        );
        assert_eq!(
            step_for_step_value(true, false, || panic!("no row is read")),
            StepForStep::Holds
        );
    }

    #[trace("TC-2920", "FR-1030-AC-1")]
    #[test]
    fn transfer_succeeds_only_when_every_value_is_proved() {
        assert_eq!(
            exit_code([PlannerValue::Proved, PlannerValue::Proved].into_iter()),
            0
        );
        assert_eq!(
            exit_code([PlannerValue::Proved, PlannerValue::Incomplete].into_iter()),
            22
        );
    }
}
