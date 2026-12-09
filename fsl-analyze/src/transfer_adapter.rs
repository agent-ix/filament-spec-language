// SPDX-License-Identifier: AGPL-3.0-or-later
//! The semantic adapter for native refinement transfer (ADR-043).

use filament_semantic_value::fairness::FairnessConstraint;
use fsl_replay::planner::{strength_implies, PlannerValue, StepArm, StepForStep, StepRow};
use fsl_semantics::check::{CheckedRefinement, StepClass, StepTarget};
use ix_trace_rs::implements;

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
