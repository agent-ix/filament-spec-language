// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer views of the original source and admitted refinement members.

use filament_checked::model::refinement::CheckedHistoryRow;
use filament_checked::model::refinement::CheckedStepTarget;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_replay_base::refinement::read::vocabulary::{
    FieldMapping, MappingExpression, MappingTarget, ObjectMapping, PopulationMapping,
    RefinementRead, StepMapping,
};
use fsl_replay_base::refinement::read::vocabulary::{
    ObjectMappingView, RefinementMemberView, StepMappingView,
};
use fsl_semantics::check::{AbstractSide, AbstractStepClass, RefinementFairness};
use ix_trace_rs::implements;

#[implements("FR-630-AC-1")]
/// Return source occurrence roles and ordinals for the refinement's simulated steps.
pub fn step_simulation_occurrences(
    refinement: &dyn RefinementRead,
) -> Box<dyn Iterator<Item = (&str, u64)> + '_> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => {
            Box::new(owner.facts().step_simulations().iter().map(|entry| {
                let origin = entry.occurrence().origin();
                (origin.role().as_str(), origin.ordinal())
            }))
        }
        RefinementMemberView::Package(owner) => {
            Box::new(owner.occurrences.iter().filter_map(|row| {
                (row.role == filament_contract_model::CheckedOccurrenceRole::Generated)
                    .then_some(("generated", row.ordinal))
            }))
        }
    }
}

pub(crate) fn refinement_history(refinement: &dyn RefinementRead) -> &[CheckedHistoryRow] {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => owner.history(),
        RefinementMemberView::Package(_) => &[],
    }
}

#[implements("FR-630-AC-13")]
/// Return the refinement's selected abstract side for either source or checked-package evidence.
pub fn abstract_side(refinement: &dyn RefinementRead) -> &AbstractSide {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => owner.facts().abstract_side(),
        RefinementMemberView::Package(owner) => &owner.abstract_side,
    }
}

#[implements("FR-630-AC-13")]
/// Iterate the authored internal-step names in source order.
pub fn abstract_internal_names(
    refinement: &dyn RefinementRead,
) -> Box<dyn Iterator<Item = &str> + '_> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => Box::new(
            owner
                .abstract_internal()
                .iter()
                .map(AbstractStepClass::spelling),
        ),
        RefinementMemberView::Package(owner) => {
            Box::new(owner.internal_classes.iter().map(AsRef::as_ref))
        }
    }
}

pub(crate) fn concrete_protocol(
    refinement: &dyn RefinementRead,
) -> Option<&filament_exact::NodeKey> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => owner.concrete_protocol(),
        RefinementMemberView::Package(owner) => owner.concrete_protocol.as_ref(),
    }
}

pub(crate) fn population_mappings(
    refinement: &dyn RefinementRead,
) -> Box<dyn Iterator<Item = &dyn PopulationMapping> + '_> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => Box::new(
            owner
                .refinement()
                .populations()
                .iter()
                .map(|row| row as &dyn PopulationMapping),
        ),
        RefinementMemberView::Package(owner) => Box::new(
            owner
                .populations
                .iter()
                .map(|row| row as &dyn PopulationMapping),
        ),
    }
}

/// Iterate the checked object-mapping rows of the refinement.
pub fn object_mappings(
    refinement: &dyn RefinementRead,
) -> Box<dyn Iterator<Item = &dyn ObjectMapping> + '_> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => Box::new(
            owner
                .refinement()
                .objects()
                .iter()
                .map(|row| row as &dyn ObjectMapping),
        ),
        RefinementMemberView::Package(owner) => {
            Box::new(owner.objects.iter().map(|row| row as &dyn ObjectMapping))
        }
    }
}

/// Iterate the checked step-mapping rows of the refinement.
pub fn step_mappings(
    refinement: &dyn RefinementRead,
) -> Box<dyn Iterator<Item = &dyn StepMapping> + '_> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => Box::new(
            owner
                .refinement()
                .steps()
                .iter()
                .map(|row| row as &dyn StepMapping),
        ),
        RefinementMemberView::Package(owner) => {
            Box::new(owner.steps.iter().map(|row| row as &dyn StepMapping))
        }
    }
}

/// Iterate authored operation-fairness constraints on the concrete side.
#[implements("FR-137-AC-1")]
pub fn concrete_operation_fairness(
    refinement: &dyn RefinementRead,
) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => Box::new(
            owner
                .facts()
                .concrete_fairness()
                .iter()
                .filter_map(|member| match member {
                    RefinementFairness::Authored(constraint) => Some(constraint),
                    RefinementFairness::Scheduler(_) => None,
                }),
        ),
        RefinementMemberView::Package(owner) => Box::new(owner.concrete_fairness.iter()),
    }
}

/// Iterate authored operation-fairness constraints on the abstract side.
#[implements("FR-137-AC-1")]
pub fn abstract_operation_fairness(
    refinement: &dyn RefinementRead,
) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => Box::new(
            owner
                .facts()
                .abstract_fairness()
                .iter()
                .filter_map(|member| match member {
                    RefinementFairness::Authored(constraint) => Some(constraint),
                    RefinementFairness::Scheduler(_) => None,
                }),
        ),
        RefinementMemberView::Package(owner) => Box::new(owner.abstract_fairness.iter()),
    }
}

pub(super) fn field_mappings(
    object: &dyn ObjectMapping,
) -> Box<dyn Iterator<Item = &dyn FieldMapping> + '_> {
    match object.member_view() {
        ObjectMappingView::Source(owner) => {
            Box::new(owner.fields().iter().map(|row| row as &dyn FieldMapping))
        }
        ObjectMappingView::Package(owner) => {
            Box::new(owner.fields.iter().map(|row| row as &dyn FieldMapping))
        }
    }
}

#[implements("FR-940-AC-54")]
pub(super) fn step_target(row: &dyn StepMapping) -> MappingTarget<'_> {
    match row.member_view() {
        StepMappingView::Source(owner) => match &owner.target() {
            CheckedStepTarget::Abstract {
                operation,
                target_type,
                receiver,
                arguments,
                binds_result,
            } => MappingTarget::Abstract {
                operation,
                target_type: Some(target_type),
                receiver: receiver.as_ref(),
                arguments: arguments
                    .iter()
                    .map(|row| row.as_ref().map(|row| row as &dyn MappingExpression))
                    .collect(),
                binds_result: *binds_result,
            },
            CheckedStepTarget::Node {
                protocol,
                node,
                arguments,
            } => MappingTarget::Node {
                protocol,
                node,
                arguments: arguments
                    .iter()
                    .map(|row| row.as_ref().map(|row| row as &dyn MappingExpression))
                    .collect(),
            },
            CheckedStepTarget::Stutter => MappingTarget::Stutter,
            CheckedStepTarget::Any => MappingTarget::Any,
        },
        StepMappingView::Package(owner) => match &owner.target {
            fsl_replay_base::refinement::package::vocabulary::Target::Operation(operation) => {
                MappingTarget::Abstract {
                    operation: &operation.key,
                    target_type: Some(&operation.target_type),
                    receiver: &operation.receiver,
                    arguments: operation
                        .arguments
                        .iter()
                        .map(|row| row.as_ref().map(|row| row as &dyn MappingExpression))
                        .collect(),
                    binds_result: operation.binds_result,
                }
            }
            fsl_replay_base::refinement::package::vocabulary::Target::Stutter => {
                MappingTarget::Stutter
            }
            fsl_replay_base::refinement::package::vocabulary::Target::Any => MappingTarget::Any,
            fsl_replay_base::refinement::package::vocabulary::Target::ProtocolNode {
                protocol,
                node,
                arguments,
            } => MappingTarget::Node {
                protocol,
                node,
                arguments: arguments
                    .iter()
                    .map(|argument| {
                        argument
                            .as_ref()
                            .map(|argument| argument as &dyn MappingExpression)
                    })
                    .collect(),
            },
        },
    }
}
