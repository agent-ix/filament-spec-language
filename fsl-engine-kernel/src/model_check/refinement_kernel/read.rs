// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer views of the original source and admitted refinement members.

use filament_checked::model::refinement::CheckedStepTarget;
use fsl_replay_base::refinement::read::vocabulary::{
    FieldMapping, MappingExpression, MappingTarget, ObjectMapping, PopulationMapping,
    RefinementRead, StepMapping,
};
use fsl_replay_base::refinement::read::vocabulary::{
    ObjectMappingView, RefinementMemberView, StepMappingView,
};
use fsl_semantics::check::AbstractSide;
use ix_trace_rs::implements;

#[implements("FR-630-AC-13")]
/// Return the refinement's selected abstract side for either source or checked-package evidence.
pub fn abstract_side(refinement: &dyn RefinementRead) -> &AbstractSide {
    match refinement.member_view() {
        RefinementMemberView::Source(owner) => owner.facts().abstract_side(),
        RefinementMemberView::Package(owner) => &owner.abstract_side,
    }
}

/// Return the refinement's optional concrete protocol identity.
pub fn concrete_protocol(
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
/// Return the mapped target described by one refinement step row.
pub fn step_target(row: &dyn StepMapping) -> MappingTarget<'_> {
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
