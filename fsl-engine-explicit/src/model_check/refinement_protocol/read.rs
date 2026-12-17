// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original internal-step names and authored fairness for explicit refinement.

use filament_semantic_value::fairness::FairnessConstraint;
use fsl_replay_base::refinement::read::vocabulary::{RefinementMemberView, RefinementRead};
use fsl_semantics::check::{AbstractStepClass, RefinementFairness};
use ix_trace_rs::implements;

#[implements("FR-630-AC-13")]
/// Iterate the authored internal-step names in source order.
pub(crate) fn abstract_internal_names(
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

/// Iterate authored operation-fairness constraints on the concrete side.
#[implements("FR-137-AC-1")]
pub(crate) fn concrete_operation_fairness(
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
pub(crate) fn abstract_operation_fairness(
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
