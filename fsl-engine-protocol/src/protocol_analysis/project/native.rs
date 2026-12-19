// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete native delegates for checked protocol projection (FR-570).

use super::{ProjectionMergeControls, ProjectionOperations, ProjectionRoleEvents};
use crate::protocol_analysis::{
    replay_projection_counterexample, Action, AssessedRoot, AssessedRootDraft, BranchMerge,
    ChoiceBasis, DecisionKind, GlobalEvent, GlobalEventKind, GlobalStructure, MissingMember,
    ProjectionCounterexample, RunBudget, RunLimit, WalkDisagreement,
};
use filament_contract_model::{CheckedNodeId, CheckedPackage as IrCheckedPackage};
use filament_exact::{Cancel, CancelCause};
use fsl_package::protocol_view::PortRef;
use fsl_replay_base::proof_result::protocol_key::ProtocolPremises;
use fsl_replay_base::protocol_analysis::vocabulary::PremiseRefusal;
use fsl_replay_base::result::SeparatingWitnessRecord;
use fsl_replay_base::spine::protocol_structure::vocabulary::StructureError;
use ix_trace_rs::implements;

use super::{ProjectionOutcome, ProjectionRefusal, ProjectionRequest};

/// Project the protocol onto a role (FR-570).
///
/// # Errors
///
/// [`ProjectionRefusal`] for a request the engine refuses at admission or if
/// the caller cancels while the run is charging its work budget.
#[implements("FR-276-AC-7")]
pub fn project(
    package: &IrCheckedPackage,
    request: ProjectionRequest,
    premises: Result<ProtocolPremises, PremiseRefusal>,
    cancel: &Cancel,
) -> Result<ProjectionOutcome, ProjectionRefusal> {
    super::project_accounted(
        package,
        request,
        premises,
        cancel,
        &mut |_| {},
        &NativeProjectionOperations,
    )
}

pub(super) struct NativeProjectionOperations;

struct RoleEvents<'borrow, 'structure>(&'borrow mut Vec<&'structure GlobalEvent>);

impl ProjectionRoleEvents for RoleEvents<'_, '_> {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn event(&self, index: usize) -> Option<(&PortRef, &GlobalEventKind)> {
        self.0.get(index).map(|event| (&event.at, &event.kind))
    }

    fn sort_by(&mut self, compare: &mut dyn FnMut(&PortRef, &PortRef) -> std::cmp::Ordering) {
        self.0.sort_by(|left, right| compare(&left.at, &right.at));
    }
}

impl ProjectionOperations for NativeProjectionOperations {
    type Root = AssessedRoot;
    type Structure = GlobalStructure;

    fn assessed_root(&self, draft: Option<AssessedRootDraft>) -> Result<Self::Root, MissingMember> {
        AssessedRoot::new(draft)
    }

    fn record(
        &self,
        root: &Self::Root,
        deciding: &CheckedNodeId,
        position: usize,
    ) -> Result<SeparatingWitnessRecord, MissingMember> {
        root.record(deciding, position)
    }

    fn build_structure(
        &self,
        package: &IrCheckedPackage,
        protocol: &CheckedNodeId,
        budget: RunBudget,
        cancel: &Cancel,
    ) -> Result<Self::Structure, StructureError> {
        GlobalStructure::from_package_with_cancel(package, protocol, budget, cancel)
    }

    fn events<'s>(
        &self,
        structure: &'s Self::Structure,
    ) -> impl ExactSizeIterator<Item = (&'s PortRef, &'s GlobalEventKind)> + 's {
        structure
            .events()
            .iter()
            .map(|event| (&event.at, &event.kind))
    }

    fn depth(&self, structure: &Self::Structure, at: &PortRef) -> Option<u64> {
        structure.depth(at)
    }

    fn is_cut(&self, structure: &Self::Structure, max_depth: u64) -> bool {
        structure.is_cut(max_depth)
    }

    fn transition_count(&self, structure: &Self::Structure) -> u64 {
        structure.transition_count()
    }

    fn action_of(
        &self,
        structure: &Self::Structure,
        at: &PortRef,
        role: &CheckedNodeId,
    ) -> Option<Action> {
        structure.action_of(at, role)
    }

    fn precedes(&self, structure: &Self::Structure, first: &PortRef, second: &PortRef) -> bool {
        structure.precedes(first, second)
    }

    fn decision_point<'s>(
        &self,
        structure: &'s Self::Structure,
        at: &PortRef,
    ) -> Option<(DecisionKind, Option<&'s CheckedNodeId>, Vec<CheckedNodeId>)> {
        structure
            .decision_point(at)
            .map(|point| (point.kind, point.owner, point.cases))
    }

    fn classify(
        &self,
        structure: &Self::Structure,
        role: &CheckedNodeId,
        choice: &PortRef,
    ) -> Option<ChoiceBasis> {
        structure.classify(role, choice)
    }

    #[implements("FR-276-AC-7")]
    fn merge_with_cancel(
        &self,
        structure: &Self::Structure,
        role: &CheckedNodeId,
        event_index: usize,
        cases: [&CheckedNodeId; 2],
        controls: ProjectionMergeControls<'_>,
    ) -> Result<Option<BranchMerge>, CancelCause> {
        let ProjectionMergeControls {
            max_depth,
            calls,
            cancel,
        } = controls;
        let Some(event) = structure.events().get(event_index) else {
            return Ok(None);
        };
        structure
            .merge_with_cancel(role, event, cases, max_depth, calls, cancel)
            .map(Some)
    }

    fn shortest_path(
        &self,
        structure: &Self::Structure,
        from: &PortRef,
        to: &PortRef,
    ) -> Option<Vec<PortRef>> {
        structure.shortest_path(from, to)
    }

    fn with_role_events<R>(
        &self,
        structure: &Self::Structure,
        role: &CheckedNodeId,
        use_events: impl FnOnce(&mut dyn ProjectionRoleEvents) -> R,
    ) -> R {
        let mut kept = structure.role_events(role);
        use_events(&mut RoleEvents(&mut kept))
    }

    fn induced_cover(
        &self,
        structure: &Self::Structure,
        kept: &[&PortRef],
        max_transitions: u64,
    ) -> Result<Vec<(usize, usize)>, RunLimit> {
        structure.induced_cover(kept, max_transitions)
    }

    fn replay_projection_counterexample(
        &self,
        structure: &Self::Structure,
        counterexample: &ProjectionCounterexample,
        max_depth: u64,
        controls: Option<(RunBudget, ProjectionMergeControls<'_>)>,
    ) -> Result<Result<(), WalkDisagreement>, StructureError> {
        match controls {
            Some((budget, controls)) => crate::protocol_analysis::replay_projection_controlled(
                structure,
                counterexample,
                budget,
                controls,
            ),
            None => Ok(replay_projection_counterexample(
                structure,
                counterexample,
                max_depth,
            )),
        }
    }
}
