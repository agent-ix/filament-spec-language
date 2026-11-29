// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 §2: the layer-6 decisions of a refinement between two state
//! models. [`map_state`] (FR-140) is the one function that computes the
//! abstract state a concrete state stands for; [`check_initial`] and
//! [`check_step`] (FR-141) decide each initial state and step with it. The
//! product, the step check and replay all call these, so a verdict and its
//! replay never disagree about what the abstract model saw.

use filament_exact::NodeKey;
use fsl_package::{BarePackage, CheckedNodeId};
use ix_trace_rs::implements;

mod clock_enabled;
mod clock_rows;
mod failure;
mod history;
mod liveness;
mod map;
mod outcome;
mod package;
mod protocol_system;
mod protocol_witness;
mod read;
mod step;
mod step_view;
mod subject;

pub use clock_enabled::{loop_segments, Segment};
pub use clock_rows::{row_clock_step, InvariantReading, RowClockStep};
pub use failure::{
    AssumptionIdentity, AssumptionOrigin, AssumptionSelectedMember, AssumptionSide,
    AssumptionTarget, CandidateStep, ObservationField, ObservationLabel, PairedAssumptionPath,
    PairedAssumptionStep, ProtocolAssumptionReason, ProtocolAssumptionWitness, ProtocolPathNode,
    ProtocolPathRef, ProtocolTrace, RefinementFailure, StepRejection, StepResult, StepVerdict,
    Taken, TerminalSuccessDirection, Undetermined,
};
pub use history::{initial_history, step_history, HistoryValues};
pub use liveness::{
    abstract_classes, candidate_edge_target_ordinal, candidate_lasso_has_fair_run,
    candidate_lasso_has_fair_run_with_recurring_edge, candidate_stutter_target_ordinal,
    AbstractClass, CandidateFairHop, CandidateFairState, CandidateFairStep, CandidateLivenessError,
};
pub use map::{
    map_state, EvalFailure, HiddenSlot, MappedState, MappingFailure, MappingRowRef,
    MappingUndetermined, ObjectKey, StepArgument,
};
pub use outcome::{LivenessHalf, RefinementOutcome, SafetyOutcome, SafetyUndecided};
pub use package::{PackageRefinement, PackageRefinementRefusal};
pub(crate) use protocol_system::ReplayStop;
pub use protocol_system::{
    AbstractProtocolSystem, ProtocolAssumptionFairness, ProtocolCandidate, RequiredTemporalFairness,
};
pub(crate) use step::closure_path_node_bytes;
pub use step::{
    check_initial, check_protocol_initial, check_protocol_initial_with_transition_limit,
    check_protocol_state_relations, check_protocol_step, check_protocol_step_with_transition_limit,
    check_step, check_step_for_model, protocol_observation_label, ConcreteStep,
    ProtocolRelationError, ProtocolStateRelation, RefinementPosition,
};

/// Canonical abstract step class spelling for one admitted protocol
/// transition, used by refinement observation and replay.
pub fn protocol_transition_class(
    system: &protocol_system::AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    step::protocol_class(system, transition)
}
pub use protocol_witness::{RefinementWitness, RefinementWitnessError};
pub use read::{
    FieldMapping, MappingExpression, MappingTarget, ObjectMapping, PopulationMapping,
    RefinementRead, RefinementWorld, StepMapping,
};
pub use step_view::{
    step_view_over, ProtocolStep, ProtocolStepView, ProtocolSteps, StateIndex, StepViewRefusal,
    UnsteppedConstruct,
};
pub use subject::{
    open_protocol_systems, open_protocol_systems_with_initial_limit, open_systems,
    open_systems_with_initial_limit, AbstractInitial, ProtocolSystemsRefusal, RefinementSystems,
    SubjectRefusal,
};

/// The exact generated operation-contract occurrences owned by a refinement,
/// in ordinal order, shared by source and admitted-package selection.
#[implements("FR-940-AC-54")]
pub fn operation_contract_simulation_occurrences(
    owner: &NodeKey,
    refinement: &dyn RefinementRead,
) -> Vec<fsl_foundation::source::provenance::OccurrenceKey> {
    generated_operation_contract_occurrences(
        owner,
        (0..=refinement.steps().count()).filter_map(|ordinal| {
            u64::try_from(ordinal)
                .ok()
                .map(|ordinal| ("generated", ordinal))
        }),
    )
}

/// The admitted occurrence keys selected for one named refinement's
/// operation-contract item. Proof-eligible refinements return their generated
/// simulation occurrences; a typed refinement with no generated occurrences
/// returns its admitted declaration occurrence.
#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
#[implements("FR-940-AC-57")]
pub fn package_operation_contract_simulation_occurrences(
    package: &BarePackage<'_>,
    declaration: &CheckedNodeId,
) -> Option<Vec<fsl_foundation::source::provenance::OccurrenceKey>> {
    let owner = package.node_key(declaration)?;
    let checked_node = package
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == *declaration)?;
    let declaration_ordinal = checked_node
        .occurrences
        .iter()
        .find(|occurrence| {
            occurrence.role == filament_contract_model::CheckedOccurrenceRole::Declaration
        })?
        .ordinal;
    if !matches!(
        package.package().term(declaration),
        Some(filament_contract_model::CheckedTerm::Refinement { .. })
    ) {
        return None;
    }
    let generated: Vec<_> = checked_node
        .occurrences
        .iter()
        .filter(|occurrence| {
            occurrence.role == filament_contract_model::CheckedOccurrenceRole::Generated
        })
        .map(|occurrence| ("generated", occurrence.ordinal))
        .collect();
    if generated.is_empty() {
        return Some(vec![
            fsl_foundation::source::provenance::OccurrenceKey::new(
                owner,
                filament_exact::Origin::new(
                    filament_exact::Role::new("declaration"),
                    declaration_ordinal,
                ),
            ),
        ]);
    }
    let filament_contract_model::CheckedTerm::Refinement { steps, .. } =
        package.package().term(declaration)?
    else {
        return None;
    };
    let expected: Vec<_> = (0..=steps.len())
        .filter_map(|ordinal| {
            u64::try_from(ordinal)
                .ok()
                .map(|ordinal| ("generated", ordinal))
        })
        .collect();
    if generated != expected {
        return None;
    }
    Some(generated_operation_contract_occurrences(&owner, generated))
}

#[implements("FR-940-AC-54")]
fn generated_operation_contract_occurrences<'a>(
    owner: &NodeKey,
    occurrences: impl IntoIterator<Item = (&'a str, u64)>,
) -> Vec<fsl_foundation::source::provenance::OccurrenceKey> {
    let mut generated: Vec<_> = occurrences
        .into_iter()
        .filter(|(role, _)| *role == "generated")
        .map(|(_, ordinal)| {
            fsl_foundation::source::provenance::OccurrenceKey::new(
                owner.clone(),
                filament_exact::Origin::new(filament_exact::Role::new("generated"), ordinal),
            )
        })
        .collect();
    generated.sort_by_key(|occurrence| occurrence.origin().ordinal());
    generated
}

pub(crate) use step::stop_verdict;
