// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 §2: the layer-6 decisions of a refinement between two state
//! models. [`map_state`] (FR-140) is the one function that computes the
//! abstract state a concrete state stands for; [`check_initial`] and
//! [`check_step`] (FR-141) decide each initial state and step with it. The
//! product, the step check and replay all call these, so a verdict and its
//! replay never disagree about what the abstract model saw.

use filament_exact::NodeKey;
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
    let mut occurrences: Vec<_> = refinement
        .step_simulation_occurrences()
        .filter_map(|(role, ordinal)| {
            (role == "generated").then(|| {
                fsl_foundation::source::provenance::OccurrenceKey::new(
                    owner.clone(),
                    filament_exact::Origin::new(filament_exact::Role::new("generated"), ordinal),
                )
            })
        })
        .collect();
    occurrences.sort_by_key(|occurrence| occurrence.origin().ordinal());
    occurrences
}

pub(crate) use step::stop_verdict;
