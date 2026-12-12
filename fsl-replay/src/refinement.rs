// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 §2: the layer-6 decisions of a refinement between two state
//! models. The certificate and replay checkers use [`map_state`] (FR-140),
//! [`check_initial`] and [`check_step`] (FR-141) to rederive the abstract
//! states and step decisions. Producer search owns its mapping and step
//! implementation in `fsl-analyze`.

mod clock_enabled;
mod clock_rows;
pub mod data;
pub(crate) mod failure;
mod history;
mod liveness;
pub(crate) mod map;
pub(crate) mod outcome;
pub(crate) mod package;
pub(crate) mod protocol_system;
mod protocol_witness;
pub(crate) mod read;
mod replay_subject;
mod step;
mod step_view;
pub(crate) mod subject;
pub(crate) use fsl_replay_base::refinement::vocabulary;

#[cfg(feature = "test-support")]
pub use self::protocol_system::{
    protocol_assumption_fairness, protocol_binder_record_bytes, protocol_bound_replay_retained,
    protocol_environment_fairness, protocol_initial, protocol_new, protocol_replay_retained,
    protocol_replay_transitions, protocol_state_key, protocol_successors,
};
pub(crate) use clock_enabled::ClockReadError;
pub use clock_enabled::{loop_segments, Segment};
pub use clock_rows::{row_clock_step, InvariantReading, RowClockStep};
// The values the base crate owns keep their `refinement` paths through the root.
pub use crate::proof_result::assumption_witness::{
    AssumptionIdentity, AssumptionOrigin, AssumptionSelectedMember, AssumptionSide,
    AssumptionTarget, PairedAssumptionPath, PairedAssumptionStep, ProtocolAssumptionReason,
    ProtocolAssumptionWitness, ProtocolClassKey,
};
pub use crate::{
    MappingRowRef, ObjectKey, ObservationField, ObservationLabel, RefinementFailure, StepArgument,
    StepRejection, TerminalSuccessDirection,
};
pub use failure::{
    CandidateStep, ProtocolPathNode, ProtocolPathRef, ProtocolTrace, StepResult, StepVerdict,
    Taken, Undetermined,
};
pub use history::{initial_history, step_history, HistoryValues};
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use liveness::abstract_class_decisions;
pub use liveness::{
    abstract_class_covers, abstract_class_is_enabled_in, abstract_class_is_taken_along,
    abstract_class_is_taken_by, abstract_classes, candidate_edge_target_ordinal,
    candidate_lasso_has_fair_run, candidate_lasso_has_fair_run_with_recurring_edge,
    candidate_stutter_target_ordinal, AbstractClass,
};
pub use map::{
    map_state, EvalFailure, HiddenSlot, MappedState, MappingFailure, MappingUndetermined,
};
pub use outcome::{LivenessHalf, RefinementOutcome, SafetyOutcome, SafetyUndecided};
pub use package::{
    read_package_refinement, OpenArgumentRows, PackageRefinement, PackageRefinementRefusal,
};
pub(crate) use protocol_system::ReplayStop;
pub(crate) use step::closure_path_node_bytes;
pub use step::{
    abstract_step_arguments, check_initial, check_protocol_initial,
    check_protocol_initial_with_transition_limit, check_protocol_state_relations,
    check_protocol_step, check_protocol_step_with_transition_limit, check_step,
    check_step_for_model, protocol_observation_label, ConcreteStep, ProtocolRelationError,
    ProtocolStateRelation, RefinementPosition,
};

/// Canonical abstract step class spelling for one admitted protocol
/// transition, used by refinement observation and replay.
pub fn protocol_transition_class(
    system: &protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    step::protocol_class(system, transition)
}
pub use fsl_semantics::source::{ClaimRef, SourceRefinement};
pub use protocol_witness::{RefinementWitness, RefinementWitnessError};
use read::vocabulary::{
    FieldMapping, MappingExpression, MappingTarget, ObjectMapping, PopulationMapping,
    RefinementRead, RefinementWorld, StepMapping,
};
pub use replay_subject::RefinementReplayRequest;
pub(crate) use replay_subject::{
    with_systems as with_replay_systems, with_systems_accounted as with_replay_systems_accounted,
};
pub use step_view::step_view_over;
pub use subject::{
    open_protocol_systems, open_protocol_systems_with_initial_limit, open_systems,
    open_systems_with_initial_limit, with_protocol_systems_with_initial_limit, RefinementSystems,
};
pub use vocabulary::{
    AbstractInitial, AbstractProtocolBinding, CandidateFairHop, CandidateFairState,
    CandidateFairStep, CandidateLivenessError, ProtocolAssumptionFairness, ProtocolCandidate,
    ProtocolStep, ProtocolStepView, ProtocolSteps, ProtocolSystemsRefusal,
    RequiredTemporalFairness, StateIndex, StepViewRefusal, SubjectRefusal, UnsteppedConstruct,
};

pub(crate) use step::stop_verdict;
