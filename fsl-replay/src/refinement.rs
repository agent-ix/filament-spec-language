// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol analysis adapters and the public refinement checker surface.
mod protocol_witness;
mod step_view;
pub use protocol_witness::{RefinementWitness, RefinementWitnessError};
pub use step_view::step_view_over;

pub(crate) use fsl_replay_base::refinement::vocabulary;
pub(crate) use fsl_replay_certificate_check::refinement::protocol_system;
pub use fsl_replay_certificate_check::refinement::{
    abstract_class_covers, abstract_class_is_enabled_in, abstract_class_is_taken_along,
    abstract_class_is_taken_by, abstract_classes, abstract_step_arguments,
    candidate_edge_target_ordinal, candidate_stutter_target_ordinal, check_initial,
    check_protocol_initial, check_protocol_initial_with_transition_limit,
    check_protocol_state_relations, check_protocol_step, check_protocol_step_with_transition_limit,
    check_step, check_step_for_model, data, initial_history, loop_segments, map_state,
    open_protocol_systems, open_protocol_systems_with_initial_limit, open_systems,
    open_systems_with_initial_limit, protocol_observation_label, protocol_transition_class,
    read_package_refinement, row_clock_step, step_history,
    with_protocol_systems_with_initial_limit, AbstractClass, AbstractInitial,
    AbstractProtocolBinding, AssumptionIdentity, AssumptionOrigin, AssumptionSelectedMember,
    AssumptionSide, AssumptionTarget, CandidateFairHop, CandidateFairState, CandidateFairStep,
    CandidateLivenessError, CandidateStep, ClaimRef, ConcreteStep, EvalFailure, HiddenSlot,
    HistoryValues, InvariantReading, LivenessHalf, MappedState, MappingFailure, MappingRowRef,
    MappingUndetermined, ObjectKey, ObservationField, ObservationLabel, OpenArgumentRows,
    PackageRefinement, PackageRefinementRefusal, PairedAssumptionPath, PairedAssumptionStep,
    ProtocolAssumptionFairness, ProtocolAssumptionReason, ProtocolAssumptionWitness,
    ProtocolCandidate, ProtocolClassKey, ProtocolPathNode, ProtocolPathRef, ProtocolRelationError,
    ProtocolStateRelation, ProtocolStep, ProtocolStepView, ProtocolSteps, ProtocolSystemsRefusal,
    ProtocolTrace, RefinementFailure, RefinementOutcome, RefinementPosition, RefinementSystems,
    RequiredTemporalFairness, RowClockStep, SafetyOutcome, SafetyUndecided, Segment,
    SourceRefinement, StateIndex, StepArgument, StepRejection, StepResult, StepVerdict,
    StepViewRefusal, SubjectRefusal, Taken, TerminalSuccessDirection, Undetermined,
    UnsteppedConstruct,
};
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use fsl_replay_certificate_check::refinement::{
    abstract_class_decisions, protocol_binder_record_bytes, protocol_bound_replay_retained,
    protocol_initial, protocol_new, protocol_replay_retained, protocol_replay_transitions,
    protocol_state_key, protocol_successors,
};

pub use fsl_replay_certificate_check::certificate::candidate_liveness::{
    candidate_lasso_has_fair_run, candidate_lasso_has_fair_run_with_recurring_edge,
};
#[cfg(feature = "test-support")]
pub use fsl_replay_certificate_check::certificate::refinement_fairness::{
    protocol_assumption_fairness, protocol_environment_fairness,
};
pub use fsl_replay_certificate_check::model_check::refinement_replay::RefinementReplayRequest;
