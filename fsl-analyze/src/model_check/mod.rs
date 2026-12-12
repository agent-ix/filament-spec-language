// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public facade for the explicit-state engine and its analyzer-side SMT adapter.

use ix_trace_rs::implements;

#[cfg(feature = "test-support")]
pub(crate) use fsl_engine_explicit::model_check::check_protocol_finalizing;
#[cfg(all(test, feature = "test-support"))]
pub(crate) use fsl_engine_explicit::model_check::scripted;
#[cfg(not(feature = "test-support"))]
pub(crate) use fsl_engine_explicit::model_check::ProtocolFinalizer;
pub use fsl_engine_explicit::model_check::{
    admit, alias_provisions, alias_system, check_model, check_model_relation,
    check_model_relation_input, check_protocol, check_protocol_constrained, check_refinement,
    check_single_existential, check_state_graph, closure, generators, instance_groups,
    not_preserving, preserves, retain, retain_reduced, unoffered, AbstractProtocolBinding, Ample,
    Atoms, Choice, ClosureRefusal, ExploredStateGraph, FingerprintBits, FingerprintOptions,
    FingerprintSeed, GraphEdge, GraphExploration, GraphNode, GraphStats, HyperCheckRequest,
    HyperRefusal, InstanceGroup, LivenessRefusal, ModelCheckRefusal, ModelCheckRequest,
    ModelCheckRequestIdentity, ModelRelationCheckRequest, ModelRelationInput, ModelRelationOutcome,
    ModelRelationRefusal, ModelRelationStats, Por, PredicateLabel, Product, ProductFinding,
    ProductKey, ProductReconstruction, ProductState, ProductStateId, ProductTransition,
    PropertyComponent, ProtocolCheckRequest, RefinementCheckRequest, RequestRefusal, RetainError,
    RetainedEdge, RetainedGraph, RetainedState, RetainedTransitionSystem, SettledStateGraphRun,
    SingleExistentialRequest, SingleExistentialRun, SpillStorageError, StateGraphItem,
    StateGraphNodeIndex, StateGraphPipelineRefusal, StateGraphRequest, StateGraphRun,
    StateRebuildError, SubjectContext, SubjectIdentity, TableForm,
};
pub(crate) use fsl_engine_explicit::model_check::{
    check_model_relation_input_with_accounting, check_model_retaining_system_with_accounting,
    check_model_with_stutter_closure_with_accounting, check_protocol_finalizing_with_accounting,
    check_refinement_with_accounting, check_single_existential_capturing, digitisable,
    fair_summary, fair_walk, false_extension, graph, instance_end, reduce, refinement_kernel,
    refusal,
};
#[cfg(feature = "test-support")]
pub use fsl_engine_explicit::model_check::{
    check_protocol_finalizing_published, check_protocol_with_cycle_reads,
    choose_protocol_ample_for_test, every_protocol_step_is_visible_for_test,
    inject_spill_failure_once, keyed_initial_states, read_closed_undefined, ClosedRead,
    ProtocolFinalizer,
};
pub use fsl_engine_explicit::model_check::manifest;

/// Analyzer-side digital-clock instance combination and native run integration.
pub mod digital;

mod hyper;
pub use hyper::check_hyper;
pub(crate) use hyper::check_hyper_capturing_reductions;

/// Analyzer-side SMT request binding and settlement adapter.
pub mod smt;

/// Run the explicit state-graph producer and settle its native evidence through
/// the replay map's certificate check before replaying decisive evidence.
#[implements("FR-169-AC-1")]
#[allow(
    clippy::result_large_err,
    reason = "the refusal preserves native settlement evidence and its original owner record"
)]
pub fn check_and_settle_state_graph(
    request: StateGraphRequest<'_>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &filament_exact::Cancel,
    replay: impl FnMut(
        &fsl_replay::StateGraphInstanceOutcome,
        &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<fsl_replay::GraphReplayResult, fsl_replay::ReplayRefusal>,
) -> Result<SettledStateGraphRun, StateGraphPipelineRefusal<fsl_replay::ModelCheckSettlementError>>
{
    fsl_engine_explicit::model_check::check_and_settle_state_graph(
        settle_state_graph_instance,
        capture_replay_admission,
        request,
        output_owner,
        cancel,
        replay,
    )
}

/// Settle a native state-graph run through the replay map while retaining the
/// producer's actual accounting metadata on success and refusal.
#[implements("FR-169-AC-1")]
#[implements("FR-621-AC-37")]
#[allow(
    clippy::result_large_err,
    reason = "accounting uses the same evidence-preserving native refusal as the main path"
)]
pub(crate) fn check_and_settle_state_graph_with_accounting(
    request: StateGraphRequest<'_>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &filament_exact::Cancel,
    replay: impl FnMut(
        &fsl_replay::StateGraphInstanceOutcome,
        &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<fsl_replay::GraphReplayResult, fsl_replay::ReplayRefusal>,
    accounting: &mut Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    >,
) -> Result<SettledStateGraphRun, StateGraphPipelineRefusal<fsl_replay::ModelCheckSettlementError>>
{
    fsl_engine_explicit::model_check::check_and_settle_state_graph_with_accounting(
        settle_state_graph_instance,
        capture_replay_admission,
        request,
        output_owner,
        cancel,
        replay,
        accounting,
    )
}

/// Keep the original allocator denial while settlement consumes the replay result.
fn capture_replay_admission(refusal: &fsl_replay::ReplayRefusal) -> Option<ModelCheckRefusal> {
    let fsl_replay::ReplayRefusal::Admission(failure) = refusal else {
        return None;
    };
    failure.allocation_requested()?;
    Some(ModelCheckRefusal::Admission(Box::new(failure.clone())))
}

#[allow(
    clippy::result_large_err,
    reason = "settlement returns the original native instance on success and refusal"
)]
fn settle_state_graph_instance<'context, 'subject, 'environment>(
    instance: fsl_replay::StateGraphInstanceOutcome,
    context: fsl_replay::StateGraphSettlementContext<'context, 'subject>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &filament_exact::Cancel,
    replay: &mut (dyn FnMut(
        &fsl_replay::StateGraphInstanceOutcome,
        &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<fsl_replay::GraphReplayResult, fsl_replay::ReplayRefusal>
              + 'environment),
) -> Result<
    (
        fsl_replay::StateGraphRecord,
        fsl_replay::StateGraphInstanceOutcome,
    ),
    (
        fsl_replay::StateGraphInstanceOutcome,
        fsl_replay::ModelCheckSettlementError,
    ),
> {
    fsl_replay::settle_state_graph(instance, context, output_owner, cancel, replay)
}

/// Build a protocol certificate request from the run's plain subject data.
/// A package-route clause supplies its claim occurrence; a source-route
/// clause can be located in its checked package. No letters or evaluator
/// from the run are retained in the request.
#[implements("FR-1051-AC-4")]
pub fn protocol_certificate_request<'a>(
    subject: fsl_eval::model_subject::ProtocolSubject<'a>,
    temporal_clock_selections: &'a [fsl_package_base::TemporalClockSelection],
    item: fsl_replay::ModelCheckItem<'_>,
    max_store_buffer: Option<u64>,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
) -> Option<fsl_replay::ProtocolCertificateRequest<'a>> {
    fsl_engine_kernel::model_check::protocol_certificate::protocol_certificate_request(
        crate::analyze::checked_model_subject,
        subject,
        temporal_clock_selections,
        item,
        max_store_buffer,
        max_messages,
        max_live_instances,
        claim,
    )
}
