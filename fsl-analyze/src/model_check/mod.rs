// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public facade for the explicit-state engine and its analyzer-side SMT adapter.

use ix_trace_rs::implements;

#[cfg(feature = "handoff-allocation")]
pub(crate) use fsl_engine_explicit::model_check::check_model_retaining_system_with_accounting_and_probe;
#[cfg(feature = "handoff-allocation")]
pub(crate) use fsl_engine_explicit::model_check::check_model_with_stutter_closure_with_accounting_and_probe;
#[cfg(feature = "handoff-allocation")]
pub(crate) use fsl_engine_explicit::model_check::check_refinement_with_accounting_and_probe;
pub use fsl_engine_explicit::model_check::manifest;
#[cfg(all(test, feature = "test-support"))]
pub(crate) use fsl_engine_explicit::model_check::scripted;
#[cfg(not(feature = "test-support"))]
pub(crate) use fsl_engine_explicit::model_check::ProtocolFinalizer;
pub use fsl_engine_explicit::model_check::{
    admit, alias_provisions, alias_system, check_model, check_model_relation,
    check_model_relation_input, check_protocol, check_protocol_constrained, check_refinement,
    check_single_existential, check_state_graph, closure, generators, instance_groups,
    not_preserving, preserves, retain, retain_reduced, unoffered, Ample, Atoms, Choice,
    ClosureRefusal, ExploredStateGraph, GraphEdge, GraphExploration, GraphNode, GraphStats,
    HyperCheckRequest, HyperRefusal, InstanceGroup, LivenessRefusal, ModelCheckRefusal,
    ModelCheckRequest, ModelCheckRequestIdentity, ModelRelationCheckRequest, ModelRelationInput,
    ModelRelationOutcome, ModelRelationRefusal, ModelRelationStats, Por, PredicateLabel, Product,
    ProductFinding, ProductKey, ProductReconstruction, ProductState, ProductStateId,
    ProductTransition, PropertyComponent, ProtocolBindingData, ProtocolCheckRequest,
    RefinementCheckRequest, RequestRefusal, RetainError, RetainedEdge, RetainedGraph,
    RetainedState, RetainedTransitionSystem, SingleExistentialRequest, SingleExistentialRun,
    StateGraphItem, StateGraphNodeIndex, StateGraphRequest, StateGraphRun, StateRebuildError,
    SubjectContext, SubjectIdentity, TableForm,
};
pub(crate) use fsl_engine_explicit::model_check::{
    check_model_relation_input_with_accounting, check_model_retaining_system_with_accounting,
    check_model_with_stutter_closure_with_accounting, check_protocol_finalizing_with_accounting,
    check_refinement_with_accounting, check_single_existential_capturing,
    check_state_graph_with_accounting, digitisable,
};
#[cfg(feature = "test-support")]
pub use fsl_engine_explicit::model_check::{
    check_protocol_finalizing_published, check_protocol_with_cycle_reads,
    choose_protocol_ample_for_test, every_protocol_step_is_visible_for_test, keyed_initial_states,
    read_closed_undefined, ClosedRead, ProtocolFinalizer,
};
#[cfg(feature = "handoff-allocation")]
pub use fsl_engine_explicit::model_check::{
    check_refinement_with_probe_counters, ModelCheckProbe, ModelCheckProbeSnapshot,
};
#[cfg(feature = "handoff-allocation")]
pub(crate) mod handoff_probe;
pub use fsl_replay_base::model_check::fingerprint::{
    FingerprintBits, FingerprintOptions, FingerprintSeed,
};
pub(crate) use fsl_replay_base::model_check::refusal;
#[cfg(feature = "test-support")]
pub use fsl_replay_base::model_check::spill::inject_failure_once as inject_spill_failure_once;
pub use fsl_replay_base::model_check::spill::SpillStorageError;
#[cfg(feature = "handoff-allocation")]
#[doc(hidden)]
pub use handoff_probe::with_handoff_probe;

/// Analyzer-side digital-clock instance combination and native run integration.
pub mod digital;

mod hyper;
pub use hyper::check_hyper;
pub(crate) use hyper::check_hyper_capturing_reductions;

/// Analyzer-side SMT request binding and settlement adapter.
pub mod smt;

mod graph_settlement;
pub use graph_settlement::settle_state_graph_run;
#[cfg(feature = "test-support")]
pub use graph_settlement::{
    GraphRunSettlementRequest, SettledStateGraphRun, StateGraphPipelineRefusal,
};
#[cfg(not(feature = "test-support"))]
pub(crate) use graph_settlement::{GraphRunSettlementRequest, StateGraphPipelineRefusal};

/// Build a protocol certificate request from the run's plain subject data.
/// A package-route clause supplies its claim occurrence; a source-route
/// clause can be located in its checked package. No letters or evaluator
/// from the run are retained in the request.
#[implements("FR-1051-AC-4")]
pub fn protocol_certificate_request<'a>(
    subject: fsl_eval::model_subject::ProtocolSubject<'a>,
    exec: &fsl_eval::context::EvalContext<'_>,
    temporal_clock_selections: &'a [fsl_package_base::TemporalClockSelection],
    item: fsl_replay::ModelCheckItem<'_>,
    max_store_buffer: Option<u64>,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
) -> Result<Option<fsl_replay::ProtocolCertificateRequest<'a>>, filament_exact::Stop> {
    fsl_engine_kernel::model_check::protocol_certificate::protocol_certificate_request(
        crate::analyze::checked_model_subject,
        subject,
        exec,
        temporal_clock_selections,
        item,
        fsl_engine_kernel::model_check::protocol_certificate::ProtocolCertificateBounds {
            max_store_buffer,
            max_messages,
            max_live_instances,
        },
        claim,
    )
}
