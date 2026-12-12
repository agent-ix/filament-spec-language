// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public facade for the explicit-state engine and its analyzer-side SMT adapter.

#[cfg(feature = "test-support")]
pub(crate) use fsl_engine_explicit::model_check::check_protocol_finalizing;
#[cfg(all(test, feature = "test-support"))]
pub(crate) use fsl_engine_explicit::model_check::scripted;
#[cfg(not(feature = "test-support"))]
pub(crate) use fsl_engine_explicit::model_check::ProtocolFinalizer;
pub use fsl_engine_explicit::model_check::{
    admit, alias_provisions, alias_system, check_and_settle_state_graph,
    check_and_settle_state_graph_with_accounting, check_model, check_model_relation,
    check_model_relation_input, check_protocol, check_protocol_constrained, check_refinement,
    check_single_existential, check_state_graph, closure, generators, instance_groups,
    not_preserving, preserves, protocol_certificate_request, retain, retain_reduced, unoffered,
    AbstractProtocolBinding, Ample, Atoms, Choice, ClosureRefusal, ExploredStateGraph,
    FingerprintBits, FingerprintOptions, FingerprintSeed, GraphEdge, GraphExploration, GraphNode,
    GraphStats, HyperCheckRequest, HyperRefusal, InstanceGroup, LivenessRefusal, ModelCheckRefusal,
    ModelCheckRequest, ModelCheckRequestIdentity, ModelRelationCheckRequest, ModelRelationInput,
    ModelRelationOutcome, ModelRelationRefusal, ModelRelationStats, Por, PredicateLabel, Product,
    ProductFinding, ProductKey, ProductReconstruction, ProductState, ProductStateId,
    ProductTransition, PropertyComponent, ProtocolCheckRequest, RefinementCheckRequest,
    RequestRefusal, RetainError, RetainedEdge, RetainedGraph, RetainedState,
    RetainedTransitionSystem, SettledStateGraphRun, SingleExistentialRequest, SingleExistentialRun,
    SpillStorageError, StateGraphItem, StateGraphNodeIndex, StateGraphPipelineRefusal,
    StateGraphRequest, StateGraphRun, StateRebuildError, SubjectContext, SubjectIdentity,
    TableForm,
};
pub(crate) use fsl_engine_explicit::model_check::{
    check_model_relation_input_with_accounting,
    check_model_retaining_system_with_accounting, check_model_with_stutter_closure_with_accounting,
    check_protocol_finalizing_with_accounting, check_refinement_with_accounting,
    check_single_existential_capturing, digitisable, fair_summary, fair_walk, false_extension,
    graph, instance_end, reduce, refinement_kernel, refusal,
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
