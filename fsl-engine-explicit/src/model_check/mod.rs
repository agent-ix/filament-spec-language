// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 EN-1: the explicit-state model checker.
//!
//! [`check_model`] decides a reachable invariant (TP-1) or the
//! deadlock-freedom item over every behaviour of a model subject (FR-126's
//! first phase) and a liveness clause (TP-4) under weak fairness (its second
//! phase, in `liveness`); `fsl-replay-settle` settles its outcome (FR-127). A
//! universal hyperproperty (HP-2, FR-176) is decided over the self-composition
//! product by [`check_hyper`], and a single-existential one (HP-5, FR-181)
//! through the possible family by [`check_single_existential`]. The retained graph, the generic product and
//! the SCC decomposition are the reusable machinery; a graph outcome alone is
//! FR-101's exploration outcome, never a proof of a temporal property.

mod ample;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod cancellation_probe;
mod check;
mod concretise;
mod cycle_reads;
pub mod digital;
#[doc(hidden)]
pub mod digitisable;
mod exec;
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub use fsl_engine_kernel::model_check::scripted;
#[cfg(test)]
#[path = "scripted_tests.rs"]
mod scripted_tests;
#[doc(hidden)]
pub use fsl_engine_kernel::model_check::{
    fair_summary, fair_walk, false_extension, graph, instance_end, product, reduce, scc,
};
/// Shared FIFO discovery driver, re-exported for existing explicit clients.
pub use fsl_engine_kernel::model_check::ordered_frontier;
mod discovery_outcome;
mod hyper;
mod initial;
mod liveness;
pub mod manifest;
mod native_prepare;
#[cfg(feature = "engine-probe")]
mod probe;
mod quotient;
mod refine;
#[doc(hidden)]
pub mod refinement_protocol;
pub(crate) mod refusal;
mod relation;
mod request;
pub mod row_discovery;
mod state_graph;
#[doc(hidden)]
pub mod temporal_product;
mod zero_progress;

pub use ample::{Atoms, Por};
#[cfg(feature = "engine-probe")]
pub use check::check_model_with_probe_counters;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use check::check_protocol_finalizing;
#[cfg(not(feature = "test-support"))]
#[doc(hidden)]
pub use check::ProtocolFinalizer;
pub use check::{
    check_model, check_model_with_native_preparation_limits, check_protocol,
    check_protocol_constrained, ModelCheckRequest, ModelCheckRequestIdentity, ModelCheckRun,
    ProtocolCheckRequest,
};
#[doc(hidden)]
pub use check::{
    check_model_retaining_system_with_accounting,
    check_model_retaining_system_with_accounting_and_route,
    check_model_retaining_system_with_accounting_and_route_and_native_limits,
    check_model_with_stutter_closure_with_accounting,
    check_model_with_stutter_closure_with_accounting_and_route,
    check_protocol_finalizing_with_accounting, check_protocol_finalizing_with_evidence,
    check_protocol_with_accounting,
};
#[cfg(feature = "test-support")]
pub use check::{
    check_protocol_finalizing_published, check_protocol_with_cycle_reads,
    every_protocol_step_is_visible_for_test, ProtocolFinalizer,
};
#[cfg(feature = "test-support")]
pub use check::{choose_protocol_ample_for_test, observe_discoveries_for_test};
pub use discovery_outcome::{
    ModelBoundOutcome, ModelDiscoveryHistory, ModelWitnessEnd, ModelWitnessError,
};
use fsl_replay_base::model_check::fingerprint::FingerprintOptions;
#[cfg(test)]
use fsl_replay_base::model_check::fingerprint::{FingerprintBits, FingerprintSeed};
pub use fsl_replay_base::model_check::refusal::{HyperRefusal, LivenessRefusal, ModelCheckRefusal};
pub use fsl_replay_base::model_check::subject_identity::SubjectIdentity;
pub use native_prepare::{NativePreparationError, NativePreparationLimits};

/// Exercise the engine's borrowed checkpoint preparation with explicit limits.
#[cfg(all(feature = "test-support", feature = "engine-probe"))]
#[doc(hidden)]
pub fn prepare_borrowed_relation_for_test(
    relation: &mut fsl_eval::simulation::model::BorrowedRelation<'_, '_>,
    limits: NativePreparationLimits,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<Option<fsl_eval::simulation::model::compiled_rows::RowCoverage>, NativePreparationError>
{
    let mut meter = native_prepare::PreparationMeter::new(limits, ctx.bounds());
    native_prepare::prepare_borrowed_relation(relation, &mut meter)
}

pub use graph::{
    retain, retain_reduced, Ample, Choice, GraphExploration, ProductStateId, RetainError,
    RetainedEdge, RetainedGraph, RetainedState, RetainedTransitionSystem, StateRebuildError,
};
#[doc(hidden)]
pub use hyper::check_single_existential_capturing;
pub use hyper::{
    alias_provisions, alias_system, check_hyper, check_single_existential, HyperCheckRequest,
    SingleExistentialRequest, SingleExistentialRun,
};
#[doc(hidden)]
pub use hyper::{check_hyper_capturing_reductions, check_hyper_capturing_reductions_with_evidence};
#[cfg(feature = "test-support")]
pub use hyper::{read_closed_undefined, ClosedRead};
#[cfg(feature = "test-support")]
pub use initial::keyed_initial_states;
#[cfg(feature = "engine-probe")]
pub use probe::{
    probe_ordered_discovery, with_generic_fixed_stride, ModelCheckProbe, ModelCheckProbeSnapshot,
    OrderedDiscoveryCounts, OrderedDiscoveryProduct, OrderedDiscoveryStorage,
};
pub use product::{
    Product, ProductFinding, ProductKey, ProductReconstruction, ProductState, ProductTransition,
    PropertyComponent,
};
pub use reduce::{
    admit, closure, generators, instance_groups, not_preserving, preserves, unoffered,
    ClosureRefusal, InstanceGroup, TableForm,
};
#[cfg(feature = "engine-probe")]
pub use refine::check_refinement_with_probe_counters;
pub use refine::{check_refinement, ProtocolBindingData, RefinementCheckRequest};
#[doc(hidden)]
pub use refine::{check_refinement_projecting, check_refinement_with_accounting};
#[doc(hidden)]
pub use relation::check_model_relation_input_with_accounting;
pub use relation::{
    check_model_relation, check_model_relation_input, ModelRelationCheckRequest,
    ModelRelationInput, ModelRelationOutcome, ModelRelationRefusal, ModelRelationStats,
};
pub use request::{RequestRefusal, SubjectContext};
pub(crate) use scc::component_visits;
#[cfg(unix)]
pub use state_graph::check_symbolic_possible;
pub use state_graph::{
    check_state_graph, check_state_graph_with_accounting, check_state_graph_with_evidence,
    ExploredStateGraph, GraphEdge, GraphNode, GraphStats, PredicateLabel, StateGraphItem,
    StateGraphNodeIndex, StateGraphRequest, StateGraphRun,
};
