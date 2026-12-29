// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 LA-2, PC-6; FR-315: the one SMT-LIB 2 encoding of a model
//! subject's transition relation and of a temporal item's proof queries,
//! V-2's bounded unrolling and EN-3's `k`-induction base and step cases.
//!
//! - [`script`] is the canonical printer: [`script::Term`] and
//!   [`script::Script`].
//! - `layout` declares the state copies: one constant per field of each
//!   universe object, named `s<i>.<object>.<field>`.
//! - `expression` reads a checked clause body as a linear term and the
//!   condition under which it is defined (ADR-018 UE-1, UE-4, UE-6).
//! - `relation` builds the step relation of one subject between two state
//!   copies: the disjuncts of FR-315's transition assertion, operations first
//!   and the terminal stutter last. A caller encoding a product of several
//!   subjects takes one component disjunct from this relation per subject.
//! - `query` assembles a script for an item and a [`SmtQueryKind`].
//! - `refinement` assembles a refinement's per-step simulation queries
//!   (FR-315 "Refinement queries"), whose assertions `normal` rewrites into
//!   their normal form.

pub mod exact_domain;
mod exact_model;
mod exact_tuple;
mod expression;
mod hyper;
mod kind;
mod layout;
mod limits;
mod monitor;
mod normal;
mod query;
mod refinement;
mod refusal;
pub(crate) mod relation;
mod relation_query;
pub mod script;

pub use exact_model::ExactModelFamily;
pub use exact_model::{
    ExactModelFailure, ExactModelPrefix, ExactModelQuery, ExactModelStep, ExactModelUndefined,
    ExactModelValue,
};
pub use exact_tuple::{encode_exact_relation_tuple, ExactRelationTupleQueries};
pub use hyper::{encode_hyper_script, HyperScriptRequest};
pub use kind::SmtQueryKind;
#[doc(hidden)]
pub use layout::{
    InductionValueLayout, InductionValueLeaf, InductionValueModel, InductionValueSort,
};
pub use limits::SmtEncodingLimits;
pub use monitor::{MonitorTable, Move};
pub use query::{encode_exact_model_candidate, encode_smt_query, SmtItem};
pub use refinement::{encode_refinement_query, RefinementCertificateRequest, RefinementQueryKind};
pub use refusal::{ExpressionLocus, LifecycleLocus, Measure, Refusal, SmtEncodingRefusal};
pub use relation_query::encode_relation_tuple;

/// Match a decoded model's copy zero to one initial state of the existing
/// FR-315 symbolic subject. This identifies a candidate for native replay.
pub fn model_initial_index<'m>(
    system: &crate::simulation::model::ModelSystem<'_>,
    lookup: impl Fn(&str) -> Option<&'m filament_exact::Value>,
    ctx: &crate::context::EvalContext<'_>,
) -> Result<Option<usize>, SmtEncodingRefusal> {
    let subject = system.symbolic(ctx)?;
    let layout = self::layout::StateLayout::of(&subject, ctx.bounds(), ctx.builder())?;
    Ok(layout.model_initial_index(&subject, lookup, ctx.bounds())?)
}

/// Rebuild one scalar state copy from an FR-315 solver model, using the
/// selected native initial state as the population and object-shape source.
///
/// The returned state is a native model state and can be keyed by the same
/// `ModelSystem`. A missing or unsupported field value returns `None`.
pub fn model_state_copy<'m>(
    system: &crate::simulation::model::ModelSystem<'_>,
    initial_index: usize,
    position: usize,
    lookup: impl Fn(&str) -> Option<&'m filament_exact::Value>,
    ctx: &mut crate::context::EvalContext<'_>,
) -> Result<Option<crate::simulation::model::ModelSimState>, SmtEncodingRefusal> {
    system.model_state_copy(initial_index, position, lookup, ctx)
}
