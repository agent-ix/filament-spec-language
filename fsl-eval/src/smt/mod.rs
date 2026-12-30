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

use filament_exact::Value;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::simulation::model::{ModelSimState, ModelSystem, SymbolicObject, SymbolicSubject};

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

/// One checked projection for comparing scalar FR-315 model constants
/// against the admitted initial states and native replay successors.
pub struct ScalarModelWitness<'a> {
    subject: SymbolicSubject<'a>,
    layout: self::layout::StateLayout,
}

impl<'a> ScalarModelWitness<'a> {
    /// Bind the checked receiver and field layout once for this candidate.
    ///
    /// # Errors
    /// Propagate an unsupported checked field or a stopped projection.
    pub fn prepare(
        system: &ModelSystem<'a>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, SmtEncodingRefusal> {
        let subject = system.symbolic(ctx)?;
        let layout = self::layout::StateLayout::of(&subject, ctx.bounds(), ctx.builder())?;
        Ok(Self { subject, layout })
    }

    /// Borrow the checked receiver and operation declarations in query order.
    pub fn objects(&self) -> &[SymbolicObject<'a>] {
        &self.subject.objects
    }

    /// Match copy zero to the first corresponding admitted initial state.
    ///
    /// # Errors
    /// Propagate a stop while visiting the initial domain.
    pub fn initial_index<'m>(
        &self,
        lookup: impl Fn(&str) -> Option<&'m Value>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<usize>, SmtEncodingRefusal> {
        Ok(self
            .layout
            .model_initial_index(&self.subject, lookup, ctx.bounds())?)
    }

    /// Compare the bound field constants with a concrete successor. Missing
    /// or inconsistent values cannot propose a step.
    ///
    /// # Errors
    /// Propagate a stop while reading the checked successor.
    #[implements("FR-950-AC-6")]
    pub fn matches_successor<'m>(
        &self,
        state: &ModelSimState,
        lookup: impl Fn(&str) -> Option<&'m Value>,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, SmtEncodingRefusal> {
        Ok(self
            .layout
            .matches_scalar_successor(&self.subject, state, lookup, ctx.bounds())?)
    }
}
