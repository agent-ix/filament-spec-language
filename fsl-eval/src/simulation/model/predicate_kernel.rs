// SPDX-License-Identifier: AGPL-3.0-or-later
//! Provider boundary for independently prepared predicates over C1 rows.

use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_semantic_value::provenance::OccurrenceKey;

use super::native_ir::{NativeIrUnsupported, NativeModelIr, NativeObservation, NativeSourceLocus};
use super::{BoundOperationClause, NativeKernelProviderFailure};

/// A checked receiver and clause at one exact evaluation phase.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePredicateSite {
    /// Clause ordinal in the batch's checked model.
    pub clause: usize,
    /// Physical receiver ordinal in the packed layout.
    pub receiver: usize,
    /// Checked active variant in the physical slot.
    pub variant: usize,
    /// The pre-, post-, or current-state observation.
    pub phase: NativeObservation,
}

/// Clauses and receiver bindings selected independently of action lowering.
pub struct NativePredicateBatch {
    /// Projection of the existing row layout and checked predicate bodies.
    /// Predicate bodies are in `invariants`, and `operations` is empty.
    pub model: NativeModelIr,
    /// Provider entries must preserve this order and its complete binding.
    pub sites: Vec<NativePredicateSite>,
}

/// Opaque generated predicates. Runtime validates bindings before executing code.
pub trait CompiledPredicateKernel: Send + Sync {
    /// Verify the entry belongs to this allocation and exact receiver and clause site.
    fn binds(&self, batch: &Arc<NativePredicateBatch>, entry: usize, site: usize) -> bool;

    /// Evaluate one admitted total predicate over the provided rows.
    fn evaluate(
        &self,
        entry: usize,
        pre: &[u8],
        post: &[u8],
    ) -> Result<bool, NativeKernelProviderFailure>;
}

/// Generated entries for an immutable checked predicate batch.
pub struct NativeCompiledPredicates {
    /// The exact batch originally issued by the evaluator.
    pub batch: Arc<NativePredicateBatch>,
    /// One entry per requested site, with `None` for a provider decline.
    pub entries: Vec<Option<usize>>,
    /// Code retained together with its immutable checked entries.
    pub predicates: Box<dyn CompiledPredicateKernel>,
}

/// The selected implementation for one checked predicate site.
#[derive(Clone, Copy, Debug)]
pub enum PredicateCapability<'a> {
    /// The result is a literal or a direct checked Boolean field read.
    Direct,
    /// The site has validated generated code with an exact fallback.
    Compiled,
    /// The ordinary exact evaluator serves this site.
    Evaluated(PredicateDecline<'a>),
}

/// The original checked occurrence served by a prepared predicate.
#[derive(Clone, Copy)]
pub enum PredicateOccurrence<'a> {
    /// Named state clause, including on-operation pre- and postconditions.
    State(&'a OccurrenceKey),
    /// A requires or ensures clause from the effective operation's contract.
    Operation {
        /// Checked operation to which the contract applies.
        application: &'a DeclarationKey,
        /// The original declaration, including its kind and position.
        clause: BoundOperationClause<'a>,
    },
}

/// Why an executable predicate entry was not selected.
#[derive(Clone, Copy, Debug)]
pub enum PredicateDecline<'a> {
    /// The checked expression is outside the total scalar profile.
    Unsupported(NativeIrUnsupported, &'a NativeSourceLocus),
    /// Checked export would exceed an ordinary value limit.
    ValueLimits(&'a NativeSourceLocus),
    /// The invocation carries argument or result values that the scalar route does not bind.
    InvocationBindings,
    /// The declaration contract requires evaluation in its original checked world.
    DeclarationContract,
    /// No compiler has prepared an entry for the site.
    CompilerUnavailable,
    /// The compiler declined this checked site.
    ProviderDeclined,
}
