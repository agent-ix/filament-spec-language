// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-107 and FR-109: consequent observation carriers shared by the native
//! evaluator and replay facade without exposing evaluator-owned types
//! (FR-100-AC-8).

use alloc::{sync::Arc, vec::Vec};
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

/// Caller-owned observation allowances. Both are required; zero admits nothing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[implements("FR-107-AC-23")]
pub struct ConsequentObservationLimits {
    /// Cumulative logical bytes retained by recording and output conversion.
    pub retained_bytes: u64,
    /// Recorder actions and skipped-subtree node/edge visits.
    pub work_units: u64,
}

/// The native state of one authored implication consequent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[implements("FR-107-AC-21", "FR-109-AC-11")]
pub enum ConsequentState {
    /// A false antecedent skipped the consequent.
    Skipped,
    /// A true antecedent entered the consequent.
    Entered,
    /// An enclosing native decision skipped this implication's operand.
    NotReached,
}

/// One actual nested body evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
#[implements("FR-107-AC-21", "FR-107-AC-22")]
pub enum ConsequentContextKind {
    /// A binder's body at its native zero-based visit position.
    Element {
        /// The actual zero-based position visited in the native domain.
        index: u64,
    },
    /// The actual selected function or effective-precondition body.
    Call {
        /// The actual selected body occurrence, in its owning package.
        body: OccurrenceKey,
    },
}

/// An actual element/call context; its index in the arena identifies this visit.
#[derive(Clone, Debug, Eq, PartialEq)]
#[implements("FR-107-AC-21", "FR-107-AC-22")]
pub struct ConsequentContext {
    /// The enclosing actual context, or the root clause.
    pub parent: Option<usize>,
    /// The native binder/call occurrence.
    pub site: OccurrenceKey,
    /// The actual body entry.
    pub kind: ConsequentContextKind,
}

/// A context reference sharing one arena with the other output events.
#[derive(Clone, Debug, Eq, PartialEq)]
#[implements("FR-107-AC-22", "FR-109-AC-16")]
pub struct ConsequentContextRef {
    /// This visit's arena index.
    pub index: usize,
    /// The parent-linked actual visits of the evaluation.
    pub arena: Arc<Vec<ConsequentContext>>,
}
