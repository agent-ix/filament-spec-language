// SPDX-License-Identifier: AGPL-3.0-or-later
//! The decision and bound-comparison data a statistical verdict and a claim's
//! wire bound carry, owned by the shared wire layer; `statistical` re-exports
//! them at their public path.

use crate::model_check::counterexample::UndefinedEvaluation;

/// How a verdict's bound compares the measured value with its threshold.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BoundComparison {
    /// `>= θ`, written `greater-or-equal`.
    GreaterOrEqual,
    /// `<= θ`, written `less-or-equal`: the claim's own operator. A quantile
    /// claim's reduced strict bound is never written; FR-413 forbids it.
    LessOrEqual,
}

impl BoundComparison {
    /// The FR-413 `comparison` spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::GreaterOrEqual => "greater-or-equal",
            Self::LessOrEqual => "less-or-equal",
        }
    }
}

/// A test's or a claim's decision (FR-189).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Decision {
    /// The bound holds, wrong with probability at most `β'`.
    Accepted,
    /// The bound fails, wrong with probability at most `α'`, or a sample
    /// evaluated undefined.
    Rejected,
    /// The method completed without deciding.
    Undecided(UndecidedCause),
}

/// Why a completed test is undecided (FR-189).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case")]
pub enum UndecidedCause {
    /// The interval straddles the threshold: the true value lies within the
    /// indifference region.
    IndifferenceRegion,
    /// A contract conjunction evaluated undecided during a sampled step
    /// (ADR-024 ST-10).
    UndecidedSuccessor,
}

/// Internal operations on [`UndecidedCause`] used by higher replay layers.
#[doc(hidden)]
pub trait UndecidedCauseExt: Sized {
    /// The cause's wire name, the `type` of its serialized form.
    fn name(self) -> &'static str;
}

impl UndecidedCauseExt for UndecidedCause {
    fn name(self) -> &'static str {
        match self {
            Self::IndifferenceRegion => "indifference-region",
            Self::UndecidedSuccessor => "undecided-successor",
        }
    }
}

/// The sample on which a claim evaluated undefined (ADR-024 SV-11): the
/// test index, the trace index and, in `evaluation`, the position, the
/// state key there, the expression and the cause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SampledUndefined {
    /// The test's index.
    pub test: u32,
    /// The sample's trace index.
    pub trace: u64,
    /// Where in the sample, and why.
    pub evaluation: UndefinedEvaluation,
}
