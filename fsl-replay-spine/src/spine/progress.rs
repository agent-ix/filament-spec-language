// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-502: the progress values shared from `fsl-foundation` and the
//! evaluator's ledger, which owns admission. This module keeps the replay-side
//! refusal and limit forms and converts them at that boundary.

use fsl_eval::temporal as eval;
pub use fsl_foundation::progress::{
    ContradictedDimension, LedgerBinding, ObservedPosition, ProgressAssertion, ProgressClosure,
    ProgressCompleteness, ProgressContradiction,
};

/// Whether the first position of a progressed trace is the origin of the
/// history or only a cutoff within it (FR-504 Inputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProgressLowerBoundary {
    /// History before the first position is empty.
    AuthoritativeOrigin,
    /// History before the first position exists but was not supplied.
    HistoryCutoff,
}

/// The covered-position set outgrew its capacity (FR-502, FR-255).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProgressLimitReached {
    /// The limit's kind, `node count`.
    pub limit: &'static str,
    /// The capacity in this run.
    pub value: u64,
    /// The setting that raises it, `progress.covered_positions`.
    pub setting: &'static str,
}

/// Why admitting a request's progress returned no ledger.
#[doc(hidden)]
pub enum Refusal {
    Contradiction(Box<ProgressContradiction>),
    LimitReached(ProgressLimitReached),
    Allocation(usize),
}

impl From<eval::LedgerRefusal> for Refusal {
    fn from(refusal: eval::LedgerRefusal) -> Self {
        match refusal {
            eval::LedgerRefusal::Contradiction(contradiction) => {
                Self::Contradiction(Box::new(contradiction))
            }
            eval::LedgerRefusal::LimitReached(reached) => Self::LimitReached(reached.into()),
            eval::LedgerRefusal::Allocation(requested) => Self::Allocation(requested),
        }
    }
}

impl From<eval::CoveredPositionsLimitReached> for ProgressLimitReached {
    fn from(reached: eval::CoveredPositionsLimitReached) -> Self {
        Self {
            limit: reached.limit,
            value: reached.value,
            setting: reached.setting,
        }
    }
}
