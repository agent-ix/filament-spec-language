// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of the checked task sets (FR-400, FR-246).
//!
//! The provider's task-set records carry no source spans. Each declaration's
//! span is kept here, by the declaration's position in the collection it
//! belongs to: the checker orders task sets by their source order, claims by
//! the start of their span, and releases and mode switches by source order,
//! and the facts follow those positions.

use fsl_foundation::Span;

/// The declaration spans of one unit's checked task sets.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TaskSetFacts {
    pub(crate) task_sets: Vec<Span>,
    pub(crate) claims: Vec<Span>,
    pub(crate) releases: Vec<Span>,
    pub(crate) mode_switches: Vec<Span>,
}

impl TaskSetFacts {
    /// The span of the declaration of the task set at `index` of
    /// `CheckedTaskSets::task_sets`.
    pub fn task_set_span(&self, index: usize) -> Option<Span> {
        self.task_sets.get(index).copied()
    }

    /// The span of the declaration of the claim at `index` of
    /// `CheckedTaskSets::claims`.
    pub fn claim_span(&self, index: usize) -> Option<Span> {
        self.claims.get(index).copied()
    }

    /// The span of the declaration of the release at `index` of
    /// `CheckedTaskSets::releases`.
    pub fn release_span(&self, index: usize) -> Option<Span> {
        self.releases.get(index).copied()
    }

    /// The span of the declaration, `;` included, of the mode switch at
    /// `index` of `CheckedTaskSets::mode_switches`.
    pub fn mode_switch_span(&self, index: usize) -> Option<Span> {
        self.mode_switches.get(index).copied()
    }
}
