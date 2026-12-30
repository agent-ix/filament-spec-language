// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-local transition facts used by guided scoring.

use std::sync::Arc;

use super::{BoundedCoverageReport, ConcreteModelEdge, ConcreteModelPair};
use ix_trace_rs::implements;

/// A lightweight view of one request's independently closed transition facts.
///
/// The request owns the denominator report; this view adds no second copy,
/// receipt protocol, replay route or persisted identity. Native expansion
/// order remains owned by the producer adapter when it is available.
pub(super) struct PreparedTransitionCatalog<'a> {
    report: &'a BoundedCoverageReport,
}

impl<'a> PreparedTransitionCatalog<'a> {
    /// Borrow the completed denominator facts for one guided request.
    #[implements("FR-1074-AC-6")]
    pub(super) const fn from_report(report: &'a BoundedCoverageReport) -> Self {
        Self { report }
    }

    /// Resolve the exact transition from the source's recorded native
    /// outgoing row, preserving the producer's order.
    #[implements("FR-1074-AC-6")]
    pub(super) fn successor(
        &self,
        source: &crate::simulation::StateKey,
        wanted: &ConcreteModelEdge,
    ) -> Option<&'a Arc<ConcreteModelEdge>> {
        self.report
            .outgoing
            .choices(source)?
            .iter()
            .find(|edge| edge.as_ref() == wanted)
    }

    /// Whether the bounded relation contains a complete outgoing row for a state.
    pub(super) fn contains_source(&self, source: &crate::simulation::StateKey) -> bool {
        self.report.outgoing.choices(source).is_some()
    }

    /// Check whether two adjacent facts belong to the closed denominator.
    #[implements("FR-1074-AC-6")]
    pub(super) fn contains_pair(
        &self,
        first: &Arc<ConcreteModelEdge>,
        second: &Arc<ConcreteModelEdge>,
    ) -> bool {
        self.report.feasible_pairs.contains(&ConcreteModelPair {
            first: first.clone(),
            second: second.clone(),
        })
    }
}
