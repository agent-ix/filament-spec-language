// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of the checked state-graph claims (FR-400, FR-165).
//!
//! The provider's `CheckedStateGraphClaim` carries no source span. Each
//! claim's facts are kept here, by the claim's position in the unit's
//! declaration-ordered claim list: the entry at `i` of the graph's facts
//! belongs to the claim at `i` of `SourceCheckedGraph::state_graph_claims`.

use fsl_foundation::Span;

/// What the checker knows of one state-graph claim beside the provider's
/// record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateGraphClaimFacts {
    pub(crate) span: Span,
}

impl StateGraphClaimFacts {
    /// The span of the claim's declaration.
    pub fn span(&self) -> Span {
        self.span
    }
}
