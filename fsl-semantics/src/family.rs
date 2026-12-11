// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit facade for ADR-041 rank-3 `family` paths.

pub use fsl_semantics_check::family::{
    classify_domains, classify_extent, classify_extent_at, classify_unbounded_populations_with,
    CheckContext, CheckOutcome, ClaimEvidence, ClaimExtent, ClassifyFailure, FamilyContract,
    FamilyKind, Requirements, UnboundedDomains, UnsupportedItem,
};

/// ADR-012 §2's sixth contract part, `requirements` (FR-062-AC-4), and
/// ADR-014 §4's extent of a requested item.
pub mod requirements {
    pub use fsl_semantics_check::family::requirements::{
        classify_domains, classify_extent, classify_extent_at, classify_unbounded_populations_with,
        ClaimEvidence, ClaimExtent, ClassifyFailure, Requirements, UnboundedDomains,
        UnsupportedItem,
    };
}

/// Test-only mutable state used by downstream family contract tests.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use fsl_semantics_check::family::test_support::{DiagnosticSink, ScopeStack};
}
