// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain records shared by the closure checker and engine crates.

use crate::proof_result::certificate_locus::CertificateLocus;
use crate::proof_result::certificate_rule::CertificateRule;
use crate::proof_result::{IncompleteCause, InstanceBound, MemoryBound};

/// A certificate rule that failed and where (wire `certificate-rejected{rule,
/// at}`).
#[derive(Debug)]
pub struct CertificateRejection {
    /// The failed rule.
    pub rule: CertificateRule,
    /// Where it failed.
    pub at: CertificateLocus,
}

/// What a temporal certificate checker returns (FR-338 Outputs).
#[derive(Debug)]
pub enum TemporalCertificateCheck {
    /// Every required check completed and passed.
    Accepted,
    /// A certificate rule failed.
    Rejected(CertificateRejection),
    /// A budget or a cancellation stopped the check before it completed:
    /// `LimitReached{limit, value}` or `Cancelled{source}`.
    Stopped(IncompleteCause),
    /// A clause evaluation produced a semantic family incomplete result.
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The check closed, but at `states` distinct reached model states the
    /// memory model cut a step at `bound` (ADR-025 MB-3, MB-4): the reached
    /// set is closed only under the bound, so it is never an acceptance.
    MemoryBoundReached {
        /// The bound the subject's memory model ran under.
        bound: MemoryBound,
        /// The distinct bound-limited model states the check reached.
        states: u64,
    },
    /// The check closed, but at `states` distinct reached model states an
    /// `activate` step stayed unexpanded at `bound` (ADR-027 AE-4): the
    /// reached set is closed only under the instance bound, so it is never
    /// an acceptance.
    InstanceBoundReached {
        /// The instance bound the subject ran under.
        bound: InstanceBound,
        /// The distinct instance-limited model states the check reached.
        states: u64,
    },
}
