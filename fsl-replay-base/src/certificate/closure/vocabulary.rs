// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain records shared by the closure checker and engine crates.

use crate::certificate::subject::{CheckedSubject, ProtocolCheckSubject};
use crate::model_check::item::CheckItem;
use crate::proof_result::certificate_locus::CertificateLocus;
use crate::proof_result::certificate_rule::CertificateRule;
use crate::proof_result::{InstanceBound, MemoryBound};
use crate::result::terminal_data::IncompleteCause;
use fsl_eval::smt::SmtEncodingLimits;
use fsl_package_base::{PackageProvision, TemporalClockSelection};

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

/// FR-338's certificate request: the model subject, re-admitted by the
/// checker itself from its own model input, and the item, which the checker
/// rebuilds from the checked package (FR-1051 "No producer objects").
pub struct CertificateRequest<'a> {
    /// The model subject (FR-125): the package handle, binding, limits and
    /// proof bounds; the checker reads the model input from the package.
    pub subject: CheckedSubject<'a>,
    /// Producer-supplied emission evidence for a source-package root lookup.
    /// Typed errors are interpreted only when this request resolves to a
    /// Clause path that needs the provision; other items preserve their
    /// existing result without consulting this field.
    pub package_provision: Result<Option<PackageProvision>, fsl_package_read::ImportViewRefusal>,
    /// Explicit clock configurations selected for this subject's checked
    /// temporal declarations. The subject's package was checked with these
    /// same selections ([`crate::model_check::identity::ClauseIdentity::resolve`]).
    pub temporal_clock_selections: &'a [TemporalClockSelection],
    /// The item, by its claim occurrence: the checker reads the clause or
    /// the invariant's name and builds the letters itself.
    pub item: CheckItem<'a>,
    /// The encoding limits used by the backend for this item's queries
    /// (FR-315); certificate checks rebuild queries under these same limits.
    pub smt_encoding: SmtEncodingLimits,
}

/// FR-338's certificate request over a protocol subject (FR-215, ADR-027
/// TS-6): the protocol subject, re-admitted by the checker itself, and the
/// item.
pub struct ProtocolCertificateRequest<'a> {
    /// The protocol subject (FR-205).
    pub subject: ProtocolCheckSubject<'a>,
    /// Producer-supplied emission evidence for a source-package root lookup.
    /// Typed errors are interpreted only when this request resolves to a
    /// Clause path that needs the provision; other items preserve their
    /// existing result without consulting this field.
    pub package_provision: Result<Option<PackageProvision>, fsl_package_read::ImportViewRefusal>,
    /// Explicit clock configurations selected for this subject's checked
    /// temporal declarations. The subject's package was checked with these
    /// same selections ([`crate::model_check::identity::ClauseIdentity::resolve`]).
    pub temporal_clock_selections: &'a [TemporalClockSelection],
    /// The item.
    pub item: crate::model_check::item::OwnedCheckItem,
    /// The `max_store_buffer` the run used; `None` for the default 4
    /// (FR-225).
    pub max_store_buffer: Option<u64>,
    /// The `max_messages` the run used; `None` runs with the default 4
    /// (FR-225).
    pub max_messages: Option<u64>,
    /// The `max_live_instances` the run used; `None` for the default 3
    /// (ADR-027 AE-4).
    pub max_live_instances: Option<u64>,
}
