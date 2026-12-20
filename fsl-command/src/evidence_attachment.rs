// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-310 evidence attachment for admitted source-backed native recordings.
//!
//! A discharge is graph support. It leaves the native disposition unchanged.

mod graph;
mod provision;

use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::CatalogCoded;
use fsl_foundation::{
    budget::{OutputAdmission, OutputAdmissionFailure},
    diagnostic::{CatalogCode, JsonPointer, Locus},
    source::provenance::RawSourceRef,
    RequestIndex,
};
use ix_trace_rs::implements;

use crate::command::{AnalyzeReadError, RunResult};

/// An original recording result and its owner-projected identities.
#[derive(Debug)]
pub struct RecordingAttachment<'result> {
    _result: &'result RunResult,
    names: RecordingNames,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct RecordingNames {
    pub(crate) source: String,
    pub(crate) package: String,
    pub(crate) subject: String,
    pub(crate) method_provider: String,
    pub(crate) run: String,
    pub(crate) artifact: String,
    pub(crate) claim: String,
}

impl<'result> RecordingAttachment<'result> {
    pub(crate) fn from_projection(result: &'result RunResult, names: RecordingNames) -> Self {
        Self {
            _result: result,
            names,
        }
    }

    /// The original admitted source document name.
    pub fn source(&self) -> &str {
        &self.names.source
    }
    /// The original emitted package name and lock.
    pub fn package(&self) -> &str {
        &self.names.package
    }
    /// The original claim occurrence and recording assessed root.
    pub fn subject(&self) -> &str {
        &self.names.subject
    }
    /// The original negotiated backend and capability.
    pub fn method_provider(&self) -> &str {
        &self.names.method_provider
    }
    /// The logical invocation item. Repeated executions of that item share this name.
    pub fn run(&self) -> &str {
        &self.names.run
    }
    /// The lowercase SHA-256 content identity of the original canonical outcome.
    pub fn artifact(&self) -> &str {
        &self.names.artifact
    }
    /// The original claim occurrence name.
    pub fn claim(&self) -> &str {
        &self.names.claim
    }
}

/// Why the original recording could not be bound.
#[derive(Debug, thiserror::Error)]
pub enum RecordingAttachmentError {
    /// The supplied result came from a different execution.
    #[error("recording item {item:?} belongs to another original session")]
    WrongSession {
        /// The selected invocation item.
        item: RequestIndex,
    },
    /// The original reader's admission, resource or cancellation failure.
    #[error(transparent)]
    Admission(#[from] AnalyzeReadError),
}

/// Caller-owned funding for one attachment check.
pub struct AttachmentBudget<'a> {
    /// Maximum encoded graph bytes.
    pub max_input_bytes: u64,
    /// Bounded cancellation and value semantics for the graph walk.
    pub bounds: &'a filament_exact::Bounds,
    /// Live storage owned by the graph walk.
    pub storage: &'a filament_exact::StorageBudget,
    /// Output preparation and retention.
    pub output: &'a mut OutputAdmission,
}

/// Attach the graph to the supplied original recording items.
///
/// The document identity moves into a refusal without allocating on a stop.
/// Original conflicts precede wire admission. The four FR-310 graph causes
/// precede local custody faults and are reported in document order.
///
/// # Errors
/// Returns the original stop or a typed framing, graph or custody refusal.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-310-AC-1", "FSpec-FR-310-AC-4")]
pub fn attach_evidence(
    bytes: &[u8],
    document: RawSourceRef,
    originals: &[RecordingAttachment<'_>],
    budget: AttachmentBudget<'_>,
) -> Result<EvidenceAttachmentResult, EvidenceAttachmentError> {
    graph::attach(bytes, document, originals, budget)
}

/// Owned FR-310 claims and their exact JCS result bytes.
#[derive(Debug)]
pub struct EvidenceAttachmentResult {
    claims: Vec<ClaimAttachment>,
    bytes: Vec<u8>,
}
impl EvidenceAttachmentResult {
    /// Every claim in name order.
    pub fn claims(&self) -> &[ClaimAttachment] {
        &self.claims
    }
    /// The complete canonical evidence-attachment-result/1 document.
    pub fn canonical_bytes(&self) -> &[u8] {
        &self.bytes
    }
    /// Move the checked claims and their canonical bytes to a consumer.
    pub fn into_parts(self) -> (Vec<ClaimAttachment>, Vec<u8>) {
        (self.claims, self.bytes)
    }
}

/// A claim identity in an attachment result.
#[derive(Debug, Eq, PartialEq)]
pub struct ClaimIdentity(String);
/// A decision identity in an attachment result.
#[derive(Debug, Eq, PartialEq)]
pub struct DecisionIdentity(String);
/// An evidence identity in an attachment result.
#[derive(Debug, Eq, PartialEq)]
pub struct EvidenceIdentity(String);

impl ClaimIdentity {
    /// Exact claim name.
    pub fn name(&self) -> &str {
        &self.0
    }
    /// Move the exact claim name to a consumer.
    pub fn into_name(self) -> String {
        self.0
    }
}
impl DecisionIdentity {
    /// Exact decision name.
    pub fn name(&self) -> &str {
        &self.0
    }
    /// Move the exact decision name to a consumer.
    pub fn into_name(self) -> String {
        self.0
    }
}
impl EvidenceIdentity {
    /// Exact evidence name.
    pub fn name(&self) -> &str {
        &self.0
    }
    /// Move the exact evidence name to a consumer.
    pub fn into_name(self) -> String {
        self.0
    }
}

/// The structural discharge status of one graph claim.
#[derive(Debug, Eq, PartialEq)]
pub enum ClaimAttachment {
    /// An independent support path and an attributed decision.
    Discharged {
        /// The claim.
        claim: ClaimIdentity,
        /// The deciding identity.
        decision: DecisionIdentity,
        /// Independent supporting identities ordered by name.
        evidence: Vec<EvidenceIdentity>,
    },
    /// An explicit unresolved claim.
    Unresolved {
        /// The claim.
        claim: ClaimIdentity,
        /// The first unmet support condition.
        reason: UnresolvedReason,
    },
}

/// The first unmet graph support condition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnresolvedReason {
    /// No independently produced evidence supports the claim.
    NoIndependentEvidence,
    /// No decision names the claim.
    NoDecision,
}

/// Why the attachment itself could not be read or completed.
#[derive(Debug, thiserror::Error)]
pub enum EvidenceAttachmentError {
    /// Strict JSON admission failed.
    #[error("invalid attachment JSON at {locus}: {source}")]
    Json {
        /// Original canonical reader error.
        source: filament_canonical::ReadError,
        /// Attachment document locus.
        locus: Locus,
    },
    /// The encoded graph was not canonical.
    #[error("noncanonical attachment at {locus}")]
    NotCanonical {
        /// Attachment document locus.
        locus: Locus,
    },
    /// The closed graph document has a malformed member.
    #[error("{cause:?} at {locus}")]
    Shape {
        /// Closed shape cause.
        cause: AttachmentShapeCause,
        /// Offending graph member.
        locus: Locus,
    },
    /// One of FSpec FR-310's graph causes.
    #[error(transparent)]
    Refused(#[from] EvidenceAttachmentRefusal),
    /// A graph name or association lacked a supplied original.
    #[error("{cause:?} at {locus}")]
    Unbound {
        /// Exact local custody cause.
        cause: AttachmentBindingCause,
        /// Offending graph member.
        locus: Locus,
    },
    /// One logical run had divergent original projections.
    #[error("originals {first} and {second} disagree on one logical run")]
    ConflictingOriginals {
        /// First supplied original position.
        first: usize,
        /// Later conflicting original position.
        second: usize,
    },
    /// The graph exceeds the caller's encoded limit.
    #[error("attachment at {locus} requires {actual} input bytes, bound {bound}")]
    InputLimit {
        /// Configured input-byte bound.
        bound: u64,
        /// Actual input length.
        actual: u128,
        /// Attachment document locus.
        locus: Locus,
    },
    /// A graph value or live-storage bound stopped the attachment.
    #[error("graph bounded execution at {locus}: {stop:?}")]
    GraphStop {
        /// The bound that stopped the walk.
        stop: filament_exact::Stop,
        /// Attachment document locus.
        locus: Locus,
    },
    /// The caller's output allowance stopped publication.
    #[error("output admission at {locus}: {denial:?}")]
    OutputLimit {
        /// First unpaid charge.
        denial: OutputAdmissionFailure,
        /// Attachment document locus.
        locus: Locus,
    },
    /// The caller stopped the attachment.
    #[error("attachment cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// A checked size or allocation failed.
    #[error("attachment allocation at {locus}")]
    Allocation {
        /// Attachment document locus.
        locus: Locus,
    },
    /// Encoding failed after admission.
    #[error(transparent)]
    Encode(#[from] filament_canonical::Error),
}

/// Why graph shape admission failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AttachmentShapeCause {
    /// Expected a JSON object.
    Object,
    /// Expected a JSON array.
    Array,
    /// Expected a JSON string.
    String,
    /// Empty string.
    EmptyString,
    /// A required field is absent.
    MissingMember,
    /// The closed object does not admit the field.
    UnknownMember,
    /// Unsupported attachment format.
    WrongFormat,
    /// Unsupported node kind.
    UnknownKind,
}

/// Why a protected graph identity or edge failed to bind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AttachmentBindingCause {
    /// The graph node has no matching supplied original.
    UnboundIdentity,
    /// Both endpoints exist but the association has no original owner.
    UnboundRelation,
}
impl AttachmentBindingCause {
    /// FSL's local refusal pair.
    pub const fn catalog_code(self) -> CatalogCode {
        CatalogCode::new(
            "invalid-request",
            match self {
                Self::UnboundIdentity => "unbound-evidence-identity",
                Self::UnboundRelation => "unbound-evidence-relation",
            },
        )
    }
}

/// The closed graph causes from FSpec FR-310.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvidenceAttachmentCause {
    /// An endpoint matches no graph node.
    UnknownIdentity,
    /// Endpoint kinds do not admit the relation.
    KindMismatch,
    /// A node identity was repeated.
    DuplicateIdentity,
    /// The relation is outside the closed vocabulary.
    UnsupportedRelation,
}
impl EvidenceAttachmentCause {
    const fn pair(self) -> CatalogCode {
        CatalogCode::new(
            "invalid_evidence_attachment",
            match self {
                Self::UnknownIdentity => "unknown-identity",
                Self::KindMismatch => "kind-mismatch",
                Self::DuplicateIdentity => "duplicate-identity",
                Self::UnsupportedRelation => "unsupported-relation",
            },
        )
    }
}

/// A graph refusal with its exact original artifact member.
#[derive(Debug, thiserror::Error)]
#[error("{cause:?} at {locus}")]
pub struct EvidenceAttachmentRefusal {
    cause: EvidenceAttachmentCause,
    locus: ArtifactMember,
}

#[derive(Debug)]
struct ArtifactMember(Locus);
impl std::fmt::Display for ArtifactMember {
    fn fmt(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(fmt)
    }
}

impl EvidenceAttachmentRefusal {
    /// FR-310 graph cause.
    pub fn cause(&self) -> EvidenceAttachmentCause {
        self.cause
    }
    /// RFC 6901 pointer of the offending member.
    pub fn member(&self) -> &JsonPointer {
        match &self.locus.0 {
            Locus::Artifact { pointer, .. } => pointer,
            _ => unreachable!("attachment refusals always carry an artifact locus"),
        }
    }
    /// Original artifact identity and member pointer.
    pub fn locus(&self) -> &Locus {
        &self.locus.0
    }
}
impl CatalogCoded for EvidenceAttachmentRefusal {
    fn catalog_code(&self) -> CatalogCode {
        self.cause.pair()
    }
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([(
            "member",
            self.member().as_str().to_owned(),
        )]))
    }
}

pub(crate) const CATALOG_PAIRS: &[CatalogCode] = &[
    EvidenceAttachmentCause::UnknownIdentity.pair(),
    EvidenceAttachmentCause::KindMismatch.pair(),
    EvidenceAttachmentCause::DuplicateIdentity.pair(),
    EvidenceAttachmentCause::UnsupportedRelation.pair(),
    AttachmentBindingCause::UnboundIdentity.catalog_code(),
    AttachmentBindingCause::UnboundRelation.catalog_code(),
];
