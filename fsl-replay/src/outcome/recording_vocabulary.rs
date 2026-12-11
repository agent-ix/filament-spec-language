// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain recording-result data the protocol engine and the outcome document share.

use fsl_foundation::WorkflowInstanceKey;
use serde::{Deserialize, Serialize};

use super::attempt_outcome::ConformanceAttemptOutcomeOutput;
use crate::shared_wire::LocatedReason;

/// The native lifecycle owner's unchanged five summary spellings.
#[derive(
    Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize, filament_canonical::FixedShape,
)]
#[serde(rename_all = "kebab-case")]
pub enum ConformanceRecoveryOutcome {
    /// No registration activated.
    Untriggered,
    /// An authentic activated registration still has its live thread.
    Pending,
    /// Every activated registration recovered.
    Recovered,
    /// Recovered and unsuccessful registrations coexist.
    PartiallyRecovered,
    /// Activated registrations exist and none recovered.
    Unrecovered,
}

/// One original workflow instance's final authoritative native summary.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize, filament_canonical::FixedShape)]
#[serde(deny_unknown_fields)]
pub struct ConformanceInstanceRecoveryOutput {
    /// The original runtime's exact authority-qualified opaque key.
    pub instance: WorkflowInstanceKey,
    /// The native lifecycle result, independent of attempt labels.
    pub outcome: ConformanceRecoveryOutcome,
}

/// Catalog causes for an invalid recording result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RecordingResultCause {
    /// A required member is absent.
    MissingMember,
    /// A closed subtree contains an undeclared member.
    UnknownMember,
    /// A present value violates its contract.
    InvalidValue,
}

impl RecordingResultCause {
    /// The catalog spelling, independent of display messages.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MissingMember => "missing-member",
            Self::UnknownMember => "unknown-member",
            Self::InvalidValue => "invalid-value",
        }
    }

    /// Every recording-result cause.
    pub const fn all() -> &'static [Self] {
        &[Self::MissingMember, Self::UnknownMember, Self::InvalidValue]
    }

    /// Resolve an exact catalog spelling.
    pub fn from_code(code: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|cause| cause.as_str() == code)
    }
}

impl std::fmt::Display for RecordingResultCause {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.as_str())
    }
}

/// The command-level identity under which a protocol recording was provisioned.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceRecordingIdentity {
    /// The authority that provisioned the recording.
    pub authority: String,
    /// The provisioned recording identity.
    pub identity: String,
}

/// One FR-990 verdict and its evidence.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceObligationOutput {
    /// Distinct original attempts; required, including empty, on compensation.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub attempt_outcomes: Option<Vec<ConformanceAttemptOutcomeOutput>>,
    /// The obligation's typed protocol identity.
    pub obligation: serde_json::Value,
    /// `satisfied`, `violated` or `pending`.
    pub verdict: String,
    /// The FSpec FR-059 cause of a violation, when one is reported.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cause: Option<String>,
    /// The basis for the decision.
    pub basis: String,
    /// The witness index or recording observations supporting a result.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness: Option<serde_json::Value>,
    /// FR-059 compensation ordering and retry violations, when any.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub violations: Vec<String>,
    /// FR-059 inputs still expected on an open compensation entry.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub awaiting: Vec<String>,
}

/// The independent FR-990 closure record.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceClosureOutput {
    /// `closed`, `open`, `incomplete` or `contradicted`.
    pub state: String,
    /// The complete set of closure premises.
    pub premises: Vec<serde_json::Value>,
    /// `engine` or `recording`.
    pub producer: String,
}

/// Why a complete `filament-outcome/1` document could not be read.
#[derive(Debug, thiserror::Error)]
pub enum OutcomeReadError {
    /// A new diagnostic stream lacks or contradicts actual caller context.
    #[error(transparent)]
    Diagnostics(#[from] crate::shared_wire::DiagnosticReadError),
    /// A closed recording subtree violates its result contract.
    #[error("invalid_result/{cause} at {pointer}")]
    Recording {
        /// Enclosing document/item location, separate from the entry pointer.
        locus: String,
        /// Stable catalog cause, separate from the enclosing item locus.
        cause: RecordingResultCause,
        /// Entry-relative RFC 6901 pointer.
        pointer: String,
    },
    /// The canonical JSON reader refused the input.
    #[error("invalid outcome JSON: {0}")]
    Canonical(#[from] filament_canonical::ReadError),
    /// The document could not be encoded as RFC 8785 JSON.
    #[error("invalid outcome JSON: {0}")]
    Encoding(#[from] fsl_foundation::canonical_json::CanonicalJsonError),
    /// The JSON value does not satisfy the published outcome schema.
    #[error("outcome schema violation at {0}")]
    Schema(LocatedReason),
    /// The embedded published schema could not be compiled.
    #[error("the published outcome schema could not be compiled: {0}")]
    SchemaDefinition(String),
    /// A typed document member could not be decoded.
    #[error("invalid outcome member at {path}: {source}")]
    Member {
        /// The failing member path.
        path: String,
        /// The JSON decoder error.
        #[source]
        source: serde_json::Error,
    },
}
