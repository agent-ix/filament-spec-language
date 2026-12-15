// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain recording-result data the protocol engine and the outcome document share.

use fsl_foundation::WorkflowInstanceKey;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use super::attempt_outcome::ConformanceAttemptOutcomeOutput;
use super::label::ItemLabel;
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

impl ConformanceRecoveryOutcome {
    /// Resolve the native lifecycle spelling shared by recordings and finish wrappers.
    #[ix_trace_rs::string_edge]
    #[implements("FR-217-AC-12", "FR-941-AC-9")]
    pub fn from_summary(outcome: &str) -> Option<Self> {
        match outcome {
            "untriggered" => Some(Self::Untriggered),
            "pending" => Some(Self::Pending),
            "recovered" => Some(Self::Recovered),
            "partially-recovered" => Some(Self::PartiallyRecovered),
            "unrecovered" => Some(Self::Unrecovered),
            _ => None,
        }
    }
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

/// The per-channel `max_messages` method bound a protocol run used.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceMessageBoundOutput {
    /// The configured bound (4 when unset).
    pub value: u64,
    /// Whether an offered send reached the bound.
    pub reached: bool,
}

/// The in-process replay result for a global-conformance counterexample.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceReplayOutput {
    /// Whether replay reproduced the claimed violation.
    pub reproduced: bool,
}

/// The joined FR-990 global result.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceGlobalOutput {
    /// The FSpec FR-360 result label.
    pub label: String,
    /// The basis of the result.
    pub basis: String,
    /// Whether the global result is complete success.
    pub complete: bool,
    /// The cause for an inconclusive or incomplete result.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cause: Option<String>,
}

/// One FR-890 projection result beside, and independent from, conformance.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceProjectionOutput {
    /// The role the projection is over.
    pub role: String,
    /// The projection's FSpec FR-360 result label.
    pub label: String,
    /// The projection's counterexample, when refuted.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<serde_json::Value>,
}

/// The extra FSpec FR-059 result members of a `global-conformance` item, over
/// the type its ordinary per-prefix member holds.
#[derive(Debug)]
pub struct ProtocolConformanceFrame<Prefix> {
    /// One result per protocol obligation.
    pub obligations: Vec<ConformanceObligationOutput>,
    /// The complete-global-conformance closure record.
    pub closure: ConformanceClosureOutput,
    /// The result joined from the obligations and closure.
    pub global: Option<ConformanceGlobalOutput>,
    /// Final native lifecycle summaries, absent when authority is unavailable.
    pub instance_recovery: Option<Vec<ConformanceInstanceRecoveryOutput>>,
    /// The protocol's per-channel `max_messages` bound and whether a send
    /// reached it, when the run has a channel (FR-225, FR-636).
    pub max_messages: Option<ConformanceMessageBoundOutput>,
    /// Per-role projection results, absent in recording mode.
    pub projections: Option<Vec<ConformanceProjectionOutput>>,
    /// The provisioned FR-737 recording identity, present in recording mode.
    pub recording: Option<ConformanceRecordingIdentity>,
    /// Whether the global counterexample replay reproduced its violation.
    pub replay: Option<ConformanceReplayOutput>,
    /// One assessment per observation prefix of an `incremental` recording
    /// assessment (FR-896).
    pub prefixes: Option<Vec<Prefix>>,
}

/// The ordinary prefix type of recording rows, which hold none.
#[derive(Clone, Copy, Debug, Serialize)]
pub enum NoPrefix {}

/// The raw rows of one recording assessment, before publication.
pub type RecordingConformanceOutput = ProtocolConformanceFrame<NoPrefix>;

impl RecordingConformanceOutput {
    /// These rows as an item's ordinary members, with no prefixes yet.
    pub fn into_ordinary<Prefix>(self) -> ProtocolConformanceFrame<Prefix> {
        ProtocolConformanceFrame {
            obligations: self.obligations,
            closure: self.closure,
            global: self.global,
            instance_recovery: self.instance_recovery,
            max_messages: self.max_messages,
            projections: self.projections,
            recording: self.recording,
            replay: self.replay,
            prefixes: None,
        }
    }
}

impl<Prefix: Serialize> Serialize for ProtocolConformanceFrame<Prefix> {
    #[implements("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-19")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.serialize_members(
            serializer,
            self.global.as_ref(),
            self.instance_recovery.as_deref(),
            None::<&()>,
        )
    }
}

impl<Prefix: Serialize> ProtocolConformanceFrame<Prefix> {
    /// Write the member table with the caller's `global`, `instance_recovery`
    /// and, when supplied, `prefixes` members in place of the frame's own.
    ///
    /// # Errors
    /// Returns the serializer's error.
    #[implements("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-19")]
    pub fn serialize_members<S: serde::Serializer, G: Serialize, P: Serialize>(
        &self,
        serializer: S,
        global: Option<&G>,
        summaries: Option<&[ConformanceInstanceRecoveryOutput]>,
        prefixes: Option<&P>,
    ) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut output = serializer.serialize_map(None)?;
        output.serialize_entry("obligations", &self.obligations)?;
        output.serialize_entry("closure", &self.closure)?;
        if let Some(global) = global {
            output.serialize_entry("global", global)?;
        }
        if let Some(summaries) = summaries {
            output.serialize_entry("instance_recovery", summaries)?;
        }
        if let Some(value) = &self.max_messages {
            output.serialize_entry("max_messages", value)?;
        }
        if let Some(value) = &self.projections {
            output.serialize_entry("projections", value)?;
        }
        if let Some(value) = &self.recording {
            output.serialize_entry("recording", value)?;
        }
        if let Some(value) = &self.replay {
            output.serialize_entry("replay", value)?;
        }
        if let Some(prefixes) = prefixes {
            output.serialize_entry("prefixes", prefixes)?;
        } else if let Some(value) = &self.prefixes {
            output.serialize_entry("prefixes", value)?;
        }
        output.end()
    }
}

/// The global members a recording publication shows.
#[derive(Clone, Copy, Debug)]
pub struct PublishedGlobal<'a> {
    /// The published label.
    pub label: &'a str,
    /// The published basis.
    pub basis: &'a str,
    /// Whether the published result is complete success.
    pub complete: bool,
    /// The published cause, when one is shown.
    pub cause: Option<&'a str>,
}

/// One published prefix: its original rows and the label it shows.
#[derive(Clone, Copy, Debug)]
pub struct PublishedPrefix<'a> {
    /// The prefix's original rows.
    pub rows: &'a RecordingConformanceOutput,
    /// The published label, absent for a refused request.
    pub label: Option<ItemLabel>,
}

/// What a recording publication shows, as its publisher above the engines
/// hands it to the engine's original-entry reader.
#[derive(Debug)]
pub struct PublishedRecording<'a, Prefixes> {
    /// The unchanged raw rows.
    pub rows: &'a RecordingConformanceOutput,
    /// The published per-instance recovery summaries.
    pub summaries: Option<&'a [ConformanceInstanceRecoveryOutput]>,
    /// The published global members.
    pub global: Option<PublishedGlobal<'a>>,
    /// The published prefixes, in order.
    pub prefixes: Option<Prefixes>,
}
