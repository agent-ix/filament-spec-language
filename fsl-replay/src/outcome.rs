// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286 (ADR-029 CB-4): the one `filament-outcome/1` JSON outcome document
//! every FSL lifecycle operation's outcome serializes to, and its one
//! serializer.
//!
//! A driver writes a document with a constructor over the operation's own
//! outcome ([`OutcomeDocument::from_parse`], [`OutcomeDocument::from_format`],
//! [`OutcomeDocument::from_check`],
//! [`OutcomeDocument::from_package`],
//! [`OutcomeDocument::from_replay`]), or, for the operations whose outcome
//! types live above this crate (`prove`, `analyze`, `monitor`), with
//! [`OutcomeDocument::settled`] over their items; [`OutcomeDocument::to_bytes`]
//! writes it. The CLI in machine mode writes exactly these bytes, so the
//! library and the CLI give one document for one request (FSpec
//! FR-300-AC-3).
//!
//! The serializer is pure: it runs no stage and reads no clock. The document
//! is a typed value, so its members are the types below, not keys inserted by
//! hand, and the same value serializes to the same bytes every time. Every
//! cause spelling is its typed cause's own. A proof item's label type has no
//! `undefined` member, so an undefined claim evaluation can only be written as
//! a `refuted` item with the `undefined-evaluation` cause and category
//! violation; the label `undefined` appears only as the category of a
//! non-proof evaluation outcome such as `execute`.

pub use crate::proof_result::RecordingObservationStorage;
pub mod accounting;
use filament_semantic_value::catalog::CatalogCoded;
mod attempt_outcome;
pub use attempt_outcome::ConformanceAttemptOutcomeOutput;
mod recording;
pub(crate) use recording::{is_recording_result_entry, is_recording_result_member};
pub use recording::{
    read_recording_result_entry, ConformanceInstanceRecoveryOutput, ConformanceRecoveryOutcome,
    RecordingResultCause,
};
mod counterexample;
mod proof_basis_funding;
mod refinement_replay;
pub(crate) use counterexample::{
    binding_wire, model_clause_wire, write_protocol_temporal, write_temporal, Derived,
    ProtocolWireKind,
};
pub use refinement_replay::{RefinementReplayOutput, RefinementReplayTarget};
pub mod hint;
pub(crate) use counterexample::protocol_step_members_with;
pub use counterexample::{
    assignments_wire, assignments_wire_with_enum_members, graph_evidence_wire,
    graph_evidence_wire_for_parameters, graph_undefined_occurrence, hyper_counterexample_wire,
    package_graph_undefined_occurrence, probabilistic_undefined_wire, probabilistic_wire,
    protocol_temporal_wire, read_model_counterexample_wire, read_protocol_counterexample,
    read_protocol_step, read_protocol_step_owned, read_task_temporal_counterexample,
    read_task_temporal_document, read_temporal_counterexample, read_temporal_counterexample_in,
    replay_model_trace_document, replay_task_product_trace, sampled_witness_wire, state_key_wire,
    task_product_transition_wire, task_source_transition_wire, task_temporal_wire,
    task_temporal_wire_with_queue_growth, task_transition_wire, temporal_wire,
    temporal_wire_from_initial, test_trace_wire, CounterexampleWireError, ModelCounterexampleWire,
    ProbabilisticValueSchema, ProtocolCounterexampleWire, ProtocolSubjectRead, ProtocolWire,
    ProtocolWireStep, ReadCounterexample, SampledSpelling, TaskProductCounterexampleDocument,
    TaskProductTraceReplayRefusal, TemporalCounterexampleReadRefusal, TraceAlphabet,
    WitnessDeclarations,
};

use crate::hybrid::{BoundDimension, SolverHorizon};
pub use crate::spine::{read_outcome_diagnostics, OutcomeDiagnosticRead};
use filament_exact::{CancelCause, Integer, NodeKey};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::location::ExpressionLocation;
use fsl_cst::format::FormatRefusal;
use fsl_foundation::diagnostic::{Code, Locus, RequestKind, StageFailure, Staged, Stopped};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::source::{SourceLabel, SourceReadCause};
use fsl_foundation::{LocatedSpan, RequestIndex};
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use serde::ser::{SerializeMap, SerializeStruct};
use serde::{Deserialize, Serialize, Serializer};
use std::collections::{BTreeMap, BTreeSet};

use crate::certificate::{CertificateLocus, CertificateRule};
use crate::model_check::settle::ResultLabel;
use crate::model_check::state_graph::WitnessSource;
use crate::proof_result::{
    Certification, CrossCheck, CrossCheckVerdict, DeclineCode, IncompleteCause, InconclusiveCause,
    InstanceBound, ProofBasis, ReportedInconclusiveCause, SettlementBasis, StaleIdentity,
    SymmetryBrokenCause, TerminalRecord, TerminalValue, UnavailabilityCause, WeakAccessFailure,
    PROOF_NOT_CERTIFIED_KIND,
};
use crate::result::{DisagreementCause, ReplayResult};
use crate::shared_wire::{StateLocus, TransitionIdentity};
use crate::spine::kernel_undefined_reason;
use crate::spine::{
    classify_clause_run, item_record, CallIncomplete, CallOutcome, CallRefusal, CheckedUnit,
    ClauseDisposition, ClauseRunReport, CompileRefusal, EmittedUnit, FrontEndFailure,
    ParsedUnitSource, ReasonWire, RunRefusal, SpineStage, TemporalUndefinedCause, TemporalVerdict,
};
use crate::statistical::{self, Decision, StatisticalVerdict};
use crate::ReplayRefusal;
use filament_semantic_value::fairness::PropertyForm;
use fsl_eval::temporal::UndefinedCause;

/// The format refusal projection consumed by the replay outcome facade.
///
/// This keeps the public facade signature in the replay vocabulary while the
/// conversion below preserves the formatter's typed diagnostic.
#[doc(hidden)]
pub struct FormatOutcomeRefusal {
    category: Category,
    diagnostic: OutcomeDiagnostic,
}

impl From<&FormatRefusal> for FormatOutcomeRefusal {
    fn from(refusal: &FormatRefusal) -> Self {
        let diagnostic = refusal.diagnostic();
        Self {
            category: diagnostic.code.category(),
            diagnostic: OutcomeDiagnostic::project_source_diagnostic(diagnostic),
        }
    }
}

/// The document's `format` member.
pub const OUTCOME_FORMAT: &str = fsl_foundation::wire_format::WireFormat::Outcome.as_str();
/// FR-286's published draft 2020-12 schema for `filament-outcome/1`.
pub const OUTCOME_SCHEMA_1: &str = include_str!("../schemas/filament-outcome-1.schema.json");

/// The library operation that produced the document (ADR-029 LC-1).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Operation {
    /// `parse`.
    Parse,
    /// `format`.
    Format,
    /// `select`.
    Select,
    /// `check`.
    Check,
    /// `check_fences`.
    CheckFences,
    /// `package`.
    Package,
    /// `execute`.
    Execute,
    /// `monitor`.
    Monitor,
    /// `analyze`.
    Analyze,
    /// `lower`.
    Lower,
    /// `generate`.
    Generate,
    /// `prove`.
    Prove,
    /// `replay`.
    Replay,
    /// `inspect`.
    Inspect,
    /// `render`.
    Render,
    /// `export`.
    Export,
}

/// An ADR-011 stage, the last one an operation reached.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum OutcomeStage {
    /// S0, source bytes.
    S0,
    /// S1, the lossless CST.
    S1,
    /// S2, parsed semantic forms.
    S2,
    /// I1, domain-package intake.
    I1,
    /// S3, the checked semantic graph.
    S3,
    /// S4, the linked checked package.
    S4,
    /// S5, contract IR.
    S5,
    /// S6a, reference execution.
    S6a,
    /// S6b, bounded proof.
    S6b,
    /// S6c, native model checking.
    S6c,
    /// S7, the typed witness.
    S7,
    /// S8, native replay.
    S8,
}

impl From<SpineStage> for OutcomeStage {
    fn from(stage: SpineStage) -> Self {
        match stage {
            SpineStage::Source => Self::S1,
            SpineStage::Forms => Self::S2,
            SpineStage::Intake | SpineStage::Compile => Self::I1,
            SpineStage::Assembly | SpineStage::Check => Self::S3,
            SpineStage::Emit => Self::S4,
        }
    }
}

/// An item's result label. The FR-331 terminal labels come from a terminal
/// record ([`ItemLabel::of`]) and never include `undefined`: an undefined
/// claim evaluation is `refuted` with the `undefined-evaluation` cause
/// ([`ItemCause::undefined_evaluation`]). `pending`, `indeterminate` and
/// `undefined` are the catalog's category labels (FR-286 "Monitor documents
/// from clause runs"), written only on an item whose category is that
/// category, which only a clause run gives
/// ([`OutcomeItem::from_clause_run`]).
#[derive(
    Clone, Copy, Debug, Eq, PartialEq, Serialize, serde::Deserialize, filament_canonical::FixedShape,
)]
#[serde(rename_all = "snake_case")]
pub enum ItemLabel {
    /// The claim was proved.
    Proved,
    /// The claim was tested, never promoted to proved.
    Tested,
    /// The claim does not hold.
    Refuted,
    /// The request was declined.
    Declined,
    /// No engine or backend supplies the claim.
    Unsupported,
    /// The run did not complete.
    Incomplete,
    /// Neither proved nor refuted, a vacuous proof included.
    Inconclusive,
    /// The tool failed.
    Failed,
    /// A completed statistical run's measurement (FR-192), never proof
    /// evidence.
    Measured,
    /// A clause still pending when its supplied trace ends (category
    /// pending).
    Pending,
    /// A clause whose finite-window evidence cannot decide it (category
    /// indeterminate).
    Indeterminate,
    /// A clause with insufficient data (category undefined, FR-283).
    Undefined,
}

impl ItemLabel {
    /// The result label `value` settles. A vacuous proof is `inconclusive`,
    /// never `proved`.
    #[implements("FR-069-AC-1")]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn of(value: &TerminalValue) -> Self {
        match value {
            TerminalValue::Shared(original) => Self::of(original.native_value()),
            TerminalValue::ProofView(view) => Self::of(view.original_value()),
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                ..
            }
            | TerminalValue::Inconclusive(_) => Self::Inconclusive,
            TerminalValue::Proved { .. } => Self::Proved,
            TerminalValue::Tested => Self::Tested,
            TerminalValue::Refuted => Self::Refuted,
            TerminalValue::Declined { .. } => Self::Declined,
            TerminalValue::Unsupported(_) => Self::Unsupported,
            TerminalValue::Incomplete(_) | TerminalValue::IncompleteShared(_) => Self::Incomplete,
            TerminalValue::Failed
            | TerminalValue::SpillStorageFailed(_)
            | TerminalValue::ToolFailed(_) => Self::Failed,
            TerminalValue::Measured(_) => Self::Measured,
        }
    }
}

/// Why a clause run is not an outcome item.
#[derive(Debug, thiserror::Error)]
pub enum ClauseRunNotAnItem {
    /// The run's category has no item: an evaluator fault fails the whole
    /// request (FR-283), and no clause run settles inconclusive.
    #[error("a clause run of category {} is not an outcome item", .0.as_str())]
    Category(Category),
    /// The run's clause-run record could not be written.
    #[error("the clause-run record could not be written: {0}")]
    Record(#[from] crate::spine::NativeRunResultError),
}

/// Why an `analyze` or `prove` record is not an outcome item (FR-286).
#[derive(Debug, thiserror::Error)]
pub enum OutcomeItemError {
    /// The actual request refused comparison of typed counterexample roots.
    #[error("counterexample root comparison stopped: {0:?}")]
    PathComparison(fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure),
    /// A `refuted` record arrived without its one `ItemCounterexample`.
    #[error("a refuted record needs its one counterexample")]
    MissingCounterexample,
    /// A protocol counterexample's request, backend, analysis key or assessed
    /// root differs from the original terminal record.
    #[error("protocol counterexample does not belong to the original item")]
    CounterexampleAssociation,
    /// A protocol counterexample's supplied body differs from its native evidence.
    #[error("protocol counterexample body differs from its native evidence")]
    CounterexampleBodyMismatch,
    /// The record's counterexample has no wire spelling.
    #[error(transparent)]
    Unspelled(#[from] CounterexampleWireError),
    /// The request's output owner refused incomplete-cause projection or encoding.
    #[error(transparent)]
    CauseProjection(#[from] crate::CauseCodecError),
}

/// The `type` of a `hybrid-trace` disagreement (FR-450 "Settlement").
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct HybridDisagreementType {
    #[serde(rename = "type")]
    kind: &'static str,
}

/// Why a replay settled inconclusive: its disagreement reason and the two
/// verdicts' categories.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ParityReason {
    reason: &'static str,
    /// A `hybrid-trace` reason's FR-450 disagreement: why exact replay did
    /// not reproduce the provider's counterexample.
    #[serde(skip_serializing_if = "Option::is_none")]
    disagreement: Option<HybridDisagreementType>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    replayed: Option<&'static str>,
}

impl ParityReason {
    /// Project the existing parity fields directly from their native cause.
    #[implements("FR-630-AC-14")]
    fn of(parity: &DisagreementCause) -> Self {
        Self {
            reason: parity.as_str(),
            disagreement: match parity {
                DisagreementCause::HybridTrace(disagreement) => Some(HybridDisagreementType {
                    kind: disagreement.as_str(),
                }),
                _ => None,
            },
            proved: parity.proved().map(|verdict| verdict.category().as_str()),
            replayed: parity.replayed().map(|verdict| verdict.category().as_str()),
        }
    }
}

/// A checked-package node id on the wire: the structural
/// `{"package", "path", "ordinal"}` object (FSpec FR-322), a path segment
/// being a string or a nested node id.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WireNode(NodeKey);

impl WireNode {
    pub(crate) fn of(key: &NodeKey) -> Self {
        Self(key.clone())
    }
}

impl WireNode {
    #[cfg(test)]
    pub(crate) fn into_key(self) -> NodeKey {
        self.0
    }
}

impl<'de> serde::Deserialize<'de> for WireNode {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        // `discard_node_json` drops the value iteratively, so a deep key
        // meets no recursion limit on the way out.
        let value = <serde_json::Value as serde::Deserialize>::deserialize(deserializer)?;
        let key = fsl_foundation::node_wire::node_key_from_json(&value);
        fsl_foundation::node_wire::discard_node_json(value);
        key.map(Self).map_err(serde::de::Error::custom)
    }
}

impl Serialize for WireNode {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let value = fsl_foundation::node_wire::node_key_to_json(&self.0)
            .map_err(serde::ser::Error::custom)?;
        let written = Serialize::serialize(&value, serializer);
        fsl_foundation::node_wire::discard_node_json(value);
        written
    }
}

/// A claim's checked-package `{node, occurrence}` locus on the wire (FSpec
/// FR-331's Locus); `node` is the claim's declaration `NodeRef`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireLocus {
    node: WireNode,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    occurrence: WireOccurrence,
}

/// A node occurrence's `{role, ordinal}`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireOccurrence {
    #[serde(deserialize_with = "read_occurrence_role")]
    role: String,
    ordinal: u64,
}

#[implements("FSpec-FR-331-AC-80")]
fn read_occurrence_role<'de, D: serde::Deserializer<'de>>(decoder: D) -> Result<String, D::Error> {
    let role = String::deserialize(decoder)?;
    if fsl_package::occurrence_role(&role).is_none() {
        return Err(serde::de::Error::custom("unknown FR-322 occurrence role"));
    }
    Ok(role)
}

impl WireLocus {
    #[implements("FR-069-AC-4")]
    pub(crate) fn diagnostic_payload_bytes<E>(
        &self,
        node_bytes: &mut impl FnMut(&NodeKey) -> Result<u128, E>,
    ) -> Result<u128, E> {
        Ok(node_bytes(&self.node.0)?
            .saturating_add(u128::try_from(self.occurrence.role.len()).unwrap_or(u128::MAX))
            .saturating_add(u128::try_from(std::mem::size_of::<Self>()).unwrap_or(u128::MAX)))
    }

    /// The occurrence this claim locus names, or `None` when its role is not
    /// `claim`. The one place the wire role spelling selects a claim.
    #[ix_trace_rs::string_edge]
    #[implements("FR-267-AC-40")]
    pub(crate) fn claim_key(&self) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
        (self.occurrence.role == "claim").then(|| {
            filament_semantic_value::provenance::OccurrenceKey::new(
                self.node.0.clone(),
                filament_exact::Origin::new(
                    filament_exact::Role::new("claim"),
                    self.occurrence.ordinal,
                ),
            )
        })
    }

    pub(crate) fn of(claim: &filament_semantic_value::provenance::OccurrenceKey) -> Self {
        Self::of_parts(claim.node(), claim.origin())
    }

    #[implements("FSpec-FR-331-AC-80")]
    pub(crate) fn of_parts(node: &NodeKey, origin: &filament_exact::Origin) -> Self {
        Self {
            node: WireNode::of(node),
            occurrence: WireOccurrence {
                role: origin.role().as_str().to_owned(),
                ordinal: origin.ordinal(),
            },
        }
    }
}

/// The FSpec FR-331 `{node, occurrence}` locus of `claim`, the spelling a
/// request item's `claim` member takes.
///
/// # Errors
///
/// When the node key has no wire spelling.
pub fn claim_locus_wire(
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<serde_json::Value, serde_json::Error> {
    serde_json::to_value(WireLocus::of(claim))
}

/// Why a certificate identity could not be represented on the wire.
#[derive(Debug)]
pub enum CertificateIdentityWireError {
    /// The source occurrence ordinal exceeds O-09's representable range.
    ObligationIdentity(fsl_package::ObligationIdentityError),
    /// The wire value could not be serialized.
    Json(serde_json::Error),
}

impl From<fsl_package::ObligationIdentityError> for CertificateIdentityWireError {
    fn from(error: fsl_package::ObligationIdentityError) -> Self {
        Self::ObligationIdentity(error)
    }
}

impl std::fmt::Display for CertificateIdentityWireError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ObligationIdentity(error) => std::fmt::Display::fmt(error, f),
            Self::Json(error) => std::fmt::Display::fmt(error, f),
        }
    }
}

impl std::error::Error for CertificateIdentityWireError {}

/// Write the FSpec certificate identity for a claim occurrence.
///
/// # Errors
///
/// Returns the typed O-09 ordinal error when the occurrence ordinal exceeds
/// `u32::MAX`, or the JSON serialization error for an invalid node key.
#[implements("FR-201-AC-87")]
pub fn certificate_identity_wire(
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    model: &str,
) -> Result<serde_json::Value, CertificateIdentityWireError> {
    #[derive(Serialize)]
    struct Identity<'a> {
        node_id: WireNode,
        model: &'a str,
        ordinal: u32,
    }
    let identity = crate::ObligationIdentity::from_claim_occurrence(claim)?;
    serde_json::to_value(Identity {
        node_id: WireNode::of(identity.node()),
        model,
        ordinal: identity.ordinal(),
    })
    .map_err(CertificateIdentityWireError::Json)
}

/// The value of an item cause's `limit` member.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum CauseLimit {
    Name(&'static str),
    Bytes(u64),
}

/// The FR-867 `where` member: a legacy textual position or a checked
/// expression location with its declaration and child path.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum ItemWhere {
    Text(String),
    Expression(serde_json::Value),
}

/// The diagnostic a disposition-settled item carries: its catalog code and
/// cause, and its `detail` keyed by FR-272 payload names (FSpec FR-331).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ItemDiagnostic {
    code: &'static str,
    /// The catalog cause; empty for a code FSpec FR-272 gives no cause
    /// (`malformed_wire`), which writes no `cause` member.
    #[serde(skip_serializing_if = "str::is_empty")]
    cause: &'static str,
    detail: ItemDiagnosticDetail,
}

// Existing ItemDiagnostic's wire stays one detail map. This private arm retains
// pre-funded recording metadata without creating a JSON Number after denial.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum ItemDiagnosticDetail {
    Ordinary(serde_json::Map<String, serde_json::Value>),
    Recording(RecordingHeaderDetail),
    #[serde(serialize_with = "shared_recording_detail")]
    Shared(RecordingDiagnostic),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RecordingHeaderDetail {
    values: [RecordingHeaderValue; 22],
    used: u32,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct RecordingHeaderValue {
    text: String,
    scalar: RecordingHeaderScalar,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RecordingHeaderScalar {
    Text,
    Unsigned(u128),
    Signed(i128),
    Bool(bool),
    Null,
    Static(&'static str),
}
impl Serialize for RecordingHeaderScalar {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Unsigned(value) => serializer.serialize_u128(*value),
            Self::Signed(value) => serializer.serialize_i128(*value),
            Self::Bool(value) => serializer.serialize_bool(*value),
            Self::Null => serializer.serialize_none(),
            Self::Static(value) => serializer.serialize_str(value),
            Self::Text => Err(serde::ser::Error::custom(
                "recording text uses its funded buffer",
            )),
        }
    }
}
impl Serialize for RecordingHeaderDetail {
    #[implements("FR-621-AC-42")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.used.count_ones() as usize))?;
        for (at, field) in RecordingHeaderStorage::FIELDS.iter().enumerate() {
            if self.used & (1 << at) == 0 {
                continue;
            }
            let value = &self.values[at];
            match value.scalar {
                RecordingHeaderScalar::Text => map.serialize_entry(field, &value.text)?,
                _ => map.serialize_entry(field, &value.scalar)?,
            }
        }
        map.end()
    }
}

impl ItemDiagnostic {
    /// The original disposition code.
    pub fn code(&self) -> &str {
        self.code
    }
    /// The original disposition cause.
    pub fn cause(&self) -> &str {
        self.cause
    }
    /// The actual stored disposition detail members.
    pub fn detail(&self) -> &serde_json::Map<String, serde_json::Value> {
        static EMPTY: std::sync::OnceLock<serde_json::Map<String, serde_json::Value>> =
            std::sync::OnceLock::new();
        match &self.detail {
            ItemDiagnosticDetail::Ordinary(fields) => fields,
            ItemDiagnosticDetail::Recording(_) | ItemDiagnosticDetail::Shared(_) => {
                EMPTY.get_or_init(serde_json::Map::new)
            }
        }
    }
}

/// The typed cause an item's terminal record carries: its FR-331 spelling in
/// `kind`, and the members that spelling names.
#[derive(Debug, Serialize)]
pub struct ItemCause {
    #[serde(skip_serializing_if = "Option::is_none")]
    kind: Option<&'static str>,
    /// A provider failure's FR-331 cause type.
    #[serde(rename = "type", skip_serializing_if = "Option::is_none")]
    provider_type: Option<&'static str>,
    /// The failed spill store.
    #[serde(skip_serializing_if = "Option::is_none")]
    store: Option<&'static str>,
    /// The failed spill operation.
    #[serde(rename = "operation", skip_serializing_if = "Option::is_none")]
    spill_operation: Option<&'static str>,
    /// The stable spill error category.
    #[serde(rename = "category", skip_serializing_if = "Option::is_none")]
    storage_category: Option<&'static str>,
    /// The spill segment, when named by the operation.
    #[serde(skip_serializing_if = "Option::is_none")]
    segment: Option<u64>,
    /// A `bounded-search-incomplete`, `idle-tail-undecided` or
    /// `route-unavailable` cause's reason.
    #[serde(rename = "reason", skip_serializing_if = "Option::is_none")]
    search_reason: Option<&'static str>,
    #[serde(rename = "where", skip_serializing_if = "Option::is_none")]
    at: Option<ItemWhere>,
    /// A `timed-form-shape` cause's claim: its checked-package
    /// `{declaration, occurrence}` (FR-498).
    #[serde(skip_serializing_if = "Option::is_none")]
    locus: Option<ItemLocus>,
    #[serde(skip_serializing_if = "Option::is_none")]
    code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cause: Option<String>,
    /// Owner-projected family fields for semantic incomplete causes.
    #[serde(skip_serializing_if = "Option::is_none")]
    fields: Option<serde_json::Value>,
    /// Canonical typed source path of a semantic incomplete cause.
    #[serde(skip_serializing_if = "Option::is_none")]
    value_path: Option<serde_json::Value>,
    /// The semantic-incomplete source occurrence index, when assigned.
    #[serde(skip_serializing_if = "Option::is_none")]
    occurrence_index: Option<usize>,
    /// A refusal's action-oriented explanation, when the source provides one.
    #[serde(skip_serializing_if = "Option::is_none")]
    message: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    parity: Option<ParityReason>,
    #[serde(skip_serializing_if = "Option::is_none")]
    depth: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    horizon: Option<SolverHorizon>,
    #[serde(skip_serializing_if = "Option::is_none")]
    jumps: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    exhaustive: Option<BTreeSet<BoundDimension>>,
    #[serde(
        serialize_with = "cancel_source",
        skip_serializing_if = "Option::is_none"
    )]
    source: Option<CancelCause>,
    /// A `hypotheses-not-established` cause's invariant clause node.
    #[serde(skip_serializing_if = "Option::is_none")]
    hypothesis: Option<WireNode>,
    /// A `hypotheses-not-established` cause's hypothesis item result.
    #[serde(skip_serializing_if = "Option::is_none")]
    result: Option<ItemLabel>,
    /// A `provider-answer-unconfirmed` cause's `premises` index.
    #[serde(skip_serializing_if = "Option::is_none")]
    premise: Option<u64>,
    /// A `proof-not-certified` cause's proof basis.
    #[serde(rename = "basis", skip_serializing_if = "Option::is_none")]
    proof_basis: Option<ProofBasisOutput>,
    /// A `proof-not-certified` cause's certification.
    #[serde(skip_serializing_if = "Option::is_none")]
    certification: Option<Certification>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rule: Option<CertificateRule>,
    #[serde(rename = "at", skip_serializing_if = "Option::is_none")]
    certificate_at: Option<crate::proof_result::SharedCertificateLocus>,
    /// The `limit` member: a limit's name, or a byte-limit `tool-failure`
    /// cause's configured maximum. One field, so the two cannot collide.
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<CauseLimit>,
    /// A `tool-failure` cause's FR-462 `defect`.
    #[serde(skip_serializing_if = "Option::is_none")]
    defect: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<u64>,
    /// A fixed-N statistical preflight stop's required sample count.
    #[serde(skip_serializing_if = "Option::is_none")]
    required: Option<String>,
    /// An `insufficient-data` cause's window count.
    #[serde(skip_serializing_if = "Option::is_none")]
    count: Option<u64>,
    /// An `insufficient-data` cause's `min_count`.
    #[serde(skip_serializing_if = "Option::is_none")]
    min_count: Option<u64>,
    /// The selected width of an inexact fingerprint search.
    #[serde(skip_serializing_if = "Option::is_none")]
    fingerprint_bits: Option<u8>,
    /// The run-specific HMAC key as 64 lowercase hexadecimal digits.
    #[serde(skip_serializing_if = "Option::is_none")]
    fingerprint_seed: Option<String>,
    /// Every canonical-key input occurrence counted by an inexact search.
    #[serde(skip_serializing_if = "Option::is_none")]
    fingerprint_key_inputs: Option<u64>,
    /// An accounting limit's attempted counter value, as a decimal string.
    #[serde(skip_serializing_if = "Option::is_none")]
    counter: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lower: Option<crate::proof_result::ExactRational>,
    #[serde(skip_serializing_if = "Option::is_none")]
    upper: Option<crate::proof_result::ExactRational>,
    #[serde(skip_serializing_if = "Option::is_none")]
    setting: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    boundary_states: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_depth: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reduction: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    form: Option<WireForm>,
    #[serde(skip_serializing_if = "Option::is_none")]
    population: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    initial: Option<u64>,
    /// The generator's moved keys, each `[from, to]`.
    #[serde(skip_serializing_if = "Option::is_none")]
    generator: Option<Vec<(String, String)>>,
    /// A `well-definedness-unchecked` cause's witness source per initial
    /// state, in initial-state order (FSpec FR-391).
    #[serde(skip_serializing_if = "Option::is_none")]
    sources: Option<Vec<WitnessSource>>,
    /// The EN-4 refusal an `unsupported-requested-capability` cause names
    /// (FR-192).
    #[serde(skip_serializing_if = "Option::is_none")]
    refusal: Option<&'static str>,
    /// A `cross-model-state` refusal's model names (FSpec FR-485-AC-20): the
    /// context model's, then each other model's the item reads.
    #[serde(skip_serializing_if = "Option::is_none")]
    models: Option<Vec<String>>,
    /// A `total-above-draw-range` cause's scaled total, as a decimal string
    /// (FR-189-AC-7).
    #[serde(skip_serializing_if = "Option::is_none")]
    total: Option<String>,
    /// A `memory-bound-reached` or `instance-bound-reached` cause's request
    /// member (FSpec FR-439, FR-428).
    #[serde(skip_serializing_if = "Option::is_none")]
    bound: Option<String>,
    /// An accounting limit's `filament.value.accounting/v1` field.
    #[serde(skip_serializing_if = "Option::is_none")]
    field: Option<&'static str>,
    /// A `memory-bound-reached` or `instance-bound-reached` cause's count of
    /// limited states.
    #[serde(skip_serializing_if = "Option::is_none")]
    states: Option<ItemCauseStates>,
    /// Every `weak-access-shape` failure, with its shape written as JSON.
    #[serde(skip_serializing_if = "Option::is_none")]
    failures: Option<Vec<ItemWeakAccessFailure>>,
    /// A `recovery-view` cause's template, by its qualified name.
    #[serde(skip_serializing_if = "Option::is_none")]
    predicate: Option<String>,
    /// An unsupported delay distribution's operation identity.
    #[serde(skip_serializing_if = "Option::is_none")]
    operation: Option<String>,
    /// The requested tagged identity of `stale-dependency`.
    #[serde(skip_serializing_if = "Option::is_none")]
    requested: Option<StaleIdentityWire>,
    /// The current tagged identity of `stale-dependency`.
    #[serde(skip_serializing_if = "Option::is_none")]
    recompiled: Option<StaleIdentityWire>,
    /// A `cross-check-disagreement` cause's cross-checking tool.
    #[serde(skip_serializing_if = "Option::is_none")]
    tool: Option<String>,
    /// A `cross-check-disagreement` cause's primary solver result.
    #[serde(skip_serializing_if = "Option::is_none")]
    primary: Option<CrossCheckVerdict>,
    /// A `cross-check-disagreement` cause's cross-check result.
    #[serde(skip_serializing_if = "Option::is_none")]
    cross_check: Option<CrossCheckVerdict>,
    /// The model state named by FR-331's probabilistic refusal causes.
    #[serde(skip_serializing_if = "Option::is_none")]
    state: Option<StateLocus>,
    /// `true` where `not-stochastic` names an idle tail, in `identity`'s place.
    #[serde(skip_serializing_if = "Option::is_none")]
    idle_tail: Option<bool>,
    /// The typed transition identity named by `not-stochastic`.
    #[serde(skip_serializing_if = "Option::is_none")]
    identity: Option<CauseTransition>,
    /// The complete drawn identity of a `not-markov` refusal.
    #[serde(skip_serializing_if = "Option::is_none")]
    transition: Option<CauseTransition>,
    /// The actual count of a `not-markov` draw's model post-states.
    #[serde(skip_serializing_if = "Option::is_none")]
    post_state_count: Option<u64>,
    /// The first two actual distinct model posts, or none for count zero.
    #[serde(skip_serializing_if = "Option::is_none")]
    post_states: Option<Vec<StateLocus>>,
    /// A clause run's FR-501 indeterminate reason, in the result report's
    /// own spelling; it supplies the cause's `kind`.
    #[serde(flatten)]
    reason: Option<ReasonWire>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum ItemLocus {
    Claim(WireLocus),
    Outcome(OutcomeLocus),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum CauseTransition {
    Native(TransitionIdentity<'static>),
    Backend(crate::ReferenceOutput),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum VerdictOutput {
    Native(serde_json::Value),
    Instance(StateGraphInstance),
    Backend(crate::ReferenceOutput),
}

#[derive(Clone, Debug, Serialize)]
#[serde(untagged)]
enum ProofBasisOutput {
    Native(Box<ProofBasis>),
    Funded(std::sync::Arc<proof_basis_funding::FundedBasis>),
    SharedSource(
        #[serde(serialize_with = "serialize_shared_proof_basis")] std::sync::Arc<TerminalValue>,
    ),
    Backend(crate::ReferenceOutput),
}

enum BasisPreparation {
    Legacy,
    Funded(Option<ProofBasisOutput>),
}

impl BasisPreparation {
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn for_record(
        record: &TerminalRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, crate::CauseCodecError> {
        let owned = match record.value() {
            TerminalValue::Proved { basis, .. }
                if ItemLabel::of(record.value()) == ItemLabel::Proved
                    && record.backend_basis().is_none()
                    && record.storage_value().proof_source().is_none() =>
            {
                Some(basis)
            }
            TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified {
                basis: Some(basis),
                ..
            }) => Some(basis.as_ref()),
            _ => None,
        };
        Ok(Self::Funded(
            owned
                .map(|basis| proof_basis_funding::project(basis, owner))
                .transpose()?,
        ))
    }

    fn take_or_legacy(&mut self, basis: &ProofBasis) -> ProofBasisOutput {
        match self {
            Self::Legacy => ProofBasisOutput::Native(Box::new(basis.clone())),
            Self::Funded(prepared) => prepared
                .take()
                .expect("the funded canonical builder prepared this owned proof basis"),
        }
    }
}

/// Reuse the native basis serializer while borrowing its admitted source.
#[implements("FSpec-FR-331-AC-87", "FR-1052-AC-5")]
fn serialize_shared_proof_basis<S: serde::Serializer>(
    source: &std::sync::Arc<TerminalValue>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    source
        .proof_basis()
        .ok_or_else(|| serde::ser::Error::custom("the retained source is not a proof"))?
        .serialize(serializer)
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum ItemCauseStates {
    Count(u64),
    Cycle(Vec<String>),
}

/// FSpec FR-181's task-transition identity.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaskTransitionWire {
    #[serde(rename = "type")]
    kind: TaskTransitionTag,
    action: TaskActionWire,
    taskset: String,
    task: String,
    job: u64,
    slot: u64,
    generation: u64,
    release: TransitionIdentity<'static>,
    #[serde(deserialize_with = "Option::deserialize")]
    source_transition: Option<TransitionIdentity<'static>>,
    demand: serde_json::Value,
    jitter: serde_json::Value,
    deadline: serde_json::Value,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    priority: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    budget_delta: Option<serde_json::Value>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum TaskTransitionTag {
    TaskTransition,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum TaskActionWire {
    Activate,
    Release,
    Dispatch,
    Preempt,
    Resume,
    Complete,
    BudgetChange,
    DeadlineMiss,
}

fn task_rational(value: &filament_exact::Rational) -> serde_json::Value {
    serde_json::json!({
        "numerator": value.numerator().to_string(),
        "denominator": value.denominator().to_string(),
    })
}

impl From<&crate::TaskTransitionIdentity> for TaskTransitionWire {
    fn from(identity: &crate::TaskTransitionIdentity) -> Self {
        use crate::TaskTransitionAction as Action;
        let action = match identity.action {
            Action::Activate => TaskActionWire::Activate,
            Action::Release => TaskActionWire::Release,
            Action::Dispatch => TaskActionWire::Dispatch,
            Action::Preempt => TaskActionWire::Preempt,
            Action::Resume => TaskActionWire::Resume,
            Action::Complete => TaskActionWire::Complete,
            Action::BudgetChange => TaskActionWire::BudgetChange,
            Action::DeadlineMiss => TaskActionWire::DeadlineMiss,
        };
        Self {
            kind: TaskTransitionTag::TaskTransition,
            action,
            taskset: identity.task_set.clone(),
            task: identity.task.clone(),
            job: identity.job,
            slot: identity.slot,
            generation: identity.generation,
            release: TransitionIdentity::owned(identity.release.clone()),
            source_transition: identity
                .source_transition
                .as_ref()
                .cloned()
                .map(TransitionIdentity::owned),
            demand: task_rational(&identity.demand),
            jitter: task_rational(&identity.jitter),
            deadline: task_rational(&identity.deadline),
            priority: identity.priority,
            budget_delta: identity.budget_delta.as_ref().map(task_rational),
        }
    }
}

/// A stale identity on the terminal wire. The explicit discriminator keeps
/// the identity kinds distinct while sharing one cause shape.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
enum StaleIdentityWire {
    Refinement { name: String },
}

impl From<&StaleIdentity> for StaleIdentityWire {
    fn from(identity: &StaleIdentity) -> Self {
        match identity {
            StaleIdentity::Refinement(name) => Self::Refinement { name: name.clone() },
        }
    }
}

/// One `weak-access-shape` failure in an item cause.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct ItemWeakAccessFailure {
    site: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    transition: Option<String>,
    #[serde(serialize_with = "raw_json")]
    shape: Option<String>,
}

impl From<&WeakAccessFailure> for ItemWeakAccessFailure {
    fn from(failure: &WeakAccessFailure) -> Self {
        Self {
            site: failure.site.clone(),
            transition: failure.transition.clone(),
            shape: Some(failure.shape.clone()),
        }
    }
}

/// `text`, canonical JSON, written as the JSON value it spells; text that is
/// not JSON fails the serialization.
fn raw_json<S: Serializer>(text: &Option<String>, serializer: S) -> Result<S::Ok, S::Error> {
    match text {
        Some(text) => serde_json::value::RawValue::from_string(text.clone())
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer),
        None => serializer.serialize_none(),
    }
}

/// A property form on the outcome wire, spelled as filament-semantic-value
/// FR-121 spells it: a string for the four fieldless forms and
/// `{"refinement":{"liveness":<bool>}}` for a refinement, which keeps its own
/// identity and its liveness flag.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum WireForm {
    Named(&'static str),
    Refinement { refinement: RefinementForm },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct RefinementForm {
    liveness: bool,
}

fn wire_form(form: PropertyForm) -> WireForm {
    match form {
        PropertyForm::ReachableInvariant => WireForm::Named("reachable-invariant"),
        PropertyForm::BoundedMltl => WireForm::Named("bounded-mltl"),
        PropertyForm::Safety => WireForm::Named("safety"),
        PropertyForm::Liveness => WireForm::Named("liveness"),
        PropertyForm::Refinement { liveness } => WireForm::Refinement {
            refinement: RefinementForm { liveness },
        },
    }
}

fn cancel_source<S: Serializer>(
    source: &Option<CancelCause>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    match source {
        Some(source) => serializer.serialize_str(cancel_source_text(*source)),
        None => serializer.serialize_none(),
    }
}

impl ItemCause {
    fn kind(kind: &'static str) -> Self {
        Self {
            kind: Some(kind),
            provider_type: None,
            store: None,
            spill_operation: None,
            storage_category: None,
            segment: None,
            search_reason: None,
            at: None,
            locus: None,
            code: None,
            cause: None,
            fields: None,
            value_path: None,
            occurrence_index: None,
            message: None,
            parity: None,
            depth: None,
            horizon: None,
            jumps: None,
            exhaustive: None,
            source: None,
            rule: None,
            hypothesis: None,
            result: None,
            premise: None,
            proof_basis: None,
            certification: None,
            certificate_at: None,
            limit: None,
            defect: None,
            value: None,
            required: None,
            count: None,
            min_count: None,
            fingerprint_bits: None,
            fingerprint_seed: None,
            fingerprint_key_inputs: None,
            counter: None,
            lower: None,
            upper: None,
            setting: None,
            boundary_states: None,
            max_depth: None,
            reduction: None,
            form: None,
            population: None,
            initial: None,
            generator: None,
            sources: None,
            refusal: None,
            models: None,
            total: None,
            bound: None,
            field: None,
            states: None,
            failures: None,
            predicate: None,
            operation: None,
            requested: None,
            recompiled: None,
            state: None,
            idle_tail: None,
            identity: None,
            transition: None,
            post_state_count: None,
            post_states: None,
            tool: None,
            primary: None,
            cross_check: None,
            reason: None,
        }
    }

    /// The claim's evaluation was undefined at `at`, for `cause`: the item
    /// is refuted, category violation (FR-281, FR-283).
    pub fn undefined_evaluation(at: impl Into<String>, cause: impl Into<String>) -> Self {
        Self {
            at: Some(ItemWhere::Text(at.into())),
            cause: Some(cause.into()),
            ..Self::kind("undefined-evaluation")
        }
    }

    fn undefined_evaluation_at(location: &ExpressionLocation, cause: impl Into<String>) -> Self {
        Self {
            at: Some(ItemWhere::Expression(
                crate::result::expression_location_json(location),
            )),
            cause: Some(cause.into()),
            ..Self::kind("undefined-evaluation")
        }
    }

    #[implements("FR-290-AC-16")]
    #[implements("FR-127-AC-20", "FR-940-AC-61")]
    #[implements("FR-630-AC-14")]
    fn inconclusive(cause: &ReportedInconclusiveCause) -> Self {
        Self::inconclusive_with_basis(cause, &mut BasisPreparation::Legacy)
    }

    fn inconclusive_with_basis(
        cause: &ReportedInconclusiveCause,
        preparation: &mut BasisPreparation,
    ) -> Self {
        let mut item = Self::kind(cause.as_str());
        match cause {
            ReportedInconclusiveCause::Cause(InconclusiveCause::CrossCheckDisagreement {
                tool,
                primary,
                cross_check,
            }) => {
                item.tool = Some(tool.clone());
                item.primary = Some(*primary);
                item.cross_check = Some(*cross_check);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::CertificateRejected {
                rule,
                at,
            }) => {
                item.rule = Some(*rule);
                item.certificate_at = Some(at.clone());
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::InsufficientData {
                count,
                min_count,
            }) => {
                item.count = Some(*count);
                item.min_count = Some(*min_count);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits,
                fingerprint_seed,
                fingerprint_key_inputs,
            }) => {
                item.fingerprint_bits = Some(*fingerprint_bits);
                item.fingerprint_seed = Some(hex_bytes(fingerprint_seed));
                item.fingerprint_key_inputs = Some(*fingerprint_key_inputs);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::HypothesesNotEstablished {
                hypothesis,
                result,
            }) => {
                item.hypothesis = Some(WireNode::of(hypothesis));
                item.result = Some(*result);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::ProviderAnswerUnconfirmed {
                premise,
            }) => {
                item.premise = Some(*premise);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::ProofNotCertified {
                basis,
                certification,
            }) => {
                item.proof_basis = basis.as_ref().map(|basis| preparation.take_or_legacy(basis));
                item.certification = Some(*certification);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::RetainedProofNotCertified(proof)) => {
                item.proof_basis = Some(ProofBasisOutput::SharedSource(std::sync::Arc::clone(proof.source())));
                item.certification = Some(proof.certification());
            }
            ReportedInconclusiveCause::Cause(
                InconclusiveCause::BoundReached { depth }
                | InconclusiveCause::InductionNotClosed { depth },
            ) => {
                item.depth = Some(*depth);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::InsufficientHorizon {
                horizon,
                jumps,
                exhaustive,
            }) => {
                item.horizon = Some(horizon.clone());
                item.jumps = Some(*jumps);
                item.exhaustive = Some(exhaustive.clone());
            }
            ReportedInconclusiveCause::Cause(
                InconclusiveCause::UndecidedSuccessor
                | InconclusiveCause::OpenHistory
                | InconclusiveCause::NoInitialState
                | InconclusiveCause::NoInstance
                | InconclusiveCause::TemporalPending
                | InconclusiveCause::TemporalIndeterminate
                | InconclusiveCause::KaniVacuousProof
                | InconclusiveCause::RefutedIgnoringConstraints
                | InconclusiveCause::MatchUndetermined
                | InconclusiveCause::VacuousMatch
                | InconclusiveCause::MappingUndetermined
                | InconclusiveCause::ProtocolAssumptionNotEstablished(_)
                | InconclusiveCause::SufficientTestFailed
                | InconclusiveCause::NoAdmittedBehaviour
                | InconclusiveCause::LassoNotConcretized
                | InconclusiveCause::SolverInconclusive { .. }
                // Planner-only causes: the planner result writes their payload.
                | InconclusiveCause::PremiseUnproved { .. }
                | InconclusiveCause::TransferNotPreserving { .. }
                | InconclusiveCause::ProtocolAnalysis(_),
            ) => {}
            ReportedInconclusiveCause::Cause(InconclusiveCause::ReductionNotPreserving {
                reduction,
                form,
            }) => {
                item.reduction = Some(reduction.as_str());
                item.form = Some(wire_form(*form));
            }
            ReportedInconclusiveCause::Cause(
                InconclusiveCause::StateGraphReductionNotPreserving { reduction, form },
            ) => {
                item.reduction = Some(reduction.as_str());
                item.form = Some(WireForm::Named(form.as_str()));
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::SymmetryBroken {
                population,
                cause: SymmetryBrokenCause::InitialStatesNotClosed { initial, generator },
            }) => {
                item.population = Some(population.node.clone());
                item.initial = Some(*initial);
                item.generator = Some(
                    generator
                        .maps()
                        .values()
                        .flatten()
                        .map(|(from, to)| (from.clone(), to.clone()))
                        .collect(),
                );
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::ConstraintReached {
                boundary_states,
            }) => {
                item.boundary_states = Some(*boundary_states);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::ReductionHorizon { max_depth }) => {
                item.max_depth = Some(*max_depth);
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::MemoryBoundReached {
                bound,
                states,
            }) => {
                item.bound = Some(bound.member.as_str().to_owned());
                item.value = Some(bound.value);
                item.states = Some(ItemCauseStates::Count(*states));
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::InstanceBoundReached {
                bound,
                states,
            }) => {
                item.bound = Some(InstanceBound::MEMBER.to_owned());
                item.value = Some(bound.value);
                item.states = Some(ItemCauseStates::Count(*states));
            }
            ReportedInconclusiveCause::KaniVacuousProof => {}
            ReportedInconclusiveCause::Cause(InconclusiveCause::ReplayParity(parity)) => {
                item.parity = Some(ParityReason::of(parity));
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::RetainedRefinementReplayParity(
                retained,
            )) => {
                item.parity = Some(ParityReason::of(retained.cause()));
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::ReplayRefused(code)) => {
                item.code = Some(code.as_str().to_owned());
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::ReplayRefusedAtBound {
                code,
                cause,
                setting,
                exceeded,
            }) => {
                item.code = Some(code.as_str().to_owned());
                item.cause = Some((*cause).to_owned());
                item.setting = Some(setting);
                item.bound = Some(exceeded.bound.to_string());
                item.message = Some(exceeded.to_string());
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::ReplayRefusedAtLimit {
                code,
                limit,
            }) => {
                item.code = Some(code.as_str().to_owned());
                item.cause = Some(limit.kind().catalog_cause().to_owned());
                item.setting = Some(limit.setting().name());
                item.bound = Some(limit.configured_bound().to_string());
                item.message = Some(
                    limit
                        .render(fsl_foundation::diagnostic::RequestKind::Replay)
                        .to_string(),
                );
            }
            ReportedInconclusiveCause::Cause(InconclusiveCause::StaleDependency {
                requested,
                recompiled,
            }) => {
                item.requested = Some(requested.into());
                item.recompiled = Some(recompiled.into());
            }
            // The kind alone: the claim identity and outcome stay on the
            // typed cause, which holds them for the caller.
            ReportedInconclusiveCause::Cause(InconclusiveCause::ScalarAgrees(_)) => {}
            ReportedInconclusiveCause::Cause(InconclusiveCause::WellDefinednessUnchecked {
                sources,
            }) => {
                item.sources = Some(sources.clone());
            }
        }
        item
    }
}

impl ItemCause {
    /// The original cause kind.
    pub fn kind_name(&self) -> Option<&str> {
        self.kind
    }
    /// The original provider failure type.
    pub fn provider_type(&self) -> Option<&str> {
        self.provider_type
    }
    /// The original native catalog code.
    pub fn native_code(&self) -> Option<&str> {
        self.code.as_deref()
    }
    /// The original native catalog cause.
    pub fn native_cause(&self) -> Option<&str> {
        self.cause.as_deref()
    }
    /// The actual stored family fields.
    pub fn fields(&self) -> Option<&serde_json::Value> {
        self.fields.as_ref()
    }
    /// The actual stored source path.
    pub fn value_path(&self) -> Option<&serde_json::Value> {
        self.value_path.as_ref()
    }
    /// The original source occurrence.
    pub fn occurrence_index(&self) -> Option<usize> {
        self.occurrence_index
    }
    /// The original cancellation source.
    pub fn cancellation_source(&self) -> Option<CancelCause> {
        self.source
    }
    /// The original named limit.
    pub fn limit_name(&self) -> Option<&str> {
        match self.limit? {
            CauseLimit::Name(name) => Some(name),
            CauseLimit::Bytes(_) => None,
        }
    }
    /// The original byte limit.
    pub fn limit_bytes(&self) -> Option<u64> {
        match self.limit? {
            CauseLimit::Bytes(bytes) => Some(bytes),
            CauseLimit::Name(_) => None,
        }
    }
    /// The original attempted or observed value.
    pub fn value(&self) -> Option<u64> {
        self.value
    }
    /// The original accounting field.
    pub fn field(&self) -> Option<&str> {
        self.field
    }
    /// The original setting name.
    pub fn setting(&self) -> Option<&str> {
        self.setting
    }
    /// The original counter spelling.
    pub fn counter(&self) -> Option<&str> {
        self.counter.as_deref()
    }
    /// The original bound spelling.
    pub fn bound(&self) -> Option<&str> {
        self.bound.as_deref()
    }
    /// The original search reason.
    pub fn search_reason(&self) -> Option<&str> {
        self.search_reason
    }
    /// The original tool-failure defect.
    pub fn defect(&self) -> Option<&str> {
        self.defect
    }
    /// The original exploration depth.
    pub fn depth(&self) -> Option<u64> {
        self.depth
    }
    /// The original boundary-state count.
    pub fn boundary_states(&self) -> Option<u64> {
        self.boundary_states
    }
    /// The original window count and required count.
    pub fn window_counts(&self) -> (Option<u64>, Option<u64>) {
        (self.count, self.min_count)
    }
    /// The original required-sample spelling.
    pub fn required(&self) -> Option<&str> {
        self.required.as_deref()
    }
    /// The original lower endpoint.
    pub fn lower(&self) -> Option<&crate::ExactRational> {
        self.lower.as_ref()
    }
    /// The original upper endpoint.
    pub fn upper(&self) -> Option<&crate::ExactRational> {
        self.upper.as_ref()
    }
    /// The original text position.
    pub fn text_position(&self) -> Option<&str> {
        match self.at.as_ref()? {
            ItemWhere::Text(text) => Some(text),
            ItemWhere::Expression(_) => None,
        }
    }
    /// The actual stored expression position.
    pub fn expression_position(&self) -> Option<&serde_json::Value> {
        match self.at.as_ref()? {
            ItemWhere::Expression(value) => Some(value),
            ItemWhere::Text(_) => None,
        }
    }
    /// The original claim locus.
    pub fn claim_locus(&self) -> Option<&WireLocus> {
        match self.locus.as_ref()? {
            ItemLocus::Claim(value) => Some(value),
            ItemLocus::Outcome(_) => None,
        }
    }
    /// The original outcome locus.
    pub fn outcome_locus(&self) -> Option<&OutcomeLocus> {
        match self.locus.as_ref()? {
            ItemLocus::Outcome(value) => Some(value),
            ItemLocus::Claim(_) => None,
        }
    }
}

/// Most outcome items retain the existing nullable cause member. A request
/// disposition's unsupported item instead carries a diagnostic and omits
/// cause entirely (FR-286, FSpec FR-331).
#[derive(Debug, Serialize)]
#[serde(untagged)]
enum ItemCauseMember {
    Present { cause: Option<Box<ItemCause>> },
    Omitted {},
}

/// The `{type: "instance", parameter, key}` binding that names the claim
/// instance a state-graph item rests on (FR-621-AC-24, FR-628-AC-4), and
/// that each FSpec FR-393 evidence arm carries. The one writer of that wire
/// shape: `key` is the bound object's reference in typed canonical form, and
/// both members are null for a clause with no object parameter.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StateGraphInstance {
    #[serde(rename = "type")]
    kind: InstanceTag,
    // Both members are written, and read as present, when `null`.
    #[serde(deserialize_with = "Option::deserialize")]
    parameter: Option<String>,
    #[serde(deserialize_with = "Option::deserialize")]
    key: Option<serde_json::Value>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum InstanceTag {
    Instance,
}

impl StateGraphInstance {
    /// The binding of the claim parameter `parameter` to the object `over`.
    ///
    /// # Errors
    ///
    /// [`CounterexampleWireError`] for a reference with no spelling.
    #[implements("FR-628-AC-4")]
    pub fn new(
        parameter: Option<&str>,
        over: Option<&filament_exact::ObjectReference>,
    ) -> Result<Self, CounterexampleWireError> {
        Ok(Self {
            kind: InstanceTag::Instance,
            parameter: parameter.map(str::to_owned),
            key: over.map(counterexample::typed_reference).transpose()?,
        })
    }

    /// The bound object parameter, `None` for a clause with none.
    pub fn parameter(&self) -> Option<&str> {
        self.parameter.as_deref()
    }

    /// The bound object in typed canonical form.
    pub fn key(&self) -> Option<&serde_json::Value> {
        self.key.as_ref()
    }
}

/// One prepared native Document diagnostic, shared by the original terminal
/// and every existing item/failure writer. This handle carries no evidence.
#[derive(Clone, Debug)]
pub struct RecordingDocumentDiagnostics(
    std::sync::Arc<std::sync::OnceLock<Vec<OutcomeDiagnostic>>>,
);
impl RecordingDocumentDiagnostics {
    fn values(&self) -> &[OutcomeDiagnostic] {
        self.0
            .get()
            .expect("only finalized document diagnostics are published")
    }
    pub(crate) fn catalog(&self) -> filament_semantic_value::catalog::CatalogCode {
        let original = self.values().first().expect("one original diagnostic");
        original
            .recording
            .as_ref()
            .expect("original recording diagnostic")
            .catalog()
    }
}
impl PartialEq for RecordingDocumentDiagnostics {
    fn eq(&self, other: &Self) -> bool {
        self.values() == other.values()
    }
}
impl Eq for RecordingDocumentDiagnostics {}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ItemDiagnostics {
    ordinary: Vec<OutcomeDiagnostic>,
    recording: Option<RecordingDocumentDiagnostics>,
}
impl ItemDiagnostics {
    fn empty() -> Self {
        Self {
            ordinary: Vec::new(),
            recording: None,
        }
    }
    fn from_recording(recording: Option<RecordingDocumentDiagnostics>) -> Self {
        Self {
            ordinary: Vec::new(),
            recording,
        }
    }
    fn is_empty(&self) -> bool {
        self.ordinary.is_empty()
            && self
                .recording
                .as_ref()
                .is_none_or(|value| value.values().is_empty())
    }
}
impl Serialize for ItemDiagnostics {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let recorded = self
            .recording
            .as_ref()
            .map_or(&[][..], |value| value.values());
        let mut items = serializer.serialize_seq(Some(self.ordinary.len() + recorded.len()))?;
        for diagnostic in self.ordinary.iter().chain(recorded) {
            items.serialize_element(diagnostic)?;
        }
        items.end()
    }
}

/// Bounded preparation of the existing Document locus and diagnostic array.
/// Actual labels/paths are copied before the prefix; actual pointer text is
/// filled into its already admitted buffer only once its refusal exists.
#[derive(Debug)]
pub struct RecordingDocumentDiagnosticStorage {
    document: RawSourceRef,
    recording_path: Option<String>,
    invocation_path: Option<String>,
    pointer: String,
    message: String,
    values: Vec<OutcomeDiagnostic>,
    cell: std::sync::Arc<std::sync::OnceLock<Vec<OutcomeDiagnostic>>>,
}
impl RecordingDocumentDiagnosticStorage {
    #[implements("FR-895-AC-58", "FR-990-AC-20")]
    pub fn prepare<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        authority: &str,
        identity: &str,
        recording_path: Option<&str>,
        invocation_path: Option<&str>,
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, crate::NativeProtocolPrefixRefusal> {
        use crate::NativeProtocolPrefixRefusal as P;
        use filament_contract_model::NativeJoinChargeKind as Kind;
        let mut own = |text: &str| -> Result<String, P> {
            crate::protocol_analysis::admit_native_protocol_charge(
                system,
                original,
                cancel,
                Kind::Work,
                text.len() as u128,
                locus,
            )?;
            crate::protocol_analysis::admit_native_protocol_charge(
                system,
                original,
                cancel,
                Kind::Storage,
                text.len() as u128,
                locus,
            )?;
            let mut owned = String::new();
            owned.try_reserve_exact(text.len()).map_err(|_| {
                P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_eval::simulation::EncodingRefusal::Allocation {
                        requested: text.len(),
                    },
                ))
            })?;
            owned.push_str(text);
            Ok(owned)
        };
        let document = RawSourceRef::new(own(authority)?, own(identity)?)
            .map_err(|_| P::Fault("original recording reference was not admitted"))?;
        let recording_path = recording_path.map(&mut own).transpose()?;
        let invocation_path = invocation_path.map(&mut own).transpose()?;
        let message = own("recording lifecycle evidence")?;
        crate::protocol_analysis::admit_native_protocol_charge(
            system,
            original,
            cancel,
            Kind::Storage,
            pointer_capacity as u128,
            locus,
        )?;
        let mut pointer = String::new();
        pointer.try_reserve_exact(pointer_capacity).map_err(|_| {
            P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation {
                    requested: pointer_capacity,
                },
            ))
        })?;
        crate::protocol_analysis::admit_native_protocol_charge(
            system,
            original,
            cancel,
            Kind::Storage,
            std::mem::size_of::<OutcomeDiagnostic>() as u128,
            locus,
        )?;
        let mut values = Vec::new();
        values.try_reserve_exact(1).map_err(|_| {
            P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation {
                    requested: std::mem::size_of::<OutcomeDiagnostic>(),
                },
            ))
        })?;
        crate::protocol_analysis::admit_native_protocol_charge(
            system,
            original,
            cancel,
            Kind::Storage,
            (std::mem::size_of::<std::sync::OnceLock<Vec<OutcomeDiagnostic>>>()
                + 2 * std::mem::size_of::<usize>()) as u128,
            locus,
        )?;
        Ok(Self {
            document,
            recording_path,
            invocation_path,
            pointer,
            message,
            values,
            cell: std::sync::Arc::new(std::sync::OnceLock::new()),
        })
    }
    #[implements("FR-990-AC-20")]
    pub fn finish(
        mut self,
        diagnostic: RecordingDiagnostic,
        selection: bool,
    ) -> Option<RecordingDocumentDiagnostics> {
        let pointer = diagnostic.text(if selection { "member" } else { "pointer" })?;
        if pointer.len() > self.pointer.capacity() {
            return None;
        }
        self.pointer.push_str(pointer);
        let locus = OutcomeLocus::Document {
            document: (!selection).then_some(self.document),
            path: if selection {
                self.invocation_path
            } else {
                self.recording_path
            },
            pointer: self.pointer,
            object: None,
            member: None,
        };
        self.values
            .push(OutcomeDiagnostic::from_recording_diagnostic(
                diagnostic,
                locus,
                self.message,
            ));
        self.cell
            .set(self.values)
            .expect("private document diagnostic preparation is consumed once");
        Some(RecordingDocumentDiagnostics(self.cell))
    }
}

/// One requested item of a `prove`, `analyze` or `monitor` outcome: its
/// terminal record and its category.
#[derive(Debug, Serialize)]
#[serde(bound(serialize = "D: ProjectedDiagnosticEncoding"))]
pub struct OutcomeItem<D = crate::RecordedDiagnosticStream> {
    request_index: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    record: Option<OutcomeItemRecord>,
    /// The record's `result`; absent on a record settled by an
    /// `invalid-request` disposition, which carries no result (FSpec
    /// FR-331, FR-621).
    #[serde(skip_serializing_if = "Option::is_none")]
    result: Option<ItemLabel>,
    /// The item's result label, which an `invalid-request` disposition
    /// record does not write.
    #[serde(skip)]
    label: ItemLabel,
    #[serde(flatten)]
    cause: ItemCauseMember,
    /// The FR-272 diagnostic of a record settled by an `unsupported` or
    /// `invalid-request` disposition (FR-286), which carries it and no `cause`.
    #[serde(skip_serializing_if = "Option::is_none")]
    diagnostic: Option<ItemDiagnostic>,
    /// Item-owned FR-286 diagnostics with their canonical source locus.
    #[serde(skip_serializing_if = "ItemDiagnostics::is_empty")]
    diagnostics: ItemDiagnostics,
    #[serde(skip_serializing_if = "Option::is_none")]
    basis: Option<ProofBasisOutput>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certification: Option<Certification>,
    /// A `proved` item's FSpec FR-331 `cross_check`: the SMT backend's
    /// independent solver result, when it ran (FR-290). An SMT disagreement
    /// beside `CertificateRejected` is carried in the FR-621 item note instead.
    #[serde(skip_serializing_if = "Option::is_none")]
    cross_check: Option<CrossCheck>,
    #[serde(skip_serializing_if = "accounting::OutcomeAccounting::is_empty")]
    accounting: accounting::OutcomeAccounting,
    /// Completion remains present even for an incomplete empty prefix.
    #[serde(skip_serializing_if = "Option::is_none")]
    load_buffering_diagnostics: Option<D>,
    /// A `measured` item's FSpec FR-409 decision: `accepted`, `rejected` or
    /// `undecided`.
    #[serde(skip_serializing_if = "Option::is_none")]
    measured: Option<&'static str>,
    /// The FR-410 StatisticalVerdict of a completed measured result.
    #[serde(skip_serializing_if = "Option::is_none")]
    verdict: Option<VerdictOutput>,
    /// FR-621 "Item notes".
    #[serde(skip_serializing_if = "Vec::is_empty")]
    notes: Vec<ItemNote>,

    /// The state-graph limit reached, when the run stopped at one.
    #[serde(skip_serializing_if = "Option::is_none")]
    limit_reached: Option<ReachedLimitWire>,
    /// A clause run's trace position (FR-283's record).
    #[serde(skip_serializing_if = "Option::is_none")]
    position: Option<u64>,
    /// A violation's or undefined evaluation's `TemporalCounterexample`.
    #[serde(skip_serializing_if = "Option::is_none")]
    counterexample: Option<VerdictOutput>,
    /// A temporal violation's FR-283 `decisive`, a sibling of
    /// `counterexample`.
    #[serde(skip_serializing_if = "Option::is_none")]
    decisive: Option<serde_json::Value>,
    /// A violation's FSpec FR-351 separating witness record, when the report
    /// holds one.
    #[serde(skip_serializing_if = "Option::is_none")]
    witness: Option<serde_json::Value>,
    /// A state-graph item's FSpec FR-393 witness evidence and its sampled
    /// witnesses (FR-628).
    #[serde(skip_serializing_if = "Option::is_none")]
    evidence: Option<VerdictOutput>,
    /// A state-graph item's checker-accepted certificate document, carried
    /// internally to the FR-286 item writer and nested under `certificate`.
    #[serde(skip_serializing_if = "Option::is_none")]
    certificate_document: Option<serde_json::Value>,
    /// The selected state-graph claim instance, including when no evidence exists.
    #[serde(skip_serializing_if = "Option::is_none")]
    instance: Option<VerdictOutput>,
    /// The values an insufficient-data window held.
    #[serde(skip_serializing_if = "Option::is_none")]
    count: Option<u64>,
    /// An insufficient-data window's `min_count`.
    #[serde(skip_serializing_if = "Option::is_none")]
    min_count: Option<u64>,
    /// The qualified name of the clause a clause run settled (FR-286).
    #[serde(skip_serializing_if = "Option::is_none")]
    clause: Option<String>,
    /// FR-622: the four outcome axes of a `monitor` item, copied from its
    /// clause run; absent on every item not built from a clause run.
    #[serde(skip_serializing_if = "Option::is_none")]
    axes: Option<crate::OutcomeAxes>,
    /// The FR-990 per-obligation, closure and global conformance result.
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    protocol_conformance: Option<ProtocolConformanceOutput>,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    shared_recording_output: Option<SharedRecordingOutput>,
    #[serde(serialize_with = "category_str")]
    category: Category,
}

/// The settlement member of a terminal outcome item's `record` envelope.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct OutcomeItemRecord {
    settled_by: accounting::AccountingSettlement,
    #[serde(skip_serializing_if = "Option::is_none")]
    backend: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    seed: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    witness_samples: Option<u64>,
    /// A disposition's terminal diagnostic inside the record envelope.
    #[serde(skip_serializing_if = "Option::is_none")]
    diagnostic: Option<ItemDiagnostic>,
}

impl OutcomeItemRecord {
    #[implements("FR-286-AC-3", "FR-990-AC-20", "FR-621-AC-42")]
    fn from_terminal(record: &TerminalRecord, diagnostic: Option<ItemDiagnostic>) -> Self {
        let settled_by = if record.settled_by_disposition() {
            accounting::AccountingSettlement::Disposition
        } else {
            accounting::AccountingSettlement::Result
        };
        Self {
            settled_by,
            backend: None,
            seed: None,
            witness_samples: None,
            diagnostic: if record.settled_by_disposition() {
                diagnostic
            } else {
                None
            },
        }
    }
}

mod diagnostic_encoding {
    pub trait Sealed {}
    impl Sealed for crate::RecordedDiagnosticStream {}
    impl<D: Sealed + ?Sized> Sealed for &D {}
}

/// Diagnostic data whose original shared owner supplies the admitted outcome
/// encoding. Native operational fields remain movable without acquiring this
/// capability. Implementations are sealed to the owning result format.
pub trait ProjectedDiagnosticEncoding: Serialize + diagnostic_encoding::Sealed {}

impl ProjectedDiagnosticEncoding for crate::RecordedDiagnosticStream {}
impl<D: ProjectedDiagnosticEncoding + ?Sized> ProjectedDiagnosticEncoding for &D {}

impl<D> OutcomeItem<D> {
    /// The actual written result, absent for a request disposition.
    pub fn written_result(&self) -> Option<ItemLabel> {
        self.result
    }
    /// Whether the stored cause member is omitted.
    pub fn cause_is_omitted(&self) -> bool {
        matches!(self.cause, ItemCauseMember::Omitted {})
    }
    /// The original typed cause, without projecting it again.
    pub fn cause(&self) -> Option<&ItemCause> {
        match &self.cause {
            ItemCauseMember::Present { cause } => cause.as_deref(),
            ItemCauseMember::Omitted {} => None,
        }
    }
    /// The original disposition diagnostic.
    pub fn diagnostic(&self) -> Option<&ItemDiagnostic> {
        self.diagnostic.as_ref()
    }
    /// Ordinary item-owned diagnostics in their original order.
    pub fn diagnostics(&self) -> &[OutcomeDiagnostic] {
        &self.diagnostics.ordinary
    }
    /// The existing native proof basis, when this storage carries one.
    pub fn native_basis(&self) -> Option<&ProofBasis> {
        match self.basis.as_ref()? {
            ProofBasisOutput::Native(basis) => Some(basis),
            ProofBasisOutput::Funded(basis) => match basis.as_ref() {
                proof_basis_funding::FundedBasis::Native(basis) => Some(basis),
                proof_basis_funding::FundedBasis::BoundedSolver { .. } => None,
            },
            ProofBasisOutput::SharedSource(source) => source.proof_basis(),
            ProofBasisOutput::Backend(_) => None,
        }
    }
    /// The existing backend proof basis, when this storage carries one.
    pub fn backend_basis(&self) -> Option<&crate::ReferenceOutput> {
        match self.basis.as_ref()? {
            ProofBasisOutput::Backend(basis) => Some(basis),
            ProofBasisOutput::Native(_)
            | ProofBasisOutput::Funded(_)
            | ProofBasisOutput::SharedSource(_) => None,
        }
    }
    /// Whether a proof basis is stored, including a backend or funded solver basis.
    pub fn has_basis(&self) -> bool {
        self.basis.is_some()
    }
    /// The original cross-check record.
    pub fn cross_check(&self) -> Option<&CrossCheck> {
        self.cross_check.as_ref()
    }
    /// Borrow the original accounting core and preserve its validation error.
    pub fn accounting(
        &self,
    ) -> Result<Option<&accounting::ItemAccounting>, &accounting::AccountingError> {
        self.accounting.core()
    }
    /// The original record settlement, absent when no record is stored.
    pub fn record_settlement(&self) -> Option<accounting::AccountingSettlement> {
        self.record.as_ref().map(|record| record.settled_by)
    }
    /// The original temporal position.
    pub fn position(&self) -> Option<u64> {
        self.position
    }
    /// The original temporal axes.
    pub fn axes(&self) -> Option<crate::OutcomeAxes> {
        self.axes
    }
    /// The original measured decision.
    pub fn measured(&self) -> Option<&str> {
        self.measured
    }
    /// Whether a statistical verdict is stored.
    pub fn has_verdict(&self) -> bool {
        self.verdict.is_some()
    }
    /// The number of original item notes.
    pub fn note_count(&self) -> usize {
        self.notes.len()
    }
    /// The original reached-limit fields.
    pub fn reached_limit(&self) -> Option<(&str, u64, &str)> {
        self.limit_reached
            .as_ref()
            .map(|limit| (limit.limit, limit.value, limit.setting))
    }
    /// The actual stored native counterexample wire member.
    pub fn counterexample_wire(&self) -> Option<&serde_json::Value> {
        match self.counterexample.as_ref()? {
            VerdictOutput::Native(value) => Some(value),
            _ => None,
        }
    }
    /// Whether any counterexample representation is stored.
    pub fn has_counterexample(&self) -> bool {
        self.counterexample.is_some()
    }
    /// The actual stored decisive wire member.
    pub fn decisive(&self) -> Option<&serde_json::Value> {
        self.decisive.as_ref()
    }
    /// The actual stored separating-witness wire member.
    pub fn witness(&self) -> Option<&serde_json::Value> {
        self.witness.as_ref()
    }
    /// The actual stored native evidence wire member.
    pub fn evidence_wire(&self) -> Option<&serde_json::Value> {
        match self.evidence.as_ref()? {
            VerdictOutput::Native(value) => Some(value),
            _ => None,
        }
    }
    /// Whether any evidence representation is stored.
    pub fn has_evidence(&self) -> bool {
        self.evidence.is_some()
    }
    /// The original checker-accepted certificate document.
    pub fn certificate_document(&self) -> Option<&serde_json::Value> {
        self.certificate_document.as_ref()
    }
    /// The original typed selected instance.
    pub fn instance(&self) -> Option<&StateGraphInstance> {
        match self.instance.as_ref()? {
            VerdictOutput::Instance(value) => Some(value),
            _ => None,
        }
    }
    /// The actual stored native selected-instance wire member.
    pub fn instance_wire(&self) -> Option<&serde_json::Value> {
        match self.instance.as_ref()? {
            VerdictOutput::Native(value) => Some(value),
            _ => None,
        }
    }
    /// Whether any instance representation is stored.
    pub fn has_instance(&self) -> bool {
        self.instance.is_some()
    }
    /// The original insufficient-window counts.
    pub fn window_counts(&self) -> (Option<u64>, Option<u64>) {
        (self.count, self.min_count)
    }
    /// The original protocol conformance assessment.
    pub fn protocol_conformance(&self) -> Option<&ProtocolConformanceOutput> {
        self.protocol_conformance.as_ref()
    }
    /// Convert the independently owned diagnostic field while moving all verdict
    /// and evidence fields unchanged. On refusal, return this original holder
    /// and the converter's original failure; no pair, point or cause is copied.
    /// The converter retains its own admission policy. This transfer allocates
    /// nothing and supplies no diagnostic completion or provenance authority.
    ///
    /// # Errors
    /// The converter returns the original diagnostic field and failure by move.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original native holder by move without allocating after a diagnostic denial"
    )]
    pub fn try_map_load_buffering_diagnostics<E, F>(
        self,
        convert: impl FnOnce(Option<D>) -> Result<Option<E>, (Option<D>, F)>,
    ) -> Result<OutcomeItem<E>, (Self, F)> {
        let Self {
            request_index,
            record,
            result,
            label,
            cause,
            diagnostic,
            diagnostics,
            basis,
            certification,
            cross_check,
            accounting,
            load_buffering_diagnostics,
            measured,
            verdict,
            notes,
            limit_reached,
            position,
            counterexample,
            decisive,
            witness,
            evidence,
            certificate_document,
            instance,
            count,
            min_count,
            clause,
            axes,
            protocol_conformance,
            shared_recording_output,
            category,
        } = self;
        match convert(load_buffering_diagnostics) {
            Ok(load_buffering_diagnostics) => Ok(OutcomeItem {
                request_index,
                record,
                result,
                label,
                cause,
                diagnostic,
                diagnostics,
                basis,
                certification,
                cross_check,
                accounting,
                load_buffering_diagnostics,
                measured,
                verdict,
                notes,
                limit_reached,
                position,
                counterexample,
                decisive,
                witness,
                evidence,
                certificate_document,
                instance,
                count,
                min_count,
                clause,
                axes,
                protocol_conformance,
                shared_recording_output,
                category,
            }),
            Err((load_buffering_diagnostics, original)) => Err((
                Self {
                    request_index,
                    record,
                    result,
                    label,
                    cause,
                    diagnostic,
                    diagnostics,
                    basis,
                    certification,
                    cross_check,
                    accounting,
                    load_buffering_diagnostics,
                    measured,
                    verdict,
                    notes,
                    limit_reached,
                    position,
                    counterexample,
                    decisive,
                    witness,
                    evidence,
                    certificate_document,
                    instance,
                    count,
                    min_count,
                    clause,
                    axes,
                    protocol_conformance,
                    shared_recording_output,
                    category,
                },
                original,
            )),
        }
    }

    /// Borrow this item's original diagnostic field without projecting it.
    #[implements("FR-226-AC-6")]
    pub fn load_buffering_diagnostics(&self) -> Option<&D> {
        self.load_buffering_diagnostics.as_ref()
    }
}

/// The extra FSpec FR-059 result members of a `global-conformance` item.
#[derive(Debug)]
pub struct ProtocolConformanceOutput {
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
    pub prefixes: Option<Vec<ConformancePrefixOutput>>,
}

impl ProtocolConformanceOutput {
    /// For a request that requires certified proofs, and an item whose record
    /// is not a certified proof, every label that would read `proved` reads
    /// `inconclusive`. Obligation verdicts and the closure record are
    /// the evidence the engine computed and stay.
    #[implements("FR-1052-AC-9")]
    pub fn withhold_proofs(&mut self) {
        let proved = |label: &str| label == ResultLabel::Proved.as_str();
        let inconclusive = || ResultLabel::Inconclusive.as_str().to_owned();
        if let Some(global) = self.global.as_mut().filter(|global| proved(&global.label)) {
            global.label = inconclusive();
            global.basis = SettlementBasis::Unsettled.as_str().to_owned();
            global.complete = false;
            global.cause = Some(PROOF_NOT_CERTIFIED_KIND.to_owned());
        }
        for prefix in self.prefixes.iter_mut().flatten() {
            if proved(&prefix.label) {
                prefix.label = inconclusive();
            }
        }
        for projection in self.projections.iter_mut().flatten() {
            if proved(&projection.label) {
                projection.label = inconclusive();
            }
        }
    }
}

/// Pre-funded row and header storage; it represents no terminal before a read fails.
#[derive(Debug)]
pub struct RecordingFailureStorage {
    pending: Vec<(
        RequestIndex,
        Option<SharedRecordingOutput>,
        RecordingHeaderStorage,
    )>,
    items: std::sync::Arc<Vec<OutcomeItem>>,
    entry_detail: Option<(String, String, String)>,
}

#[derive(Debug)]
pub struct RecordingHeaderStorage {
    backend: String,
    detail: RecordingHeaderDetail,
    cause: Box<ItemCause>,
    code: String,
}

impl RecordingHeaderStorage {
    const FIELDS: &'static [&'static str] = &[
        "pointer",
        "locus",
        "resource",
        "bound",
        "actual",
        "value",
        "setting",
        "source",
        "stage",
        "invariant",
        "kind",
        "detail",
        "member",
        "path",
        "prefix",
        "line",
        "column",
        "offset",
        "requested",
        "item_index",
        "consumed",
        "native_form",
    ];

    /// Attribute an already-owned selection-relative pointer to its original
    /// invocation entry without formatting into a new allocation.
    #[implements("FR-990-AC-20", "FR-895-AC-58")]
    pub fn set_selection_member(&mut self, index: RequestIndex, relative: &str) -> bool {
        use std::fmt::Write;
        let Some(at) = Self::FIELDS.iter().position(|field| *field == "member") else {
            return false;
        };
        let number = index.get();
        let mut rest = number;
        let mut digits = 1;
        while rest >= 10 {
            rest /= 10;
            digits += 1;
        }
        let Some(required) = "/request/items/"
            .len()
            .checked_add(digits)
            .and_then(|n| n.checked_add(relative.len()))
        else {
            return false;
        };
        let buffer = &mut self.detail.values[at].text;
        if required > buffer.capacity() || !relative.starts_with('/') {
            return false;
        }
        buffer.clear();
        if write!(buffer, "/request/items/{number}{relative}").is_err() {
            return false;
        }
        self.detail.values[at].scalar = RecordingHeaderScalar::Text;
        self.detail.used |= 1 << at;
        true
    }

    #[implements("FR-621-AC-42")]
    pub fn set_str(&mut self, field: &str, value: &str) -> bool {
        let Some(position) = Self::FIELDS.iter().position(|name| *name == field) else {
            return false;
        };
        let value_slot = &mut self.detail.values[position];
        let buffer = &mut value_slot.text;
        if value.len() > buffer.capacity() {
            return false;
        }
        buffer.clear();
        buffer.push_str(value);
        value_slot.scalar = RecordingHeaderScalar::Text;
        self.detail.used |= 1 << position;
        true
    }

    /// Format an original typed value into its already funded field buffer.
    /// Capacity denial never grows the buffer or publishes a partial member.
    #[implements("FR-621-AC-42")]
    pub fn set_display(&mut self, field: &str, value: impl std::fmt::Display) -> bool {
        struct BoundedText<'a>(&'a mut String);
        impl std::fmt::Write for BoundedText<'_> {
            #[implements("FR-621-AC-42")]
            fn write_str(&mut self, text: &str) -> std::fmt::Result {
                if text.len() > self.0.capacity().saturating_sub(self.0.len()) {
                    return Err(std::fmt::Error);
                }
                self.0.push_str(text);
                Ok(())
            }
        }
        let Some(position) = Self::FIELDS.iter().position(|name| *name == field) else {
            return false;
        };
        let slot = &mut self.detail.values[position];
        slot.text.clear();
        if std::fmt::write(&mut BoundedText(&mut slot.text), format_args!("{value}")).is_err() {
            return false;
        }
        slot.scalar = RecordingHeaderScalar::Text;
        self.detail.used |= 1 << position;
        true
    }

    /// Borrow an actual catalog/setting/invariant spelling with static lifetime.
    /// It owns no dynamic bytes and requires no post-denial text allocation.
    pub fn set_static(&mut self, field: &str, value: &'static str) -> bool {
        self.set_primitive(field, RecordingHeaderScalar::Static(value))
    }

    #[implements("FR-621-AC-42")]
    pub fn set_u128(&mut self, field: &str, value: u128) -> bool {
        use std::fmt::Write;
        let Some(position) = Self::FIELDS.iter().position(|name| *name == field) else {
            return false;
        };
        let value_slot = &mut self.detail.values[position];
        let buffer = &mut value_slot.text;
        // Every numeric buffer was reserved for all 39 digits of u128.
        if buffer.capacity() < 39 {
            return false;
        }
        buffer.clear();
        if write!(buffer, "{value}").is_err() {
            return false;
        }
        value_slot.scalar = RecordingHeaderScalar::Text;
        self.detail.used |= 1 << position;
        true
    }

    /// Move the original closed native family's cause and diagnostic metadata
    /// from its pre-funded header. This establishes no terminal or eligibility.
    #[implements("FR-621-AC-42", "FR-990-AC-19", "FR-895-AC-58")]
    fn into_terminal_metadata(
        mut self,
        record: &TerminalRecord,
    ) -> Option<(String, ItemCauseMember, Option<ItemDiagnostic>)> {
        let value = record.value();
        let mut cause_present = true;
        let (kind, code, source) = match value {
            TerminalValue::Declined {
                cause,
                code: DeclineCode::Fsl(code),
            } => (Some(cause.as_str()), Some(code.as_str()), None),
            TerminalValue::Incomplete(IncompleteCause::Cancelled { source }) => {
                (Some("cancelled"), None, Some(*source))
            }
            TerminalValue::Incomplete(IncompleteCause::LimitReached { required: None, .. }) => {
                (Some("limit-reached"), None, None)
            }
            TerminalValue::Incomplete(
                cause @ (IncompleteCause::TimedOut | IncompleteCause::ResourceExhausted),
            ) => (Some(cause.as_str()), None, None),
            TerminalValue::Inconclusive(
                cause @ (InconclusiveCause::TemporalPending
                | InconclusiveCause::TemporalIndeterminate
                | InconclusiveCause::OpenHistory),
            ) => (Some(cause.as_str()), None, None),
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            }
            | TerminalValue::Refuted => {
                cause_present = false;
                (None, None, None)
            }
            TerminalValue::Failed => match record.diagnostic() {
                Some(catalog) => (Some(catalog.cause()), Some(catalog.code()), None),
                None => {
                    cause_present = false;
                    (None, None, None)
                }
            },
            TerminalValue::Unsupported(UnavailabilityCause::Disposition) => {
                cause_present = false;
                (None, None, None)
            }
            _ => return None,
        };
        let invalid_request =
            matches!(value, TerminalValue::Declined { .. }) && record.has_disposition_diagnostic();
        if let Some(detail) = record
            .disposition_detail()
            .or_else(|| record.diagnostic_detail())
        {
            for (key, value) in detail {
                if !self.set_scalar(key, value) {
                    return None;
                }
            }
        }
        if let Some(code) = code {
            if code.len() > self.code.capacity() {
                return None;
            }
            self.code.clear();
            self.code.push_str(code);
            self.cause.code = Some(self.code);
        }
        self.cause.kind = kind;
        self.cause.source = source;
        if let TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
        }) = value
        {
            self.cause.limit = Some(CauseLimit::Name(limit.as_str()));
            self.cause.value = Some(*value);
            self.cause.setting = Some(limit.setting());
        }
        let diagnostic = if let Some(shared) = record.recording_diagnostic() {
            Some(shared.shared_item())
        } else {
            record.diagnostic().map(|catalog| ItemDiagnostic {
                code: catalog.code(),
                cause: catalog.cause(),
                detail: ItemDiagnosticDetail::Recording(self.detail),
            })
        };
        let cause = if invalid_request
            || matches!(
                value,
                TerminalValue::Unsupported(UnavailabilityCause::Disposition)
            ) {
            ItemCauseMember::Omitted {}
        } else {
            ItemCauseMember::Present {
                cause: cause_present.then_some(self.cause),
            }
        };
        Some((self.backend, cause, diagnostic))
    }

    /// Fill an original non-proof terminal from pre-reserved header storage.
    #[implements("FR-621-AC-42")]
    fn into_original_partial(
        self,
        record: &TerminalRecord,
        original: accounting::RecordedRecordingAccounting,
        row: SharedRecordingOutput,
    ) -> Option<OutcomeItem> {
        let value = record.value();
        // Complete-family support belongs only to the new prefix view. Keep
        // this original partial-item route's closed terminal family unchanged.
        if matches!(
            value,
            TerminalValue::Proved { .. }
                | TerminalValue::Refuted
                | TerminalValue::Inconclusive(InconclusiveCause::OpenHistory)
        ) {
            return None;
        }
        if record
            .backend()
            .is_some_and(|actual| self.backend != actual.as_str())
        {
            return None;
        }
        let (backend_storage, cause, diagnostic) = self.into_terminal_metadata(record)?;
        let backend = record.backend().map(|_| backend_storage);
        let invalid_request =
            matches!(value, TerminalValue::Declined { .. }) && record.has_disposition_diagnostic();
        let mut item = OutcomeItem::recording_failure_item(
            record.request_index(),
            value.category(),
            diagnostic.clone(),
            row,
        );
        item.record = Some(OutcomeItemRecord {
            settled_by: if record.settled_by_disposition() {
                accounting::AccountingSettlement::Disposition
            } else {
                accounting::AccountingSettlement::Result
            },
            backend,
            seed: None,
            witness_samples: None,
            diagnostic,
        });
        item.label = ItemLabel::of(value);
        item.result = (!invalid_request).then_some(item.label);
        item.cause = cause;
        item.diagnostics =
            ItemDiagnostics::from_recording(record.recording_document_diagnostics().cloned());
        item.accounting = accounting::OutcomeAccounting::from_partial_recording_failure(original);
        Some(item)
    }

    #[implements("FR-621-AC-42")]
    pub fn set_numeric(&mut self, field: &str, value: u128) -> bool {
        self.set_primitive(field, RecordingHeaderScalar::Unsigned(value))
    }

    fn set_primitive(&mut self, field: &str, scalar: RecordingHeaderScalar) -> bool {
        let Some(position) = Self::FIELDS.iter().position(|name| *name == field) else {
            return false;
        };
        self.detail.values[position].scalar = scalar;
        self.detail.used |= 1 << position;
        true
    }

    fn set_scalar(&mut self, field: &str, value: &serde_json::Value) -> bool {
        let scalar = match value {
            serde_json::Value::String(value) => return self.set_str(field, value),
            serde_json::Value::Bool(value) => RecordingHeaderScalar::Bool(*value),
            serde_json::Value::Null => RecordingHeaderScalar::Null,
            serde_json::Value::Number(value) => {
                if let Some(value) = value.as_u64() {
                    RecordingHeaderScalar::Unsigned(u128::from(value))
                } else if let Some(value) = value.as_i64() {
                    RecordingHeaderScalar::Signed(i128::from(value))
                } else {
                    return false;
                }
            }
            _ => return false,
        };
        self.set_primitive(field, scalar)
    }

    fn into_detail(self) -> ItemDiagnosticDetail {
        ItemDiagnosticDetail::Recording(self.detail)
    }
}

impl RecordingFailureStorage {
    /// Reserve real storage on the existing original native admission owner.
    /// Actual original indices reserve storage; no output or terminal is guessed.
    #[implements("FR-621-AC-42")]
    pub fn prepare<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        indices: &[RequestIndex],
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, crate::NativeProtocolPrefixRefusal> {
        Self::prepare_using(
            indices,
            pointer_capacity,
            locus,
            |_| None,
            |kind, amount, at| {
                crate::protocol_analysis::admit_native_protocol_charge(
                    system, original, cancel, kind, amount, at,
                )
            },
        )
    }

    /// Fund acquisition storage through the original session's resource owner,
    /// retaining actual result-backend text before any later read can deny.
    #[implements("FR-621-AC-42")]
    pub fn prepare_read<'a>(
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        indices: &[RequestIndex],
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
        backend: impl Fn(RequestIndex) -> Option<&'a str>,
    ) -> Result<Self, crate::NativeProtocolPrefixRefusal> {
        let mut charge = |kind, amount, at| {
            crate::protocol_analysis::admit_recording_read_charge(
                original, cancel, kind, amount, at,
            )
        };
        // One read failure has at most one attributed entry. Other retained
        // entries use root locus; their headers need no candidate-sized buffers.
        let mut storage = Self::prepare_using(indices, 0, locus, backend, &mut charge)?;
        storage.prepare_entry_detail(original, cancel, pointer_capacity, locus)?;
        Ok(storage)
    }

    /// Prepare at most one attributed-entry buffer set using the actual
    /// candidate extent before the read can deny. Baseline safe rows/headers
    /// already exist even if this extension is itself refused.
    #[implements("FR-621-AC-42", "FR-895-AC-58")]
    pub fn prepare_entry_detail(
        &mut self,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<(), crate::NativeProtocolPrefixRefusal> {
        use filament_contract_model::NativeJoinChargeKind;
        let mut charge = |kind, amount, at| {
            crate::protocol_analysis::admit_recording_read_charge(
                original, cancel, kind, amount, at,
            )
        };
        charge(NativeJoinChargeKind::Work, 0, locus)?;
        if self
            .entry_detail
            .as_ref()
            .is_some_and(|(pointer, outer, value)| {
                pointer.capacity() >= pointer_capacity
                    && outer.capacity() >= pointer_capacity
                    && value.capacity() >= pointer_capacity
            })
        {
            return Ok(());
        }
        let mut pointer = String::new();
        let mut outer = String::new();
        let mut value = String::new();
        for buffer in [&mut pointer, &mut outer, &mut value] {
            charge(
                NativeJoinChargeKind::Work,
                1 + pointer_capacity as u128,
                locus,
            )?;
            charge(
                NativeJoinChargeKind::Storage,
                pointer_capacity as u128,
                locus,
            )?;
            buffer.try_reserve_exact(pointer_capacity).map_err(|_| {
                crate::NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation {
                            requested: pointer_capacity,
                        },
                    ),
                )
            })?;
        }
        self.entry_detail = Some((pointer, outer, value));
        Ok(())
    }

    fn prepare_using<'a>(
        indices: &[RequestIndex],
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
        backend: impl Fn(RequestIndex) -> Option<&'a str>,
        mut charge: impl FnMut(
            filament_contract_model::NativeJoinChargeKind,
            u128,
            filament_contract_model::NativeJoinLocus,
        ) -> Result<(), crate::NativeProtocolPrefixRefusal>,
    ) -> Result<Self, crate::NativeProtocolPrefixRefusal> {
        use crate::NativeProtocolPrefixRefusal as Refusal;
        use filament_contract_model::NativeJoinChargeKind;
        charge(NativeJoinChargeKind::Work, indices.len() as u128, locus)?;
        let item_bytes = indices
            .len()
            .checked_mul(std::mem::size_of::<OutcomeItem>())
            .ok_or(Refusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))?;
        charge(NativeJoinChargeKind::Storage, item_bytes as u128, locus)?;
        let mut items = Vec::new();
        items.try_reserve_exact(indices.len()).map_err(|_| {
            Refusal::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation {
                    requested: item_bytes,
                },
            ))
        })?;
        charge(
            NativeJoinChargeKind::Storage,
            std::mem::size_of::<std::sync::Arc<Vec<OutcomeItem>>>() as u128
                + std::mem::size_of::<Vec<OutcomeItem>>() as u128
                + 2 * std::mem::size_of::<usize>() as u128,
            locus,
        )?;
        let items = std::sync::Arc::new(items);
        let pending_bytes = indices
            .len()
            .checked_mul(std::mem::size_of::<(
                RequestIndex,
                Option<SharedRecordingOutput>,
                RecordingHeaderStorage,
            )>())
            .ok_or(Refusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))?;
        charge(NativeJoinChargeKind::Storage, pending_bytes as u128, locus)?;
        let mut pending = Vec::new();
        pending.try_reserve_exact(indices.len()).map_err(|_| {
            Refusal::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation {
                    requested: pending_bytes,
                },
            ))
        })?;
        for &index in indices {
            let mut detail = RecordingHeaderDetail {
                values: std::array::from_fn(|_| RecordingHeaderValue {
                    text: String::new(),
                    scalar: RecordingHeaderScalar::Text,
                }),
                used: 0,
            };
            for (at, field) in RecordingHeaderStorage::FIELDS.iter().enumerate() {
                let capacity =
                    if matches!(*field, "pointer" | "locus" | "detail" | "member" | "path") {
                        pointer_capacity
                    } else if matches!(*field, "stage" | "invariant" | "resource" | "setting") {
                        pointer_capacity.max(39)
                    } else {
                        39
                    };
                // One actual owned member, key bytes and reserved value bytes.
                charge(NativeJoinChargeKind::Work, 1, locus)?;
                charge(NativeJoinChargeKind::Storage, capacity as u128, locus)?;
                let mut text = String::new();
                text.try_reserve_exact(capacity).map_err(|_| {
                    Refusal::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation {
                            requested: capacity,
                        },
                    ))
                })?;
                detail.values[at].text = text;
            }
            let code_capacity = Code::all()
                .iter()
                .map(|code| code.as_str().len())
                .max()
                .unwrap_or(0);
            charge(
                NativeJoinChargeKind::Storage,
                (std::mem::size_of::<ItemCause>() + code_capacity) as u128,
                locus,
            )?;
            let cause = Box::new(ItemCause::kind(""));
            let mut code = String::new();
            code.try_reserve_exact(code_capacity).map_err(|_| {
                Refusal::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_eval::simulation::EncodingRefusal::Allocation {
                        requested: code_capacity,
                    },
                ))
            })?;
            let actual_backend = backend(index).unwrap_or("");
            charge(
                NativeJoinChargeKind::Work,
                actual_backend.len() as u128,
                locus,
            )?;
            charge(
                NativeJoinChargeKind::Storage,
                actual_backend.len() as u128,
                locus,
            )?;
            let mut backend = String::new();
            backend
                .try_reserve_exact(actual_backend.len())
                .map_err(|_| {
                    Refusal::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation {
                            requested: actual_backend.len(),
                        },
                    ))
                })?;
            backend.push_str(actual_backend);
            pending.push((
                index,
                None,
                RecordingHeaderStorage {
                    backend,
                    detail,
                    cause,
                    code,
                },
            ));
        }
        Ok(Self {
            pending,
            items,
            entry_detail: None,
        })
    }

    /// Move the pre-funded candidate-sized pointer/locus/value buffers onto the actual
    /// original affected entry. No row/text copy or allocation occurs here.
    #[implements("FR-621-AC-42")]
    pub fn attribute_entry(&mut self, index: RequestIndex) -> bool {
        let Some((_, _, header)) = self
            .pending
            .iter_mut()
            .find(|(original, _, _)| *original == index)
        else {
            return false;
        };
        let Some((mut pointer, mut outer, mut value)) = self.entry_detail.take() else {
            return false;
        };
        let pointer_at = RecordingHeaderStorage::FIELDS
            .iter()
            .position(|field| *field == "pointer")
            .expect("declared pointer field");
        let outer_at = RecordingHeaderStorage::FIELDS
            .iter()
            .position(|field| *field == "locus")
            .expect("declared locus field");
        std::mem::swap(&mut header.detail.values[pointer_at].text, &mut pointer);
        std::mem::swap(&mut header.detail.values[outer_at].text, &mut outer);
        let value_at = RecordingHeaderStorage::FIELDS
            .iter()
            .position(|field| *field == "value")
            .expect("declared value field");
        std::mem::swap(&mut header.detail.values[value_at].text, &mut value);
        true
    }

    /// Keep only the actual independently admitted original recording owners.
    /// Missing original rows are never manufactured for a raw-admission refusal.
    #[implements("FR-621-AC-42")]
    pub fn retain_admitted(&mut self, mut admitted: impl FnMut(RequestIndex) -> bool) {
        self.pending.retain(|(index, _, _)| admitted(*index));
    }

    /// Attach the original domain's already-funded safe output; this performs no copy.
    #[implements("FR-621-AC-42")]
    pub fn attach_original_rows(
        &mut self,
        index: RequestIndex,
        row: std::sync::Arc<ProtocolConformanceOutput>,
    ) -> bool {
        let Some(row) = SharedRecordingOutput::try_new(row) else {
            return false;
        };
        let Some((_, slot, _)) = self
            .pending
            .iter_mut()
            .find(|(original, _, _)| *original == index)
        else {
            return false;
        };
        if slot.is_some() {
            return false;
        }
        *slot = Some(row);
        true
    }

    #[implements("FR-621-AC-42")]
    pub fn headers_mut(
        &mut self,
    ) -> impl Iterator<Item = (RequestIndex, &mut RecordingHeaderStorage)> {
        self.pending
            .iter_mut()
            .map(|(index, _, header)| (*index, header))
    }

    /// Finalize only after the actual typed read failure exists. No allocation or row copy.
    #[implements("FR-621-AC-42")]
    pub fn finish_acquisition(
        mut self,
        diagnostic: filament_semantic_value::catalog::CatalogCode,
        category: Category,
    ) -> Option<std::sync::Arc<Vec<OutcomeItem>>> {
        if self.pending.iter().any(|(_, row, _)| row.is_none()) {
            return None;
        }
        let items = std::sync::Arc::get_mut(&mut self.items)?;
        if items.capacity().saturating_sub(items.len()) < self.pending.len() {
            return None;
        }
        for (index, row, header) in self.pending {
            items.push(OutcomeItem::recording_acquisition_item(
                index,
                diagnostic,
                category,
                header.into_detail(),
                row?,
            ));
        }
        items.sort_unstable_by_key(|item| item.request_index);
        Some(self.items)
    }

    #[implements("FR-621-AC-42")]
    pub fn retain_original_partial_record(
        &mut self,
        record: &TerminalRecord,
        original: accounting::RecordedRecordingAccounting,
    ) -> bool {
        let Some(at) = self
            .pending
            .iter()
            .position(|(index, _, _)| *index == record.request_index())
        else {
            return false;
        };
        if self.pending[at].1.is_none() {
            return false;
        }
        let Some(items) = std::sync::Arc::get_mut(&mut self.items) else {
            return false;
        };
        if items.len() == items.capacity() {
            return false;
        }
        let (_, row, header) = self.pending.remove(at);
        let Some(row) = row else {
            return false;
        };
        let Some(item) = header.into_original_partial(record, original, row) else {
            return false;
        };
        items.push(item);
        true
    }

    /// Preserve an original incomplete/evidence-refused item before acquisition.
    /// This consumes the actual funded terminal/accounting projection, never a candidate.
    #[implements("FR-621-AC-42")]
    pub fn retain_original_partial(&mut self, index: RequestIndex, mut item: OutcomeItem) -> bool {
        if item.request_index != index.get()
            || matches!(
                item.label,
                ItemLabel::Proved | ItemLabel::Refuted | ItemLabel::Tested | ItemLabel::Measured
            )
        {
            return false;
        }
        let Some(at) = self
            .pending
            .iter()
            .position(|(original, _, _)| *original == index)
        else {
            return false;
        };
        let Some(items) = std::sync::Arc::get_mut(&mut self.items) else {
            return false;
        };
        if items.len() == items.capacity() {
            return false;
        }
        let (_, row, _) = self.pending.remove(at);
        let Some(row) = row else {
            return false;
        };
        item.protocol_conformance = None;
        item.shared_recording_output = Some(row);
        items.push(item);
        true
    }
}

/// A funded original diagnostic shared by the terminal and item writers.
/// This is representation storage, not native evidence or a lifecycle marker.
#[derive(Clone, Debug)]
pub struct RecordingDiagnostic(std::sync::Arc<std::sync::OnceLock<ItemDiagnostic>>);
impl PartialEq for RecordingDiagnostic {
    fn eq(&self, other: &Self) -> bool {
        self.item() == other.item()
    }
}
impl Eq for RecordingDiagnostic {}
impl RecordingDiagnostic {
    fn item(&self) -> &ItemDiagnostic {
        self.0
            .get()
            .expect("only finalized private diagnostic storage is published")
    }
    pub fn catalog(&self) -> filament_semantic_value::catalog::CatalogCode {
        filament_semantic_value::catalog::CatalogCode::new(self.item().code, self.item().cause)
    }
    fn text(&self, field: &str) -> Option<&str> {
        let ItemDiagnosticDetail::Recording(detail) = &self.item().detail else {
            return None;
        };
        let at = RecordingHeaderStorage::FIELDS
            .iter()
            .position(|name| *name == field)?;
        if detail.used & (1 << at) == 0 {
            return None;
        }
        match detail.values[at].scalar {
            RecordingHeaderScalar::Text => Some(detail.values[at].text.as_str()),
            RecordingHeaderScalar::Static(value) => Some(value),
            _ => None,
        }
    }

    fn shared_item(&self) -> ItemDiagnostic {
        ItemDiagnostic {
            code: self.item().code,
            cause: self.item().cause,
            detail: ItemDiagnosticDetail::Shared(self.clone()),
        }
    }
}
impl Serialize for RecordingDiagnostic {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.item().serialize(serializer)
    }
}

/// Private-to-operation mutable preparation; callers can fill only the bounded
/// existing header. No terminal, error or authority is guessed during preparation.
#[derive(Debug)]
pub struct RecordingDiagnosticStorage {
    header: RecordingHeaderStorage,
    cell: std::sync::Arc<std::sync::OnceLock<ItemDiagnostic>>,
}
impl RecordingDiagnosticStorage {
    #[implements("FR-895-AC-58", "FR-990-AC-20")]
    pub fn prepare<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        index: RequestIndex,
        backend: &str,
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, crate::NativeProtocolPrefixRefusal> {
        let mut charge = |kind, amount, at| {
            crate::protocol_analysis::admit_native_protocol_charge(
                system, original, cancel, kind, amount, at,
            )
        };
        let mut prepared = RecordingFailureStorage::prepare_using(
            &[index],
            pointer_capacity,
            locus,
            |_| Some(backend),
            &mut charge,
        )?;
        let (_, _, header) = prepared
            .pending
            .pop()
            .expect("the original single index was prepared");
        charge(
            filament_contract_model::NativeJoinChargeKind::Storage,
            (std::mem::size_of::<std::sync::OnceLock<ItemDiagnostic>>()
                + 2 * std::mem::size_of::<usize>()) as u128,
            locus,
        )?;
        Ok(Self {
            header,
            cell: std::sync::Arc::new(std::sync::OnceLock::new()),
        })
    }
    pub fn header_mut(&mut self) -> &mut RecordingHeaderStorage {
        &mut self.header
    }
    pub fn take_backend(&mut self) -> Option<fsl_foundation::BackendId> {
        if self.header.backend.is_empty() {
            return None;
        }
        Some(fsl_foundation::BackendId::new(std::mem::take(
            &mut self.header.backend,
        )))
    }
    #[implements("FR-990-AC-20")]
    pub fn finish(
        self,
        catalog: filament_semantic_value::catalog::CatalogCode,
    ) -> RecordingDiagnostic {
        let diagnostic = ItemDiagnostic {
            code: catalog.code(),
            cause: catalog.cause(),
            detail: self.header.into_detail(),
        };
        self.cell
            .set(diagnostic)
            .expect("private diagnostic preparation is consumed once");
        RecordingDiagnostic(self.cell)
    }
}

impl RecordingDiagnosticStorage {
    /// Move prepared metadata into the existing prefix representation. The
    /// actual producer retains all native applicability and funding decisions.
    #[implements("FR-990-AC-19", "FR-895-AC-58")]
    pub fn finish_prefix(
        self,
        observations: usize,
        raw: std::sync::Arc<ProtocolConformanceOutput>,
        terminal: &TerminalRecord,
        summaries: Option<std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>>,
    ) -> Option<SharedConformancePrefixOutput> {
        let (_backend_storage, cause, diagnostic) = self.header.into_terminal_metadata(terminal)?;
        let cause = match cause {
            ItemCauseMember::Present { cause } => cause,
            ItemCauseMember::Omitted {} => None,
        };
        SharedConformancePrefixOutput::from_terminal(
            observations,
            raw,
            terminal,
            cause,
            diagnostic,
            summaries,
        )
    }
}

// Serialize only the original detail when sharing an existing diagnostic.
fn shared_recording_detail<S: serde::Serializer>(
    value: &RecordingDiagnostic,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    value.item().detail.serialize(serializer)
}

/// A handle over the original funded recording rows and optional native-owned
/// publication supplements. This representation grants no assessment authority.
#[derive(Clone, Debug)]
pub struct SharedRecordingOutput {
    raw: std::sync::Arc<ProtocolConformanceOutput>,
    global: Option<std::sync::Arc<ConformanceGlobalOutput>>,
    summaries: Option<std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>>,
    prefixes: Option<std::sync::Arc<Vec<SharedConformancePrefixOutput>>>,
    withheld: bool,
}
impl SharedRecordingOutput {
    #[implements("FR-621-AC-42")]
    pub fn try_new(output: std::sync::Arc<ProtocolConformanceOutput>) -> Option<Self> {
        if output.recording.is_none()
            || output.global.is_some()
            || output.instance_recovery.is_some()
            || output.prefixes.is_some()
            || output.projections.is_some()
            || output.replay.is_some()
        {
            return None;
        }
        Some(Self {
            raw: output,
            global: None,
            summaries: None,
            prefixes: None,
            withheld: false,
        })
    }
    /// The unchanged raw rows, suitable for an acquisition-failure view.
    #[implements("FR-621-AC-42")]
    pub fn output(&self) -> &ProtocolConformanceOutput {
        &self.raw
    }
    #[implements("FR-621-AC-42")]
    pub fn raw_handle(&self) -> &std::sync::Arc<ProtocolConformanceOutput> {
        &self.raw
    }
    /// Caller establishes opaque Complete authority separately. Both supplemental
    /// owners were funded before transfer; this moves handles without copying rows.
    #[implements("FR-990-AC-19")]
    pub fn with_complete_metadata(
        mut self,
        global: std::sync::Arc<ConformanceGlobalOutput>,
        summaries: std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>,
    ) -> Self {
        self.global = Some(global);
        self.summaries = Some(summaries);
        self
    }
    /// Move already-funded prefix views into the original publication handle.
    #[implements("FR-990-AC-19")]
    pub fn with_prefixes(
        mut self,
        prefixes: std::sync::Arc<Vec<SharedConformancePrefixOutput>>,
    ) -> Self {
        self.prefixes = Some(prefixes);
        self
    }
    /// The original prefix views, without copying their rows or metadata.
    #[implements("FR-990-AC-19")]
    pub fn prefixes(&self) -> Option<&[SharedConformancePrefixOutput]> {
        self.prefixes.as_deref().map(Vec::as_slice)
    }
    /// The actual immutable published prefix label under this publication's
    /// existing proof-withholding policy. This is representation, not authority.
    #[implements("FR-990-AC-19", "FR-1052-AC-9")]
    pub fn published_prefix_label(&self, index: usize) -> Option<ItemLabel> {
        self.prefixes()?.get(index)?.label.map(|label| {
            if self.withheld && label == ItemLabel::Proved {
                ItemLabel::Inconclusive
            } else {
                label
            }
        })
    }
    #[implements("FR-621-AC-42")]
    pub fn raw_only(&self) -> Self {
        Self {
            raw: self.raw.clone(),
            global: None,
            summaries: None,
            prefixes: None,
            withheld: false,
        }
    }
    #[implements("FR-1052-AC-9")]
    pub fn withhold_proofs(&mut self) {
        self.withheld = true;
    }
    #[implements("FR-990-AC-19")]
    pub fn global(&self) -> Option<&ConformanceGlobalOutput> {
        self.global.as_deref()
    }
    #[implements("FR-990-AC-19")]
    pub fn summaries(&self) -> Option<&[ConformanceInstanceRecoveryOutput]> {
        self.summaries.as_deref().map(Vec::as_slice)
    }
    #[implements("FR-1052-AC-9")]
    pub fn proofs_withheld(&self) -> bool {
        self.withheld
    }
    #[implements("FR-1052-AC-9")]
    pub fn global_label(&self) -> Option<&str> {
        self.global.as_deref().map(|global| {
            if self.withheld && global.label == "proved" {
                "inconclusive"
            } else {
                &global.label
            }
        })
    }
    #[implements("FR-1052-AC-9")]
    pub fn global_basis(&self) -> Option<&str> {
        self.global.as_deref().map(|global| {
            if self.withheld && global.label == "proved" {
                "unsettled"
            } else {
                &global.basis
            }
        })
    }
    #[implements("FR-1052-AC-9")]
    pub fn global_complete(&self) -> Option<bool> {
        self.global
            .as_deref()
            .map(|global| global.complete && !(self.withheld && global.label == "proved"))
    }
    #[implements("FR-1052-AC-9")]
    pub fn global_cause(&self) -> Option<&str> {
        self.global.as_deref().and_then(|global| {
            if self.withheld && global.label == "proved" {
                Some(PROOF_NOT_CERTIFIED_KIND)
            } else {
                global.cause.as_deref()
            }
        })
    }
}
impl serde::Serialize for SharedRecordingOutput {
    #[implements("FR-621-AC-42", "FR-990-AC-19", "FR-1052-AC-9")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.raw.serialize_publication(
            serializer,
            self.global.as_deref(),
            self.summaries.as_deref().map(Vec::as_slice),
            self.prefixes.as_deref().map(Vec::as_slice),
            self.withheld,
        )
    }
}

impl serde::Serialize for ProtocolConformanceOutput {
    #[implements("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-19")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.serialize_publication(
            serializer,
            self.global.as_ref(),
            self.instance_recovery.as_deref(),
            None,
            false,
        )
    }
}
impl ProtocolConformanceOutput {
    #[implements("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-19", "FR-1052-AC-9")]
    fn serialize_publication<S: serde::Serializer>(
        &self,
        serializer: S,
        global: Option<&ConformanceGlobalOutput>,
        summaries: Option<&[ConformanceInstanceRecoveryOutput]>,
        prefixes: Option<&[SharedConformancePrefixOutput]>,
        withheld: bool,
    ) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut output = serializer.serialize_map(None)?;
        output.serialize_entry("obligations", &self.obligations)?;
        output.serialize_entry("closure", &self.closure)?;
        if let Some(global) = global {
            output.serialize_entry("global", &ConformanceGlobalPublication(global, withheld))?;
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
            output.serialize_entry("prefixes", &SharedPrefixPublications(prefixes, withheld))?;
        } else if let Some(value) = &self.prefixes {
            output.serialize_entry("prefixes", value)?;
        }
        output.end()
    }
}
// The original global type's field writer applies the existing certification
// policy using static labels; no post-denial String replacement is required.
struct ConformanceGlobalPublication<'a>(&'a ConformanceGlobalOutput, bool);
impl serde::Serialize for ConformanceGlobalPublication<'_> {
    #[implements("FR-1052-AC-9")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let withheld = self.1 && self.0.label == "proved";
        let mut output = serializer.serialize_map(None)?;
        output.serialize_entry(
            "label",
            if withheld {
                "inconclusive"
            } else {
                &self.0.label
            },
        )?;
        output.serialize_entry("basis", if withheld { "unsettled" } else { &self.0.basis })?;
        output.serialize_entry("complete", &(self.0.complete && !withheld))?;
        if withheld {
            output.serialize_entry("cause", PROOF_NOT_CERTIFIED_KIND)?;
        } else if let Some(cause) = &self.0.cause {
            output.serialize_entry("cause", cause)?;
        }
        output.end()
    }
}

/// A prefix view over its original funded rows and moved publication metadata.
/// This representation establishes no native coverage or summary eligibility.
#[derive(Debug)]
pub struct SharedConformancePrefixOutput {
    observations: usize,
    raw: std::sync::Arc<ProtocolConformanceOutput>,
    label: Option<ItemLabel>,
    cause: Option<Box<ItemCause>>,
    diagnostic: Option<ItemDiagnostic>,
    summaries: Option<std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>>,
}

impl SharedConformancePrefixOutput {
    /// Move pre-funded owners into a prefix representation without copying rows.
    /// The producer independently establishes applicability of native summaries.
    /// Returns `None` for summaries contradicting an actual invalid-request
    /// disposition or an incomplete-input terminal.
    #[implements("FR-990-AC-19", "FR-621-AC-42")]
    pub fn from_terminal(
        observations: usize,
        raw: std::sync::Arc<ProtocolConformanceOutput>,
        terminal: &TerminalRecord,
        cause: Option<Box<ItemCause>>,
        diagnostic: Option<ItemDiagnostic>,
        summaries: Option<std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>>,
    ) -> Option<Self> {
        let invalid_request = matches!(terminal.value(), TerminalValue::Declined { .. })
            && (terminal.disposition_detail().is_some()
                || (terminal.settled_by_disposition()
                    && terminal.diagnostic().zip(diagnostic.as_ref()).is_some_and(
                        |(original, supplied)| {
                            original.code() == supplied.code && original.cause() == supplied.cause
                        },
                    )));
        let incomplete_input = matches!(
            terminal.value(),
            TerminalValue::Declined {
                cause: crate::proof_result::ProofRefusalCause::IncompleteInput,
                ..
            }
        );
        if (invalid_request || incomplete_input) && summaries.is_some() {
            return None;
        }
        Some(Self {
            observations,
            raw,
            label: (!invalid_request).then(|| ItemLabel::of(terminal.value())),
            cause: if invalid_request { None } else { cause },
            diagnostic,
            summaries,
        })
    }

    /// Borrow this prefix's original raw owner.
    #[implements("FR-990-AC-19", "FR-621-AC-42")]
    pub fn output(&self) -> &ProtocolConformanceOutput {
        &self.raw
    }

    #[implements("FR-990-AC-19", "FR-1052-AC-9")]
    fn serialize_publication<S: serde::Serializer>(
        &self,
        serializer: S,
        withheld: bool,
    ) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut output = serializer.serialize_map(None)?;
        if let Some(cause) = &self.cause {
            output.serialize_entry("cause", cause)?;
        }
        if let Some(diagnostic) = &self.diagnostic {
            output.serialize_entry("diagnostic", diagnostic)?;
        }
        if let Some(summaries) = &self.summaries {
            output.serialize_entry("instance_recovery", summaries.as_slice())?;
        }
        output.serialize_entry("observations", &self.observations)?;
        if let Some(label) = self.label {
            let label = if withheld && label == ItemLabel::Proved {
                ItemLabel::Inconclusive
            } else {
                label
            };
            output.serialize_entry("label", &label)?;
        }
        output.serialize_entry("obligations", &self.raw.obligations)?;
        output.end()
    }
}

impl serde::Serialize for SharedConformancePrefixOutput {
    #[implements("FR-990-AC-19")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.serialize_publication(serializer, false)
    }
}

struct SharedPrefixPublication<'a>(&'a SharedConformancePrefixOutput, bool);
impl serde::Serialize for SharedPrefixPublication<'_> {
    #[implements("FR-990-AC-19", "FR-1052-AC-9")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.serialize_publication(serializer, self.1)
    }
}

struct SharedPrefixPublications<'a>(&'a [SharedConformancePrefixOutput], bool);
impl serde::Serialize for SharedPrefixPublications<'_> {
    #[implements("FR-990-AC-19", "FR-1052-AC-9")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut output = serializer.serialize_seq(Some(self.0.len()))?;
        for prefix in self.0 {
            output.serialize_element(&SharedPrefixPublication(prefix, self.1))?;
        }
        output.end()
    }
}

// Insert in the original outcome owner alongside SharedConformancePrefixOutput.
impl SharedConformancePrefixOutput {
    /// Move a pre-funded projection of this prefix's original raw obligations
    /// into its existing publication field table. This grants no native authority.
    ///
    /// # Errors
    /// Preserves original admission/resource/cancellation errors. Missing raw
    /// rows or metadata outside the prepared native family are owner invariants.
    #[implements("FR-990-AC-19", "FR-621-AC-42", "FR-895-AC-58")]
    pub fn payload_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
        &self,
        mut raw_payload: serde_json::Value,
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<serde_json::Value, crate::NativeProtocolPrefixRefusal> {
        use filament_contract_model::NativeJoinChargeKind as K;
        // Verify the actual original owner and observe its latched first denial
        // before touching or copying any metadata.
        crate::protocol_analysis::admit_native_protocol_charge(
            system,
            original,
            cancel,
            K::Work,
            0,
            locus,
        )?;
        let raw = raw_payload
            .as_object_mut()
            .ok_or(crate::NativeProtocolPrefixRefusal::Fault(
                "prepared recording prefix raw payload is an object",
            ))?;
        crate::protocol_analysis::admit_native_protocol_charge(
            system,
            original,
            cancel,
            K::Work,
            (raw.len() as u128 + 1) * ("obligations".len() as u128 + 1),
            locus,
        )?;
        let obligations =
            raw.remove("obligations")
                .ok_or(crate::NativeProtocolPrefixRefusal::Fault(
                    "prepared recording prefix owns its original obligations",
                ))?;
        if !obligations.is_array() {
            return Err(crate::NativeProtocolPrefixRefusal::Fault(
                "prepared prefix obligations are an array",
            ));
        }
        let mut output = serde_json::Map::new();
        if let Some(cause) = self.cause.as_deref() {
            let value = shared_prefix_cause_payload(cause, system, original, cancel, locus)?;
            shared_prefix_payload_member(
                &mut output,
                "cause",
                value,
                system,
                original,
                cancel,
                locus,
            )?;
        }
        if let Some(diagnostic) = &self.diagnostic {
            let value =
                shared_prefix_diagnostic_payload(diagnostic, system, original, cancel, locus)?;
            shared_prefix_payload_member(
                &mut output,
                "diagnostic",
                value,
                system,
                original,
                cancel,
                locus,
            )?;
        }
        if let Some(summaries) = &self.summaries {
            let value = crate::project_native_protocol_output(
                system,
                original,
                cancel,
                summaries.as_slice(),
                locus,
            )?;
            shared_prefix_payload_member(
                &mut output,
                "instance_recovery",
                value,
                system,
                original,
                cancel,
                locus,
            )?;
        }
        let count = shared_prefix_unsigned_payload(
            self.observations as u128,
            system,
            original,
            cancel,
            locus,
        )?;
        shared_prefix_payload_member(
            &mut output,
            "observations",
            count,
            system,
            original,
            cancel,
            locus,
        )?;
        if let Some(label) = self.label {
            let label =
                crate::project_native_protocol_output(system, original, cancel, &label, locus)?;
            shared_prefix_payload_member(
                &mut output,
                "label",
                label,
                system,
                original,
                cancel,
                locus,
            )?;
        }
        shared_prefix_payload_member(
            &mut output,
            "obligations",
            obligations,
            system,
            original,
            cancel,
            locus,
        )?;
        Ok(serde_json::Value::Object(output))
    }
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_payload_member<M: fsl_eval::simulation::protocol::MemoryModel>(
    object: &mut serde_json::Map<String, serde_json::Value>,
    name: &str,
    value: serde_json::Value,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), crate::NativeProtocolPrefixRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    crate::protocol_analysis::admit_native_protocol_charge(
        system,
        original,
        cancel,
        K::Work,
        (name.len() as u128 + 1) * (object.len() as u128 + 1),
        locus,
    )?;
    // The original Admission JSON builder's object-node metadata tariff.
    crate::protocol_analysis::admit_native_protocol_charge(
        system,
        original,
        cancel,
        K::Storage,
        (4 * std::mem::size_of::<(String, serde_json::Value)>()) as u128 + name.len() as u128,
        locus,
    )?;
    let mut key = String::new();
    key.try_reserve_exact(name.len()).map_err(|_| {
        crate::NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation {
                    requested: name.len(),
                },
            ),
        )
    })?;
    key.push_str(name);
    object.insert(key, value);
    Ok(())
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_cause_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    cause: &ItemCause,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<serde_json::Value, crate::NativeProtocolPrefixRefusal> {
    crate::protocol_analysis::admit_native_protocol_charge(
        system,
        original,
        cancel,
        filament_contract_model::NativeJoinChargeKind::Work,
        // The exhaustive pattern below inspects each of ItemCause's 70
        // original fields once, including its six permitted borrowed fields.
        70,
        locus,
    )?;
    // Exhaustive typed admission of the original native header's closed cause.
    // No unrelated protocol-identity serializer is run to inspect its shape.
    let ItemCause {
        kind,
        code,
        source,
        limit,
        value,
        setting,
        provider_type: None,
        store: None,
        spill_operation: None,
        storage_category: None,
        segment: None,
        search_reason: None,
        at: None,
        locus: None,
        cause: None,
        message: None,
        parity: None,
        depth: None,
        horizon: None,
        jumps: None,
        exhaustive: None,
        hypothesis: None,
        result: None,
        premise: None,
        proof_basis: None,
        certification: None,
        rule: None,
        certificate_at: None,
        defect: None,
        required: None,
        count: None,
        min_count: None,
        fingerprint_bits: None,
        fingerprint_seed: None,
        fingerprint_key_inputs: None,
        counter: None,
        lower: None,
        upper: None,
        boundary_states: None,
        max_depth: None,
        reduction: None,
        form: None,
        population: None,
        initial: None,
        generator: None,
        sources: None,
        refusal: None,
        models: None,
        total: None,
        bound: None,
        field: None,
        states: None,
        failures: None,
        predicate: None,
        operation: None,
        requested: None,
        recompiled: None,
        tool: None,
        primary: None,
        cross_check: None,
        state: None,
        idle_tail: None,
        identity: None,
        transition: None,
        post_state_count: None,
        post_states: None,
        reason: None,
        fields: None,
        value_path: None,
        occurrence_index: None,
    } = cause
    else {
        return Err(crate::NativeProtocolPrefixRefusal::Fault(
            "prepared prefix cause is in the original closed native family",
        ));
    };
    let mut output = serde_json::Map::new();
    macro_rules! member {
        ($name:literal,$value:expr) => {{
            let value =
                crate::project_native_protocol_output(system, original, cancel, $value, locus)?;
            shared_prefix_payload_member(
                &mut output,
                $name,
                value,
                system,
                original,
                cancel,
                locus,
            )?;
        }};
    }
    if let Some(kind) = kind {
        member!("kind", kind);
    }
    if let Some(code) = code {
        member!("code", code.as_str());
    }
    if let Some(source) = source {
        member!("source", cancel_source_text(*source));
    }
    if let Some(limit) = limit {
        let CauseLimit::Name(name) = limit else {
            return Err(crate::NativeProtocolPrefixRefusal::Fault(
                "prepared native prefix limit is its original name",
            ));
        };
        member!("limit", name);
    }
    if let Some(value) = value {
        let projected =
            shared_prefix_unsigned_payload(u128::from(*value), system, original, cancel, locus)?;
        shared_prefix_payload_member(
            &mut output,
            "value",
            projected,
            system,
            original,
            cancel,
            locus,
        )?;
    }
    if let Some(setting) = setting {
        member!("setting", setting);
    }
    Ok(serde_json::Value::Object(output))
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_diagnostic_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    diagnostic: &ItemDiagnostic,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<serde_json::Value, crate::NativeProtocolPrefixRefusal> {
    let mut output = serde_json::Map::new();
    let code =
        crate::project_native_protocol_output(system, original, cancel, diagnostic.code, locus)?;
    shared_prefix_payload_member(&mut output, "code", code, system, original, cancel, locus)?;
    if !diagnostic.cause.is_empty() {
        let cause = crate::project_native_protocol_output(
            system,
            original,
            cancel,
            diagnostic.cause,
            locus,
        )?;
        shared_prefix_payload_member(&mut output, "cause", cause, system, original, cancel, locus)?;
    }
    let detail = shared_prefix_detail_payload(&diagnostic.detail, system, original, cancel, locus)?;
    shared_prefix_payload_member(
        &mut output,
        "detail",
        detail,
        system,
        original,
        cancel,
        locus,
    )?;
    Ok(serde_json::Value::Object(output))
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_detail_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    mut detail: &ItemDiagnosticDetail,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<serde_json::Value, crate::NativeProtocolPrefixRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    loop {
        crate::protocol_analysis::admit_native_protocol_charge(
            system,
            original,
            cancel,
            K::Work,
            1,
            locus,
        )?;
        match detail {
            ItemDiagnosticDetail::Shared(shared) => detail = &shared.item().detail,
            ItemDiagnosticDetail::Ordinary(fields) => {
                let mut output = serde_json::Map::new();
                let mut fields = fields.iter();
                loop {
                    crate::protocol_analysis::admit_native_protocol_charge(
                        system,
                        original,
                        cancel,
                        K::Work,
                        1,
                        locus,
                    )?;
                    let Some((name, value)) = fields.next() else {
                        break;
                    };
                    let cloned = crate::clone_recording_read_json(original, cancel, value, locus)?;
                    shared_prefix_payload_member(
                        &mut output,
                        name,
                        cloned,
                        system,
                        original,
                        cancel,
                        locus,
                    )?;
                }
                return Ok(serde_json::Value::Object(output));
            }
            ItemDiagnosticDetail::Recording(fields) => {
                let mut output = serde_json::Map::new();
                let mut names = RecordingHeaderStorage::FIELDS.iter().enumerate();
                loop {
                    crate::protocol_analysis::admit_native_protocol_charge(
                        system,
                        original,
                        cancel,
                        K::Work,
                        1,
                        locus,
                    )?;
                    let Some((at, name)) = names.next() else {
                        break;
                    };
                    if fields.used & (1 << at) == 0 {
                        continue;
                    }
                    let value = &fields.values[at];
                    let projected = match value.scalar {
                        RecordingHeaderScalar::Text => crate::project_native_protocol_output(
                            system,
                            original,
                            cancel,
                            value.text.as_str(),
                            locus,
                        )?,
                        RecordingHeaderScalar::Static(value) => {
                            crate::project_native_protocol_output(
                                system, original, cancel, value, locus,
                            )?
                        }
                        RecordingHeaderScalar::Unsigned(value) => {
                            shared_prefix_unsigned_payload(value, system, original, cancel, locus)?
                        }
                        RecordingHeaderScalar::Signed(value) => {
                            shared_prefix_signed_payload(value, system, original, cancel, locus)?
                        }
                        RecordingHeaderScalar::Bool(value) => {
                            crate::project_native_protocol_output(
                                system, original, cancel, &value, locus,
                            )?
                        }
                        RecordingHeaderScalar::Null => serde_json::Value::Null,
                    };
                    shared_prefix_payload_member(
                        &mut output,
                        name,
                        projected,
                        system,
                        original,
                        cancel,
                        locus,
                    )?;
                }
                return Ok(serde_json::Value::Object(output));
            }
        }
    }
}

// Factor the EXISTING cancel_source match through this name helper, so both
// the legacy serializer and this field projection share its original vocabulary.
fn cancel_source_text(source: CancelCause) -> &'static str {
    match source {
        CancelCause::Requested => "requested",
        CancelCause::Deadline => "deadline",
    }
}

/// Admit the public primitive Number constructor's actual decimal buffer before
/// its bounded formatter and owned text copy. No numeric text is parsed here.
#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_integer_buffer(
    mut magnitude: u128,
    negative: bool,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<
        '_,
        impl fsl_eval::simulation::protocol::MemoryModel,
    >,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), crate::NativeProtocolPrefixRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let mut digits = 1u128;
    loop {
        crate::protocol_analysis::admit_native_protocol_charge(
            system,
            original,
            cancel,
            K::Work,
            1,
            locus,
        )?;
        if magnitude < 10 {
            break;
        }
        magnitude /= 10;
        digits += 1;
    }
    let bytes = digits + u128::from(negative);
    crate::protocol_analysis::admit_native_protocol_charge(
        system,
        original,
        cancel,
        K::Work,
        bytes * 2 + 1,
        locus,
    )?;
    crate::protocol_analysis::admit_native_protocol_charge(
        system,
        original,
        cancel,
        K::Storage,
        bytes,
        locus,
    )
}
#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_unsigned_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: u128,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<serde_json::Value, crate::NativeProtocolPrefixRefusal> {
    shared_prefix_integer_buffer(value, false, system, original, cancel, locus)?;
    // serde_json's public From<u128> uses its bounded itoa buffer then copies
    // the admitted digits. Its infallible copy has the existing owned-number
    // clone's allocator limitation; no parser or hidden TOKEN is involved.
    Ok(serde_json::Value::Number(serde_json::Number::from(value)))
}
#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_signed_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: i128,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<serde_json::Value, crate::NativeProtocolPrefixRefusal> {
    crate::protocol_analysis::admit_native_protocol_charge(
        system,
        original,
        cancel,
        filament_contract_model::NativeJoinChargeKind::Work,
        1,
        locus,
    )?;
    shared_prefix_integer_buffer(
        value.unsigned_abs(),
        value < 0,
        system,
        original,
        cancel,
        locus,
    )?;
    Ok(serde_json::Value::Number(serde_json::Number::from(value)))
}

/// The assessment of the first `observations` observations of a recording.
#[derive(Debug, Serialize)]
pub struct ConformancePrefixOutput {
    /// Original native disposition cause when this prefix lacks authority.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cause: Option<Box<ItemCause>>,
    /// Original native disposition diagnostic; it establishes no provenance alone.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<ItemDiagnostic>,
    /// Final summaries for this prefix, only when native authority is available.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub instance_recovery: Option<Vec<ConformanceInstanceRecoveryOutput>>,
    /// How many observations the prefix holds.
    pub observations: usize,
    /// The prefix's global label.
    pub label: String,
    /// One result per protocol obligation of the prefix.
    pub obligations: Vec<ConformanceObligationOutput>,
}

impl ConformancePrefixOutput {
    /// Project an actual incomplete-input terminal without changing raw rows.
    /// Other terminal families return `None` rather than manufacturing a disposition.
    #[implements("FR-990-AC-19")]
    pub fn with_incomplete_input(mut self, terminal: &mut TerminalRecord) -> Option<Self> {
        if !matches!(
            terminal.value(),
            TerminalValue::Declined {
                cause: crate::proof_result::ProofRefusalCause::IncompleteInput,
                ..
            }
        ) {
            return None;
        }
        let projected = OutcomeItem::from_terminal(terminal);
        let ItemCauseMember::Present { cause: Some(cause) } = projected.cause else {
            return None;
        };
        self.label = "declined".to_owned();
        self.cause = Some(cause);
        self.diagnostic = Some(projected.diagnostic?);
        self.instance_recovery = None;
        Some(self)
    }
}

/// The per-channel `max_messages` method bound a protocol run used.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceMessageBoundOutput {
    /// The configured bound (4 when unset).
    pub value: u64,
    /// Whether an offered send reached the bound.
    pub reached: bool,
}

/// The command-level identity under which a protocol recording was provisioned.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceRecordingIdentity {
    /// The authority that provisioned the recording.
    pub authority: String,
    /// The provisioned recording identity.
    pub identity: String,
}

/// The in-process replay result for a global-conformance counterexample.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ConformanceReplayOutput {
    /// Whether replay reproduced the claimed violation.
    pub reproduced: bool,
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

/// A reached state-graph limit on FR-331's accounting record.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
struct ReachedLimitWire {
    limit: &'static str,
    value: u64,
    setting: &'static str,
}

/// The catalogued reason of an undefined value: the kernel's own spelling,
/// a family record's reason, or `insufficient-data` for a window.
pub fn undefined_reason(cause: &UndefinedCause) -> &'static str {
    match cause {
        UndefinedCause::Kernel(reason) => kernel_undefined_reason(reason.clone()),
        UndefinedCause::Family(record) => record.reason.as_str(),
        UndefinedCause::InsufficientData(_) => "insufficient-data",
    }
}

/// FSpec FR-409's `measured` label and FR-331 cause of a statistical
/// verdict: `undefined-evaluation{where, cause}` for a rejection by an
/// undefined sample, `where` naming its test, trace and position, the
/// undecided cause for `undecided`, no cause otherwise.
fn measured(verdict: &StatisticalVerdict) -> (&'static str, Option<ItemCause>) {
    match verdict.decision {
        Decision::Accepted => ("accepted", None),
        Decision::Rejected => (
            "rejected",
            verdict
                .tests
                .iter()
                .find_map(|test| test.undefined.as_ref())
                .map(|undefined| {
                    ItemCause::undefined_evaluation(
                        format!(
                            "test {}, trace {}, position {}",
                            undefined.test, undefined.trace, undefined.evaluation.site.position
                        ),
                        undefined_reason(&undefined.evaluation.cause),
                    )
                }),
        ),
        Decision::Undecided(cause) => ("undecided", Some(ItemCause::kind(cause.name()))),
    }
}

impl OutcomeItem {
    /// The FR-331 cause member of a terminal record, without copying its
    /// native cause or consuming the record's diagnostic fields.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    pub(crate) fn cause_value(record: &TerminalRecord) -> Option<serde_json::Value> {
        let item = Self::terminal_item(record);
        let ItemCauseMember::Present { cause: Some(cause) } = item.cause else {
            return None;
        };
        serde_json::to_value(cause).ok()
    }

    /// Whether the item's cause is a `certificate-rejected` whose rule FSpec
    /// FR-331 does not list at its locus.
    fn has_unlisted_rejection_pair(&self) -> bool {
        let ItemCauseMember::Present { cause: Some(cause) } = &self.cause else {
            return false;
        };
        match (&cause.rule, &cause.certificate_at) {
            (Some(rule), Some(at)) => !rule.listed_at(at.as_locus()),
            _ => false,
        }
    }

    /// The item an FR-331 terminal record settles. A vacuous proof is
    /// `inconclusive` with its vacuity cause, never `proved`.
    /// Moves the record's original diagnostic stream into the item.
    #[implements("FR-290-AC-16")]
    #[implements("FSpec-FR-331-AC-39")]
    #[implements("FSpec-FR-331-AC-74")]
    #[implements("FR-226-AC-6")]
    #[implements("FR-159-AC-3")]
    #[implements("FR-621-AC-15")]
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    pub fn from_terminal(record: &mut TerminalRecord) -> Self {
        let mut item = Self::terminal_item(record);
        item.load_buffering_diagnostics = record.take_load_buffering_diagnostics();
        item
    }

    #[implements("FR-290-AC-16", "FSpec-FR-331-AC-39", "FSpec-FR-331-AC-74")]
    #[implements("FR-226-AC-6", "FR-159-AC-3", "FR-621-AC-15")]
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    fn terminal_item(record: &TerminalRecord) -> Self {
        Self::terminal_item_with_basis(record, BasisPreparation::Legacy)
    }

    #[implements("FSpec-FR-331-AC-87")]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn terminal_item_with_basis(
        record: &TerminalRecord,
        mut preparation: BasisPreparation,
    ) -> Self {
        let value = record.value();
        let result = ItemLabel::of(value);
        let cause = match value {
            TerminalValue::Shared(_) => unreachable!("record.value resolves shared storage"),
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                ..
            }
            | TerminalValue::Inconclusive(_)
            | TerminalValue::ProofView(_) => value
                .inconclusive_cause()
                .map(|cause| ItemCause::inconclusive_with_basis(&cause, &mut preparation)),
            TerminalValue::Proved { .. } | TerminalValue::Tested | TerminalValue::Refuted => None,
            TerminalValue::Unsupported(UnavailabilityCause::Disposition) => None,
            TerminalValue::Declined { cause, code } => Some(ItemCause {
                code: Some(match code {
                    DeclineCode::Fsl(code) => code.as_str().to_owned(),
                    DeclineCode::Std001(code) => code.as_str().to_owned(),
                }),
                ..ItemCause::kind(cause.as_str())
            }),
            TerminalValue::Unsupported(cause) => {
                let mut item = ItemCause {
                    code: cause.code().map(str::to_owned),
                    ..ItemCause::kind(cause.as_str())
                };
                match cause {
                    UnavailabilityCause::UnsupportedReduction { reduction } => {
                        item.reduction = Some(reduction.as_str());
                    }
                    UnavailabilityCause::NotMarkov(cause) => {
                        item.state = Some((&cause.state).into());
                        item.transition = Some(record.backend_transition().map_or_else(
                            || {
                                CauseTransition::Native(TransitionIdentity::owned(
                                    cause.drawn_transition.clone(),
                                ))
                            },
                            |written| CauseTransition::Backend(written.clone()),
                        ));
                        item.post_state_count = Some(cause.post_states);
                        item.post_states =
                            Some(cause.post_state_examples.iter().map(Into::into).collect());
                    }
                    UnavailabilityCause::StatisticalRequest(refusal) => {
                        item.refusal = Some(refusal.as_str());
                    }
                    UnavailabilityCause::TotalAboveDrawRange { total } => {
                        item.total = Some(total.to_string());
                    }
                    UnavailabilityCause::WeakAccessShape { failures } => {
                        item.failures = Some(failures.iter().map(Into::into).collect());
                    }
                    UnavailabilityCause::RecoveryView { predicate } => {
                        item.predicate = Some(predicate.clone());
                    }
                    UnavailabilityCause::StrictClockConstraint { span } => {
                        item.at = Some(ItemWhere::Text(format!("{}..{}", span.start, span.end)));
                    }
                    UnavailabilityCause::DelayDistribution { operation } => {
                        item.operation = Some(operation.clone());
                    }
                    UnavailabilityCause::ZeroDelayCycle { states } => {
                        item.states = Some(ItemCauseStates::Cycle(states.clone()));
                    }
                    UnavailabilityCause::TimedFormShape { span, claim, .. } => match claim {
                        Some(claim) => item.locus = Some(ItemLocus::Claim(WireLocus::of(claim))),
                        None => {
                            item.at = Some(ItemWhere::Text(format!("{}..{}", span.start, span.end)))
                        }
                    },
                    UnavailabilityCause::ValueCheck { reason, .. } => {
                        item.refusal = Some(reason.as_str());
                    }
                    UnavailabilityCause::ContractCheck { reason, .. } => {
                        item.refusal = Some(reason.as_str());
                    }
                    UnavailabilityCause::ContractCrossModelState { models, .. } => {
                        item.refusal = Some("cross-model-state");
                        item.models = Some(models.clone());
                    }
                    UnavailabilityCause::ProtocolAnalysis(unsupported) => {
                        item.at = crate::protocol_analysis::node_text(&unsupported.node)
                            .ok()
                            .map(ItemWhere::Text);
                        item.message.clone_from(&unsupported.detail);
                    }
                    UnavailabilityCause::SolverAbsent
                    | UnavailabilityCause::HybridProviderAbsent
                    | UnavailabilityCause::BackendAbsent
                    | UnavailabilityCause::Disposition
                    | UnavailabilityCause::MissingFairnessPremise { .. }
                    | UnavailabilityCause::UnsupportedHyperForm { .. }
                    | UnavailabilityCause::UnsupportedSmtFragment
                    | UnavailabilityCause::ConfidenceBeyondPrecision
                    | UnavailabilityCause::PunctualInterval { .. } => {}
                    UnavailabilityCause::NotStochastic { state, identity } => {
                        item.state = Some(match state {
                            crate::proof_result::NotStochasticState::Model(state) => state.into(),
                            crate::proof_result::NotStochasticState::Product(key) => {
                                fsl_eval::simulation::StateKey::from_canonical_bytes(
                                    key.as_bytes().to_vec(),
                                )
                                .into()
                            }
                        });
                        item.identity = Some(record.backend_transition().map_or_else(
                            || CauseTransition::Native(TransitionIdentity::owned(identity.clone())),
                            |written| CauseTransition::Backend(written.clone()),
                        ));
                    }
                    UnavailabilityCause::NotStochasticIdleTail { state } => {
                        item.state = Some(state.into());
                        item.idle_tail = Some(true);
                    }
                }
                Some(item)
            }
            TerminalValue::Incomplete(cause) => {
                let mut item = ItemCause::kind(cause.as_str());
                match cause {
                    IncompleteCause::Cancelled { source } => item.source = Some(*source),
                    IncompleteCause::LimitReached {
                        limit,
                        value,
                        required,
                    } => {
                        item.limit = Some(CauseLimit::Name(limit.as_str()));
                        item.value = Some(*value);
                        item.setting = Some(limit.setting());
                        item.required = required.as_ref().map(ToString::to_string);
                    }
                    IncompleteCause::IdleTailUndecided(stop) => {
                        item.state = Some((&stop.state).into());
                        item.search_reason = Some(stop.reason.as_str());
                    }
                    IncompleteCause::PrecisionBudget { lower, upper } => {
                        item.lower = Some((**lower).clone());
                        item.upper = Some((**upper).clone());
                    }
                    IncompleteCause::UnresolvedDynamics => {
                        item.search_reason = Some("unresolved-dynamics");
                    }
                    IncompleteCause::CertificateUnchecked => {
                        item.search_reason = Some("certificate-unchecked");
                    }
                    IncompleteCause::RouteUnavailableRegionMdp => {
                        item.search_reason = Some("region-mdp");
                    }
                    IncompleteCause::TimedOut | IncompleteCause::ResourceExhausted => {}
                    IncompleteCause::FamilySemanticIncomplete(_)
                    | IncompleteCause::RetainedFamilySemanticIncomplete(_)
                    | IncompleteCause::SharedFamilySemanticIncomplete(_) => {}
                }
                Some(item)
            }
            TerminalValue::IncompleteShared(cause) => {
                let cause = cause.as_ref();
                let mut item = ItemCause::kind(cause.as_str());
                match cause {
                    IncompleteCause::Cancelled { source } => item.source = Some(*source),
                    IncompleteCause::LimitReached {
                        limit,
                        value,
                        required,
                    } => {
                        item.limit = Some(CauseLimit::Name(limit.as_str()));
                        item.value = Some(*value);
                        item.setting = Some(limit.setting());
                        item.required = required.as_ref().map(ToString::to_string);
                    }
                    IncompleteCause::IdleTailUndecided(stop) => {
                        item.state = Some((&stop.state).into());
                        item.search_reason = Some(stop.reason.as_str());
                    }
                    IncompleteCause::PrecisionBudget { lower, upper } => {
                        item.lower = Some((**lower).clone());
                        item.upper = Some((**upper).clone());
                    }
                    IncompleteCause::UnresolvedDynamics => {
                        item.search_reason = Some("unresolved-dynamics");
                    }
                    IncompleteCause::CertificateUnchecked => {
                        item.search_reason = Some("certificate-unchecked");
                    }
                    IncompleteCause::RouteUnavailableRegionMdp => {
                        item.search_reason = Some("region-mdp");
                    }
                    IncompleteCause::TimedOut | IncompleteCause::ResourceExhausted => {}
                    IncompleteCause::FamilySemanticIncomplete(_)
                    | IncompleteCause::RetainedFamilySemanticIncomplete(_)
                    | IncompleteCause::SharedFamilySemanticIncomplete(_) => {}
                }
                Some(item)
            }
            TerminalValue::ToolFailed(failure) => {
                let mut item = ItemCause::kind("tool-failure");
                item.defect = Some(failure.defect());
                if let Some((limit, value)) = failure.byte_counts() {
                    item.limit = Some(CauseLimit::Bytes(limit));
                    item.value = Some(value);
                }
                Some(item)
            }
            TerminalValue::Failed => record.diagnostic().map(|diagnostic| ItemCause {
                code: Some(diagnostic.code().to_owned()),
                ..ItemCause::kind(diagnostic.cause())
            }),
            TerminalValue::SpillStorageFailed(failure) => Some(ItemCause {
                kind: None,
                provider_type: Some("spill-storage-failed"),
                store: Some(failure.store),
                spill_operation: Some(failure.operation),
                storage_category: Some(failure.category),
                segment: failure.segment,
                ..ItemCause::kind("spill-storage-failed")
            }),
            TerminalValue::Measured(verdict) => measured(verdict).1,
        };
        let (basis, certification) = match value.proof_view() {
            Some((basis, certification)) => {
                if result == ItemLabel::Proved {
                    (
                        Some(record.backend_basis().map_or_else(
                            || match record.storage_value().proof_source() {
                                Some(source) => {
                                    ProofBasisOutput::SharedSource(std::sync::Arc::clone(source))
                                }
                                None => preparation.take_or_legacy(basis),
                            },
                            |basis| ProofBasisOutput::Backend(basis.clone()),
                        )),
                        Some(certification),
                    )
                } else {
                    (None, None)
                }
            }
            None => (None, None),
        };
        let measured = match value {
            TerminalValue::Shared(_) => unreachable!("record.value resolves shared storage"),
            TerminalValue::Measured(verdict) => Some(measured(verdict).0),
            TerminalValue::Proved { .. }
            | TerminalValue::ProofView(_)
            | TerminalValue::Tested
            | TerminalValue::Refuted
            | TerminalValue::Declined { .. }
            | TerminalValue::Unsupported(_)
            | TerminalValue::Incomplete(_)
            | TerminalValue::IncompleteShared(_)
            | TerminalValue::Inconclusive(_)
            | TerminalValue::Failed
            | TerminalValue::SpillStorageFailed(_)
            | TerminalValue::ToolFailed(_) => None,
        };
        let diagnostic = if let Some(shared) = record.recording_diagnostic() {
            Some(shared.shared_item())
        } else {
            match (
                record
                    .disposition_detail()
                    .or_else(|| record.diagnostic_detail()),
                record.diagnostic(),
            ) {
                (Some(detail), Some(code)) => Some(ItemDiagnostic {
                    code: code.code(),
                    cause: code.cause(),
                    detail: ItemDiagnosticDetail::Ordinary(detail.clone()),
                }),
                _ => None,
            }
        };
        // FR-286, FR-621: a record settled by an `invalid-request`
        // disposition carries its diagnostic, and no `result` and no `cause`.
        let invalid_request =
            matches!(value, TerminalValue::Declined { .. }) && record.has_disposition_diagnostic();
        // A verdict with a member no spelling exists for is an internal
        // failure of the item, never a document with the member missing.
        let (verdict, result, cause, category) = match value {
            TerminalValue::Measured(measured_verdict) => {
                match record
                    .backend_verdict()
                    .map(|wire| Ok(VerdictOutput::Backend(wire.clone())))
                    .unwrap_or_else(|| {
                        statistical_verdict_wire(measured_verdict).map(VerdictOutput::Native)
                    }) {
                    Ok(wire) => (Some(wire), result, cause, value.category()),
                    Err(_) => (
                        None,
                        ItemLabel::Failed,
                        Some(ItemCause::kind("internal-fault")),
                        TerminalValue::Failed.category(),
                    ),
                }
            }
            _ => (None, result, cause, value.category()),
        };
        let measured = measured.filter(|_| verdict.is_some());
        let notes = match value {
            TerminalValue::Measured(measured_verdict) if verdict.is_some() => {
                let mut notes: Vec<ItemNote> = omitted_witnesses(measured_verdict)
                    .into_iter()
                    .map(ItemNote::WitnessOmitted)
                    .collect();
                if let Some(note) = witnesses_beyond_limit(measured_verdict) {
                    notes.push(ItemNote::WitnessesBeyondLimit(note));
                }
                notes
            }
            _ => Vec::new(),
        };
        Self {
            request_index: record.request_index().get(),
            record: Some(OutcomeItemRecord::from_terminal(record, diagnostic.clone())),
            result: (!invalid_request).then_some(result),
            label: result,
            cause: if invalid_request
                || matches!(
                    value,
                    TerminalValue::Unsupported(UnavailabilityCause::Disposition)
                ) {
                ItemCauseMember::Omitted {}
            } else {
                ItemCauseMember::Present {
                    cause: cause.map(Box::new),
                }
            },
            diagnostic,
            diagnostics: ItemDiagnostics::from_recording(
                record.recording_document_diagnostics().cloned(),
            ),
            basis,
            certification,
            cross_check: value
                .proof_view()
                .is_some()
                .then(|| record.cross_check().cloned())
                .flatten(),
            accounting: accounting::OutcomeAccounting::from_terminal(record),
            load_buffering_diagnostics: None,
            measured,
            verdict,
            notes,
            limit_reached: None,
            position: None,
            counterexample: None,
            decisive: None,
            witness: None,
            evidence: None,
            certificate_document: None,
            instance: None,
            count: None,
            min_count: None,
            clause: None,
            axes: None,
            protocol_conformance: None,
            shared_recording_output: None,
            category,
        }
    }

    /// Build and fund one terminal row's complete outcome wire value under
    /// the originating request's shared output owner.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn wire_from_terminal_using(
        record: &TerminalRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<serde_json::Value, crate::CauseCodecError> {
        let item = Self::terminal_item_using(record, owner)?.borrow_terminal_diagnostics(record);
        Self::admit_wire_bytes(&item, owner)?;
        Ok(serde_json::to_value(item)?)
    }

    /// Build one terminal item while retaining its typed incomplete cause
    /// until the originating request has funded its projection and wire form.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn from_terminal_using(
        record: &mut TerminalRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, crate::CauseCodecError> {
        let item = Self::terminal_item_using(record, owner)?;
        Self::admit_terminal_item(item, record, owner)
    }

    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn terminal_item_using(
        record: &TerminalRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, crate::CauseCodecError> {
        accounting::ItemAccounting::admit_warning_views(record, owner).map_err(|failure| {
            match failure {
                accounting::AccountingError::OutputAdmission(failure) => {
                    crate::CauseCodecError::OutputAdmission(failure)
                }
                accounting::AccountingError::WarningStorageOverflow => {
                    crate::CauseCodecError::PathAdmissionSizeOverflow
                }
                _ => unreachable!("warning view admission returns only size or output denial"),
            }
        })?;
        let incomplete_cause = record.value().incomplete_cause();
        let family_cause = incomplete_cause.and_then(IncompleteCause::semantic_cause);
        if let Some(cause) = incomplete_cause {
            let additional = std::mem::size_of::<ItemCause>()
                .checked_add(match family_cause {
                    Some(cause) => cause
                        .code
                        .len()
                        .checked_add(cause.cause.len())
                        .and_then(|bytes| bytes.checked_add(2 * std::mem::size_of::<String>()))
                        .ok_or(crate::CauseCodecError::PathAdmissionSizeOverflow)?,
                    None => cause.measured_bytes(),
                })
                .ok_or(crate::CauseCodecError::PathAdmissionSizeOverflow)?;
            owner
                .admit_output_materialization(additional)
                .map_err(crate::CauseCodecError::OutputAdmission)?;
        }
        let preparation = BasisPreparation::for_record(record, owner)?;
        let mut item = Self::terminal_item_with_basis(record, preparation);
        item.accounting = accounting::OutcomeAccounting::from_admitted_terminal(record);
        if let Some(cause) = family_cause {
            let fields = crate::incomplete_fields_json(cause, owner)?;
            let value_path = cause
                .source_value_path()
                .map(|path| crate::runtime_value_path_json(path, Some(owner)))
                .transpose()?;
            if let ItemCauseMember::Present {
                cause: Some(item_cause),
            } = &mut item.cause
            {
                item_cause.code = Some(cause.code.to_owned());
                item_cause.cause = Some(cause.cause.to_owned());
                item_cause.fields = fields;
                item_cause.value_path = value_path;
                item_cause.occurrence_index = cause.occurrence_index;
            }
        }

        Ok(item)
    }

    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn admit_wire_bytes(
        item: &impl Serialize,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<(), crate::CauseCodecError> {
        struct Counter(usize);
        impl std::io::Write for Counter {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0 = self
                    .0
                    .checked_add(bytes.len())
                    .ok_or_else(|| std::io::Error::other("outcome size overflow"))?;
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut counter = Counter(0);
        serde_json::to_writer(&mut counter, item)?;
        owner
            .admit_output_bytes(counter.0)
            .map_err(crate::CauseCodecError::OutputAdmission)
    }

    fn borrow_terminal_diagnostics(
        self,
        record: &TerminalRecord,
    ) -> OutcomeItem<&crate::RecordedDiagnosticStream> {
        match self.try_map_load_buffering_diagnostics(|_| {
            Ok::<
                _,
                (
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(record.load_buffering_diagnostics())
        }) {
            Ok(item) => item,
            Err((_, never)) => match never {},
        }
    }

    #[implements("FR-226-AC-6", "FR-226-AC-16", "FSpec-FR-331-AC-87")]
    fn admit_terminal_item(
        item: Self,
        record: &mut TerminalRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, crate::CauseCodecError> {
        let borrowed = item.borrow_terminal_diagnostics(record);
        Self::admit_wire_bytes(&borrowed, owner)?;
        let mut item = match borrowed.try_map_load_buffering_diagnostics(|_| {
            Ok::<
                _,
                (
                    Option<&crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(None::<crate::RecordedDiagnosticStream>)
        }) {
            Ok(item) => item,
            Err((_, never)) => match never {},
        };
        item.load_buffering_diagnostics = record.take_load_buffering_diagnostics();
        Ok(item)
    }

    /// Build an analyze item through the same request owner, including the
    /// selected counterexample in the cumulative wire-byte admission.
    #[implements("FR-286-AC-14", "FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn from_analyze_using(
        record: &mut TerminalRecord,
        counterexample: Option<serde_json::Value>,
        undefined: Option<(String, String)>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, OutcomeItemError> {
        let item = Self::analyze_item_using(record, counterexample, undefined, owner)?;
        Ok(Self::admit_terminal_item(item, record, owner)?)
    }

    /// Fund an analyze item's complete wire form while borrowing its original
    /// terminal evidence and diagnostic stream from the same request.
    #[implements("FR-286-AC-14", "FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn wire_from_analyze_using(
        record: &TerminalRecord,
        counterexample: Option<serde_json::Value>,
        undefined: Option<(String, String)>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<serde_json::Value, OutcomeItemError> {
        let item = Self::analyze_item_using(record, counterexample, undefined, owner)?
            .borrow_terminal_diagnostics(record);
        Self::admit_wire_bytes(&item, owner)?;
        Ok(serde_json::to_value(item).map_err(crate::CauseCodecError::from)?)
    }

    #[implements("FR-286-AC-4", "FR-286-AC-14", "FSpec-FR-331-AC-87")]
    fn analyze_item_using(
        record: &TerminalRecord,
        counterexample: Option<serde_json::Value>,
        undefined: Option<(String, String)>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, OutcomeItemError> {
        let mut item = match undefined {
            Some((at, cause)) if matches!(record.value(), TerminalValue::Refuted) => {
                Self::undefined_evaluation(record.request_index(), at, cause)
            }
            _ => Self::terminal_item_using(record, owner)?,
        };
        if item.label == ItemLabel::Refuted {
            let counterexample = counterexample.ok_or(OutcomeItemError::MissingCounterexample)?;
            Self::admit_wire_bytes(&counterexample, owner)?;
            item.counterexample = Some(VerdictOutput::Native(counterexample));
        }
        Ok(item)
    }

    /// The item an `analyze` or `prove` terminal record settles, with the
    /// wire spelling of the record's one counterexample (FR-286 "Analyze
    /// items and their counterexamples"). Only a `refuted` item carries it. A
    /// refutation by a claim evaluation undefined at a state, given as
    /// `undefined` (where, why), is `refuted` with cause `undefined-evaluation`
    /// and never the `undefined` label (FR-281).
    ///
    /// # Errors
    ///
    /// [`OutcomeItemError::MissingCounterexample`] for a `refuted` record
    /// given no counterexample; no item is built.
    pub fn from_analyze(
        record: &mut TerminalRecord,
        counterexample: Option<serde_json::Value>,
        undefined: Option<(String, String)>,
    ) -> Result<Self, OutcomeItemError> {
        let mut item = match undefined {
            Some((at, cause)) if matches!(record.value(), TerminalValue::Refuted) => {
                Self::undefined_evaluation(record.request_index(), at, cause)
            }
            _ => Self::terminal_item(record),
        };
        if item.label == ItemLabel::Refuted {
            item.counterexample = Some(VerdictOutput::Native(
                counterexample.ok_or(OutcomeItemError::MissingCounterexample)?,
            ));
        }
        item.load_buffering_diagnostics = record.take_load_buffering_diagnostics();
        Ok(item)
    }

    #[implements("FR-621-AC-42")]
    fn recording_acquisition_item(
        index: RequestIndex,
        diagnostic: filament_semantic_value::catalog::CatalogCode,
        category: Category,
        detail: ItemDiagnosticDetail,
        row: SharedRecordingOutput,
    ) -> Self {
        Self::recording_failure_item(
            index,
            category,
            Some(ItemDiagnostic {
                code: diagnostic.code(),
                cause: diagnostic.cause(),
                detail,
            }),
            row,
        )
    }

    fn recording_failure_item(
        index: RequestIndex,
        category: Category,
        diagnostic: Option<ItemDiagnostic>,
        row: SharedRecordingOutput,
    ) -> Self {
        Self {
            request_index: index.get(),
            record: Some(OutcomeItemRecord {
                settled_by: accounting::AccountingSettlement::Disposition,
                backend: None,
                seed: None,
                witness_samples: None,
                diagnostic: diagnostic.clone(),
            }),
            result: None,
            label: ItemLabel::Declined,
            cause: ItemCauseMember::Omitted {},
            diagnostic,
            diagnostics: ItemDiagnostics::empty(),
            basis: None,
            certification: None,
            cross_check: None,
            accounting: accounting::OutcomeAccounting::from_identity(
                index,
                accounting::AccountingSettlement::Disposition,
            ),
            load_buffering_diagnostics: None,
            measured: None,
            verdict: None,
            notes: Vec::new(),
            limit_reached: None,
            position: None,
            counterexample: None,
            decisive: None,
            witness: None,
            evidence: None,
            certificate_document: None,
            instance: None,
            count: None,
            min_count: None,
            clause: None,
            axes: None,
            protocol_conformance: None,
            shared_recording_output: Some(row),
            category,
        }
    }

    /// Share the protected original accounting without a second copy or allocation.
    #[must_use]
    #[implements("FR-621-AC-42")]
    pub fn with_recording_accounting_owner(
        mut self,
        original: accounting::RecordedRecordingAccounting,
    ) -> Self {
        self.accounting = accounting::OutcomeAccounting::from_recording_owner(original);
        self
    }

    /// Preserve original recording accounting, including its actual refusal.
    #[must_use]
    #[implements("FR-621-AC-42")]
    pub fn with_recording_accounting(
        mut self,
        original: Result<accounting::ItemAccounting, accounting::AccountingError>,
    ) -> Self {
        self.accounting = accounting::OutcomeAccounting::from_original_recording(original);
        self
    }

    /// Attach the same already funded raw recording output without copying rows.
    #[must_use]
    #[implements("FR-621-AC-42")]
    pub fn with_shared_recording_output(mut self, output: SharedRecordingOutput) -> Self {
        self.protocol_conformance = None;
        self.shared_recording_output = Some(output);
        self
    }

    /// Attach the typed FR-990 result members to a global-conformance item.
    #[must_use]
    pub fn with_protocol_conformance(mut self, output: ProtocolConformanceOutput) -> Self {
        self.shared_recording_output = None;
        self.protocol_conformance = Some(output);
        self
    }

    /// The FR-331 item for one settled state-graph claim instance, including
    /// FR-391's method parameters and effective run limits.
    #[implements("FR-628-AC-3", "FR-286-AC-32")]
    pub fn from_state_graph_using(
        record: &mut TerminalRecord,
        graph: &crate::StateGraphRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, OutcomeItemError> {
        let mut item = Self::from_terminal_using(record, owner)?;
        item.accounting = accounting::OutcomeAccounting::from_graph(record.request_index(), graph);
        let output_record = item
            .record
            .as_mut()
            .expect("a state-graph item has its terminal record");
        output_record.seed = Some(graph.seed.to_string());
        output_record.witness_samples = Some(graph.witness_samples);
        item.limit_reached = graph.limit_reached.map(|reached| ReachedLimitWire {
            limit: reached.limit.as_str(),
            value: reached.value,
            setting: reached.limit.setting(),
        });
        Ok(item)
    }

    /// Attach the selected instance of a claim-level state-graph record.
    #[implements("FR-628-AC-4")]
    #[must_use]
    pub fn with_state_graph_instance(mut self, instance: Option<StateGraphInstance>) -> Self {
        self.instance = instance.map(VerdictOutput::Instance);
        self
    }

    /// This state-graph item carrying the FR-393 spelling of its refuting
    /// evidence as `counterexample` and of its witnesses as `evidence`.
    #[must_use]
    pub fn with_graph_evidence(
        mut self,
        counterexample: Option<serde_json::Value>,
        evidence: Option<serde_json::Value>,
    ) -> Self {
        self.counterexample = counterexample.map(VerdictOutput::Native);
        self.evidence = evidence.map(VerdictOutput::Native);
        self
    }

    /// Attach backend graph fields already converted by the actual runtime.
    #[must_use]
    pub fn with_backend_graph_output(
        mut self,
        instance: Option<crate::ReferenceOutput>,
        counterexample: Option<crate::ReferenceOutput>,
        evidence: Option<crate::ReferenceOutput>,
    ) -> Self {
        self.instance = instance.map(VerdictOutput::Backend);
        self.counterexample = counterexample.map(VerdictOutput::Backend);
        self.evidence = evidence.map(VerdictOutput::Backend);
        self
    }

    /// Attach the accepted state-graph certificate's public document.
    #[must_use]
    pub fn with_graph_certificate_document(mut self, document: Option<serde_json::Value>) -> Self {
        self.certificate_document = document;
        self
    }

    /// Attach item-owned FR-286 diagnostics without changing the terminal
    /// record's disposition diagnostic.
    #[implements("FSpec-FR-520-AC-15", "FSpec-FR-331-AC-74")]
    #[must_use]
    pub fn with_outcome_diagnostics(mut self, diagnostics: Vec<OutcomeDiagnostic>) -> Self {
        self.diagnostics.ordinary = diagnostics;
        self
    }

    /// The item whose claim evaluated to an undefined value at `at` for
    /// `cause`: refuted, category violation, never labelled `undefined`.
    pub fn undefined_evaluation(
        request_index: RequestIndex,
        at: impl Into<String>,
        cause: impl Into<String>,
    ) -> Self {
        Self {
            request_index: request_index.get(),
            record: Some(OutcomeItemRecord {
                settled_by: accounting::AccountingSettlement::Result,
                backend: None,
                seed: None,
                witness_samples: None,
                diagnostic: None,
            }),
            result: Some(ItemLabel::Refuted),
            label: ItemLabel::Refuted,
            cause: ItemCauseMember::Present {
                cause: Some(Box::new(ItemCause::undefined_evaluation(at, cause))),
            },
            diagnostic: None,
            diagnostics: ItemDiagnostics::empty(),
            basis: None,
            certification: None,
            cross_check: None,
            accounting: accounting::OutcomeAccounting::from_identity(
                request_index,
                accounting::AccountingSettlement::Result,
            ),
            load_buffering_diagnostics: None,
            measured: None,
            verdict: None,
            notes: Vec::new(),
            limit_reached: None,
            position: None,
            counterexample: None,
            decisive: None,
            witness: None,
            evidence: None,
            certificate_document: None,
            instance: None,
            count: None,
            min_count: None,
            clause: None,
            axes: None,
            protocol_conformance: None,
            shared_recording_output: None,
            category: Category::Violation,
        }
    }

    /// The item's O-16 category.
    pub fn category(&self) -> Category {
        self.category
    }

    /// The item one clause run settles (FR-286 "Monitor documents from clause
    /// runs"). The category is `report.category()`, the catalog's, and the
    /// result label follows from it; a pending or indeterminate run carries
    /// the catalog label and no FR-331 terminal record. The item names its
    /// `clause`.
    ///
    /// # Errors
    ///
    /// [`ClauseRunNotAnItem`] for an internal failure (an evaluator fault
    /// fails the whole request) and for the category inconclusive, which no
    /// clause run settles.
    pub fn from_clause_run(
        request_index: RequestIndex,
        clause: &str,
        report: &ClauseRunReport,
    ) -> Result<Self, ClauseRunNotAnItem> {
        let category = report.category();
        let result = match category {
            Category::Success => ItemLabel::Tested,
            Category::Violation => ItemLabel::Refuted,
            Category::Pending => ItemLabel::Pending,
            Category::Indeterminate => ItemLabel::Indeterminate,
            Category::Incomplete => ItemLabel::Incomplete,
            Category::Unsupported => ItemLabel::Unsupported,
            Category::Refusal => ItemLabel::Declined,
            Category::Undefined => ItemLabel::Undefined,
            Category::Inconclusive | Category::InternalFailure => {
                return Err(ClauseRunNotAnItem::Category(category));
            }
        };
        let record = item_record(report)?;
        Ok(Self {
            request_index: request_index.get(),
            record: None,
            result: Some(result),
            label: result,
            diagnostic: clause_run_diagnostic(report),
            diagnostics: ItemDiagnostics::empty(),
            cause: ItemCauseMember::Present {
                cause: clause_run_cause(report, clause).map(Box::new),
            },
            position: record.position,
            counterexample: record.counterexample.map(VerdictOutput::Native),
            decisive: record.decisive,
            witness: record.witness,
            evidence: None,
            certificate_document: None,
            instance: None,
            count: record.count,
            min_count: record.min_count,
            basis: None,
            certification: None,
            cross_check: None,
            accounting: accounting::OutcomeAccounting::empty(),
            load_buffering_diagnostics: None,
            measured: None,
            verdict: None,
            notes: Vec::new(),
            limit_reached: None,
            clause: Some(clause.to_owned()),
            axes: Some(report.axes()),
            protocol_conformance: None,
            shared_recording_output: None,
            category,
        })
    }

    /// The qualified name of the clause a clause run settled, when this item
    /// came from one.
    pub fn clause(&self) -> Option<&str> {
        self.clause.as_deref()
    }

    /// The item's result label.
    pub fn result(&self) -> ItemLabel {
        self.label
    }

    /// The zero-based index of the request this item settles.
    pub fn request_index(&self) -> RequestIndex {
        RequestIndex::new(self.request_index)
    }

    /// Who stands behind a `proved` result; `None` on every other label.
    pub fn certification(&self) -> Option<Certification> {
        self.certification
    }
}

fn rational_wire(value: &filament_exact::Rational) -> serde_json::Value {
    crate::shared_wire::RationalObject::value(value)
}

fn statistical_method_wire(method: statistical::StatisticalMethod) -> serde_json::Value {
    match method {
        statistical::StatisticalMethod::Okamoto => serde_json::json!({"type": "okamoto"}),
        statistical::StatisticalMethod::Sprt => serde_json::json!({"type": "sprt"}),
        statistical::StatisticalMethod::ClopperPearson => {
            serde_json::json!({"type": "clopper-pearson"})
        }
        statistical::StatisticalMethod::Regenerative { min_cycles } => {
            serde_json::json!({"type": "regenerative", "min_cycles": min_cycles})
        }
    }
}

fn statistical_decision_wire(
    decision: Decision,
    undefined: Option<&statistical::SampledUndefined>,
) -> Result<serde_json::Value, CounterexampleWireError> {
    Ok(match decision {
        Decision::Accepted => serde_json::json!({"type": "accepted"}),
        Decision::Rejected => {
            let mut rejected = serde_json::json!({"type": "rejected"});
            if let Some(found) = undefined {
                rejected["cause"] = counterexample::sampled_undefined_wire(found)?;
            }
            rejected
        }
        Decision::Undecided(cause) => serde_json::json!({"type": "undecided", "cause": cause}),
    })
}

/// FSpec FR-410's `estimate`: write the numeric estimate and, when present,
/// the quantile. A censored quantile carries its finite horizon; an absent
/// numeric estimate has no member in the backend-provider schema.
#[implements("FSpec-FR-410-AC-7")]
fn statistical_estimate_wire(
    estimate: Option<&filament_exact::Rational>,
    quantile: Option<&statistical::MeasureValue>,
) -> Option<serde_json::Value> {
    let mut value = serde_json::Map::new();
    value.insert("value".to_owned(), rational_wire(estimate?));
    match quantile {
        Some(statistical::MeasureValue::Value(quantile)) => {
            value.insert(
                "quantile".to_owned(),
                serde_json::json!({"value": rational_wire(quantile)}),
            );
        }
        Some(statistical::MeasureValue::Censored {
            horizon: Some(horizon),
        }) => {
            let horizon = match horizon {
                statistical::MeasureHorizon::Steps(value) => serde_json::json!({
                    "value": {"numerator": value.to_string(), "denominator": "1"}
                }),
                statistical::MeasureHorizon::Time { value, unit } => serde_json::json!({
                    "value": rational_wire(value),
                    "unit": unit,
                }),
            };
            value.insert(
                "quantile".to_owned(),
                serde_json::json!({"type": "censored", "horizon": horizon}),
            );
        }
        Some(statistical::MeasureValue::Censored { horizon: None }) | None => {}
    }
    Some(serde_json::Value::Object(value))
}

fn statistical_interval_wire(
    interval: Option<&(filament_exact::Rational, filament_exact::Rational)>,
) -> Option<serde_json::Value> {
    interval.map(|(lower, upper)| {
        serde_json::json!({
            "lower": rational_wire(lower),
            "upper": rational_wire(upper),
        })
    })
}

/// The first member of a sampled witness that has no FSpec FR-410 spelling,
/// so the witness is not in its verdict's `witnesses`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnspelledMember {
    /// The RFC 6901 pointer to the member, rooted at the witness object;
    /// empty for a witness nothing spelled.
    pub at: String,
}

/// One witness a verdict leaves out, and the member that keeps it out: the
/// `details` of FR-621's `witness-omitted` note.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct OmittedWitness {
    /// The witness's test index.
    #[serde(serialize_with = "serialize_decimal")]
    pub test: u32,
    /// The witness's trace index.
    #[serde(serialize_with = "serialize_decimal")]
    pub trace: u64,
    /// [`UnspelledMember::at`].
    pub at: String,
}

fn serialize_decimal<T: std::fmt::Display, S: Serializer>(
    value: &T,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serializer.collect_str(value)
}

/// One FR-621 item note: a fact about how the item was written that changes
/// neither its settlement nor its category.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "code", content = "details", rename_all = "kebab-case")]
enum ItemNote {
    WitnessOmitted(OmittedWitness),
    WitnessesBeyondLimit(WitnessesBeyondLimit),
}

/// The sampled and retained violating witnesses when the caller-set limit
/// dropped some of them.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct WitnessesBeyondLimit {
    /// Violating witnesses retained in the verdict.
    kept: String,
    /// Violating witnesses sampled before the limit was applied.
    found: String,
}

#[implements("FR-621-AC-15")]
fn witnesses_beyond_limit(verdict: &StatisticalVerdict) -> Option<WitnessesBeyondLimit> {
    let kept = verdict
        .witnesses
        .iter()
        .filter(|witness| !matches!(&witness.value, statistical::WitnessValue::Undefined(_)))
        .count();
    let kept = u64::try_from(kept).unwrap_or(u64::MAX);
    (verdict.witnesses_found > kept).then(|| WitnessesBeyondLimit {
        kept: kept.to_string(),
        found: verdict.witnesses_found.to_string(),
    })
}

/// Every witness of `verdict` that is not written to its `witnesses`, in test
/// then trace order. A witness is written only when it has a whole spelling.
pub fn omitted_witnesses(verdict: &StatisticalVerdict) -> Vec<OmittedWitness> {
    let mut omitted: Vec<OmittedWitness> = verdict
        .witnesses
        .iter()
        .filter_map(|witness| {
            let at = match &witness.wire {
                Some(Ok(_)) => return None,
                Some(Err(member)) => member.at.clone(),
                None => String::new(),
            };
            Some(OmittedWitness {
                test: witness.test,
                trace: witness.trace,
                at,
            })
        })
        .collect();
    omitted.sort_by_key(|witness| (witness.test, witness.trace));
    omitted
}

/// The FSpec FR-410 `StatisticalVerdict` of `verdict`.
///
/// # Errors
///
/// [`CounterexampleWireError`] when a member has no spelling.
#[implements("FSpec-FR-410-AC-1")]
#[implements("FSpec-FR-410-AC-2")]
#[implements("FSpec-FR-410-AC-8")]
#[implements("FSpec-FR-410-AC-9")]
#[implements("FSpec-FR-410-AC-10")]
#[implements("FSpec-FR-410-AC-11")]
#[implements("FSpec-FR-410-AC-3")]
#[implements("FSpec-FR-410-AC-7")]
/// The one statistical verdict writer used by native and backend outcomes.
/// Runtime-bound backend conversion follows this native spelling while its
/// original model declarations and resource owners are still available.
///
/// # Errors
/// A present binding, estimate or witness lacking its declared wire spelling.
pub fn statistical_verdict_wire(
    verdict: &StatisticalVerdict,
) -> Result<serde_json::Value, CounterexampleWireError> {
    let method = statistical_method_wire(verdict.basis.method);
    let rejection = verdict
        .tests
        .iter()
        .find_map(|test| test.undefined.as_ref());
    let decision = statistical_decision_wire(verdict.decision, rejection)?;
    let mut tests = Vec::with_capacity(verdict.tests.len());
    for test in &verdict.tests {
        let mut result = serde_json::Map::new();
        result.insert("index".to_owned(), serde_json::json!(test.index));
        result.insert(
            "decision".to_owned(),
            statistical_decision_wire(test.decision, test.undefined.as_ref())?,
        );
        // A test an undefined sample rejected, or whose first sample reached
        // an undecided successor, has no estimate and the schema has no
        // spelling for that; any other test without one never reaches
        // a verdict (it settles `incomplete`).
        match statistical_estimate_wire(test.estimate.as_ref(), test.quantile.as_ref()) {
            Some(estimate) => {
                result.insert("estimate".to_owned(), estimate);
            }
            None if test.undefined.is_some()
                || test.decision
                    == Decision::Undecided(statistical::UndecidedCause::UndecidedSuccessor) => {}
            None => return Err(CounterexampleWireError::Unspelled("test estimate")),
        }
        if let Some(interval) = statistical_interval_wire(test.interval.as_ref()) {
            result.insert("interval".to_owned(), interval);
        }
        result.insert("samples".to_owned(), serde_json::json!(test.samples));
        result.insert("draws".to_owned(), serde_json::json!(test.draws));
        tests.push(serde_json::Value::Object(result));
    }
    let mut provenance_tests = Vec::with_capacity(verdict.provenance.tests.len());
    for test in &verdict.provenance.tests {
        let last = test.traces.first.saturating_add(
            test.traces
                .count
                .saturating_sub(1)
                .saturating_mul(test.traces.step),
        );
        provenance_tests.push(serde_json::json!({
            "index": test.index,
            "initial_state": test.initial,
            "binding": match (&test.reference, &test.binding_wire) {
                (None, _) => serde_json::Value::Null,
                (Some(_), Some(wire)) => wire.clone(),
                (Some(_), None) => {
                    return Err(CounterexampleWireError::Unspelled("test binding"));
                }
            },
            "instance": null,
            "first_trace_index": test.traces.first.to_string(),
            "last_trace_index": last.to_string(),
        }));
    }
    let mut basis = serde_json::json!({
        "method": method,
        "confidence": {
            "alpha": rational_wire(verdict.basis.confidence.alpha()),
            "beta": rational_wire(verdict.basis.confidence.beta()),
            "iota": rational_wire(verdict.basis.confidence.indifference()),
        },
        "samples": verdict.basis.samples,
        "draws": verdict.basis.draws,
        "tests": {
            "m": verdict.basis.tests,
            "alpha": rational_wire(&verdict.basis.alpha_per_test),
            "beta": rational_wire(&verdict.basis.beta_per_test),
        },
        "coverage": match verdict.basis.coverage {
            statistical::Coverage::FiniteSample => "finite-sample",
            statistical::Coverage::Asymptotic => "asymptotic",
        },
    });
    if let Some(grid) = verdict.basis.delay_grid_bits {
        basis["grid"] = serde_json::json!(grid);
    }
    // The schema's `provenance` closes its members: `timed_horizon`,
    // `delay_grid_bits` and `max_sample_steps` are not written.
    let provenance = serde_json::json!({
        "seed": verdict.provenance.seed.to_string(),
        "sampler": "filament.simulation.sampler/v1",
        "tests": provenance_tests,
    });
    // The engine's order is kept (FSpec FR-408-AC-11: an undefined sample
    // first, then trace-index order). A witness with no whole spelling is
    // named by the item's note instead (`omitted_witnesses`).
    let witnesses: Vec<&serde_json::Value> = verdict
        .witnesses
        .iter()
        .filter_map(|witness| witness.wire.as_ref()?.as_ref().ok())
        .collect();
    let mut value = serde_json::json!({
        "decision": decision,
        "bound": crate::shared_wire::ProbabilisticBound::from(&verdict.bound),
        "basis": basis,
        "provenance": provenance,
        "tests": tests,
        "witnesses": witnesses,
    });
    match statistical_estimate_wire(verdict.estimate.as_ref(), verdict.quantile.as_ref()) {
        Some(estimate) => value["estimate"] = estimate,
        None if rejection.is_some()
            || verdict.decision
                == Decision::Undecided(statistical::UndecidedCause::UndecidedSuccessor) => {}
        None => return Err(CounterexampleWireError::Unspelled("verdict estimate")),
    }
    if let Some(interval) = statistical_interval_wire(verdict.interval.as_ref()) {
        value["interval"] = interval;
    }
    Ok(value)
}

/// The cause an item built from `report` carries: the table's `cause`
/// column of FR-286 "Monitor documents from clause runs". A success, a
/// violated clause, a pending run and a clause with insufficient data
/// (`insufficient-data`) carry the spelling the table gives them.
fn clause_run_diagnostic(report: &ClauseRunReport) -> Option<ItemDiagnostic> {
    let mut detail = serde_json::Map::new();
    let (code, cause) = match &report.disposition {
        ClauseDisposition::NotAPredicate { name, actual, .. } => {
            detail.insert("function".to_owned(), serde_json::json!(name));
            detail.insert("expected".to_owned(), serde_json::json!("Boolean"));
            detail.insert("actual".to_owned(), serde_json::json!(actual));
            ("ill_typed", "type-mismatch")
        }
        ClauseDisposition::MissingName { name } => {
            detail.insert("name".to_owned(), serde_json::json!(name));
            ("missing_declaration", "missing-name")
        }
        _ => return None,
    };
    Some(ItemDiagnostic {
        code,
        cause,
        detail: ItemDiagnosticDetail::Ordinary(detail),
    })
}

#[implements("FR-286-AC-11", "FR-286-AC-12")]
fn clause_run_cause(report: &ClauseRunReport, clause: &str) -> Option<ItemCause> {
    let catalog = |code: &'static str, cause: &'static str| ItemCause {
        code: Some(code.to_owned()),
        ..ItemCause::kind(cause)
    };
    let limit = |kind: &'static str, value: u64, setting: &'static str| ItemCause {
        limit: Some(CauseLimit::Name(kind)),
        value: Some(value),
        setting: Some(setting),
        ..ItemCause::kind("limit-reached")
    };
    match &report.disposition {
        ClauseDisposition::Temporal(verdict) => match verdict {
            TemporalVerdict::Inactive
            | TemporalVerdict::Holds
            | TemporalVerdict::Violated { .. }
            | TemporalVerdict::Pending
            | TemporalVerdict::PendingWindow { .. }
            | TemporalVerdict::PendingNextEvent { .. } => None,
            TemporalVerdict::Undefined {
                cause: TemporalUndefinedCause::InsufficientData { .. },
                ..
            } => Some(ItemCause::kind("insufficient-data")),
            TemporalVerdict::Undefined { at, cause } => Some(ItemCause::undefined_evaluation(
                format!("position {at}"),
                cause.reason(),
            )),
            TemporalVerdict::SharedWindowUndefined(evaluation) => {
                let fsl_eval::temporal::WindowVerdict::Undefined(undefined) =
                    &evaluation.as_inner().verdict
                else {
                    // The item-record reader rejects this source shape before cause projection.
                    return None;
                };
                Some(ItemCause::undefined_evaluation(
                    format!("position {}", undefined.at.index()),
                    crate::undefined_reason(&undefined.cause),
                ))
            }
            TemporalVerdict::Indeterminate { at, reason } => Some(ItemCause {
                at: Some(ItemWhere::Text(format!("position {at}"))),
                kind: None,
                reason: Some(ReasonWire::from(reason)),
                ..ItemCause::kind("")
            }),
            TemporalVerdict::MissingFairnessPremise { .. } => Some(catalog(
                "unsupported_projection",
                "missing-fairness-premise",
            )),
            TemporalVerdict::Incomplete(incomplete) => {
                Some(accounting_limit_cause(incomplete, "limit-reached", None))
            }
            TemporalVerdict::FamilyIncomplete(_)
            | TemporalVerdict::SharedFamilyIncomplete(_)
            | TemporalVerdict::SharedWindowFamilyIncomplete(_) => None,
            TemporalVerdict::Cancelled(source) => Some(ItemCause {
                source: Some(*source),
                ..ItemCause::kind("cancelled")
            }),
            TemporalVerdict::ActivationIncomplete { at, .. } => Some(ItemCause {
                at: Some(ItemWhere::Text(format!("position {at}"))),
                ..ItemCause::kind("activation-incomplete")
            }),
            TemporalVerdict::WindowLimitReached {
                limit: kind,
                value,
                setting,
            } => Some(limit(kind, *value, setting)),
            TemporalVerdict::ProgressLimitReached(reached) => {
                Some(limit(reached.limit, reached.value, reached.setting))
            }
            TemporalVerdict::ExpansionLimitReached(reached) => Some(limit(
                reached.limit.as_str(),
                reached.value,
                reached.limit.setting(),
            )),
        },
        ClauseDisposition::TemporalRefusal(refusal) => {
            let code = refusal.catalog_code();
            Some(catalog(code.code(), code.cause()))
        }
        ClauseDisposition::TraceRefused(refusal) => Some(ItemCause {
            message: Some(refusal.message.clone()),
            ..catalog("invalid_runtime_input", "invalid-value")
        }),
        ClauseDisposition::ProgressContradiction(refusal) => {
            let code = &refusal.record.catalog;
            Some(catalog(code.code(), code.cause()))
        }
        ClauseDisposition::FrameViolation(witness) => {
            Some(catalog(witness.code.as_str(), witness.cause))
        }
        ClauseDisposition::Admit(
            AdmissionFailure::Incomplete(record) | AdmissionFailure::Refused(record),
        ) if record.fields.get("setting").map(String::as_str)
            == Some("observation.input_bytes") =>
        {
            let bound = record.fields.get("bound")?;
            let actual = record.fields.get("actual")?;
            Some(ItemCause {
                code: Some(record.catalog.code().to_owned()),
                limit: Some(CauseLimit::Name("input-bytes-exceeded")),
                value: bound.parse().ok(),
                counter: Some(actual.clone()),
                setting: Some("observation.input_bytes"),
                bound: Some(bound.clone()),
                ..ItemCause::kind("input-bytes-exceeded")
            })
        }
        ClauseDisposition::SnapshotAdmission {
            failure:
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record),
            document,
            path,
        } if record.fields.get("setting").map(String::as_str)
            == Some("observation.input_bytes") =>
        {
            let bound = record.fields.get("bound")?;
            let actual = record.fields.get("actual")?;
            Some(ItemCause {
                code: Some(record.catalog.code().to_owned()),
                limit: Some(CauseLimit::Name("input-bytes-exceeded")),
                value: bound.parse().ok(),
                counter: Some(actual.clone()),
                setting: Some("observation.input_bytes"),
                bound: Some(bound.clone()),
                locus: snapshot_admission_locus(record, document, path.as_deref())
                    .map(ItemLocus::Outcome),
                ..ItemCause::kind("input-bytes-exceeded")
            })
        }
        ClauseDisposition::SnapshotAdmission {
            failure:
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record),
            document,
            path,
        } => Some(ItemCause {
            kind: Some(record.catalog.cause()),
            code: Some(record.catalog.code().to_owned()),
            locus: snapshot_admission_locus(record, document, path.as_deref())
                .map(ItemLocus::Outcome),
            ..ItemCause::kind("")
        }),
        ClauseDisposition::Evaluate(CallOutcome::Undefined { reason, location }) => {
            Some(location.as_ref().map_or_else(
                || ItemCause::undefined_evaluation(clause, *reason),
                |location| ItemCause::undefined_evaluation_at(location, *reason),
            ))
        }
        ClauseDisposition::Compile(refusal) if has_timed_trace_subject_refusal(refusal) => {
            classify_clause_run(report)
                .classification
                .causes
                .first()
                .map(|cause| ItemCause {
                    code: Some(cause.code.as_str().to_owned()),
                    message: Some(refusal.to_string()),
                    ..ItemCause::kind(cause.cause.unwrap_or_else(|| cause.code.as_str()))
                })
        }
        ClauseDisposition::Evaluate(CallOutcome::Incomplete(incomplete)) => {
            Some(accounting_limit_cause(
                &incomplete.record,
                "resource_exhausted",
                Some("resource_exhausted"),
            ))
        }
        ClauseDisposition::Evaluate(CallOutcome::FamilyIncomplete(cause)) => Some(ItemCause {
            kind: Some("family-semantic-incomplete"),
            code: Some(cause.code.clone()),
            cause: Some(cause.cause.clone()),
            ..ItemCause::kind("family-semantic-incomplete")
        }),
        ClauseDisposition::Evaluate(
            CallOutcome::RelationshipIncomplete(_) | CallOutcome::RelationshipLimit(_),
        ) => Some(ItemCause::kind("incomplete")),
        ClauseDisposition::Evaluate(CallOutcome::Refused(refusal)) => {
            let (CallRefusal::Record { code, .. } | CallRefusal::Family { code, .. }) = refusal;
            Some(catalog(code.code(), code.cause()))
        }
        _ => classify_clause_run(report)
            .classification
            .causes
            .first()
            .map(|cause| ItemCause {
                code: Some(cause.code.as_str().to_owned()),
                ..ItemCause::kind(cause.cause.unwrap_or_else(|| cause.code.as_str()))
            }),
    }
}

fn has_timed_trace_subject_refusal(refusal: &CompileRefusal) -> bool {
    let CompileRefusal::Check { refusals } = refusal else {
        return false;
    };
    refusals.iter().any(|refusal| {
        matches!(
            refusal.cause.as_ref(),
            fsl_semantics::check::CheckCause::Temporal(cause)
                if matches!(
                    cause.as_ref(),
                    fsl_semantics::check::TemporalCause::TimedTraceSubject { .. }
                )
        )
    })
}

fn accounting_limit_cause(
    incomplete: &filament_exact::Incomplete,
    kind: &'static str,
    code: Option<&'static str>,
) -> ItemCause {
    let counter = if incomplete.limit_kind.is_cumulative() {
        Integer::from(incomplete.consumed).add(&incomplete.next_charge)
    } else {
        incomplete.next_charge.clone()
    };
    let setting = crate::limits::AccountingLimits::setting_name(incomplete.limit_kind);
    ItemCause {
        code: code.map(str::to_owned),
        limit: Some(CauseLimit::Name(incomplete.limit_kind.as_str())),
        value: Some(incomplete.limit),
        counter: Some(counter.to_string()),
        bound: Some(incomplete.limit.to_string()),
        field: Some(incomplete.limit_kind.as_str()),
        setting: Some(setting),
        ..ItemCause::kind(kind)
    }
}

fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut encoded = String::with_capacity(bytes.len().saturating_mul(2));
    for byte in bytes {
        encoded.push(char::from(HEX[usize::from(*byte >> 4)]));
        encoded.push(char::from(HEX[usize::from(*byte & 0x0f)]));
    }
    encoded
}

/// A diagnostic's position (ADR-013 T-5), as the document writes it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum OutcomeLocus {
    /// An O-07 source region.
    Region {
        /// The source the offsets index.
        source: RawSourceRef,
        /// The region's start offset.
        start: u64,
        /// The region's end offset.
        end: u64,
    },
    /// A region rendered over its source, as an evaluation records it.
    Located {
        /// The authored path of the source.
        file: String,
        /// The region's span.
        span: LocatedSpan,
    },
    /// Imported source coordinates, whose origin supplies no byte offsets.
    #[serde(rename = "located")]
    ImportedLocated {
        /// Exact authored path.
        file: String,
        /// Exact admitted FCD source identity, without native labels.
        #[serde(rename = "sourceIdentity")]
        source_identity: String,
        /// Authored coordinates with no asserted byte offsets.
        span: fsl_foundation::SourceCoordinates,
    },
    /// A kernel occurrence key, as its display form.
    Occurrence {
        /// The occurrence key's display form.
        occurrence: String,
    },
    /// An artifact and a JSON pointer into it.
    Artifact {
        /// The FR-001 identity of the artifact.
        identity: RawSourceRef,
        /// The RFC 6901 pointer into the artifact.
        pointer: String,
    },
    /// A position in an input named by the caller, not an FR-001 artifact.
    Input {
        /// The operand exactly as the caller wrote it.
        operand: String,
        /// The member file relative to a directory operand, when present.
        member: Option<String>,
        /// The RFC 6901 pointer into the input, when present.
        pointer: Option<String>,
    },
    /// A refusal located in a snapshot or invocation document.
    Document {
        /// The document's FR-001 labels.
        document: Option<RawSourceRef>,
        /// The caller's path for the document, when retained.
        path: Option<String>,
        /// The RFC 6901 pointer to the failing member or containing object.
        pointer: String,
        /// The population and key of the object, when the refusal names one.
        object: Option<DocumentObjectLocus>,
        /// The failing member, when the refusal names one.
        member: Option<String>,
    },
}

/// The population and snapshot object key named by a document locus.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct DocumentObjectLocus {
    /// The model population.
    pub population: String,
    /// The snapshot object key.
    pub key: String,
}

#[implements("FR-663-AC-3", "FR-663-AC-5")]
pub(crate) fn snapshot_admission_locus(
    record: &fsl_semantics::model::observation::AdmissionRecord,
    document: &fsl_semantics::model::observation::DocumentRef,
    path: Option<&str>,
) -> Option<OutcomeLocus> {
    use filament_semantic_value::admission::PathStep;
    // The snapshot refusal's `path` member is the RFC 6901 pointer to the
    // failing member in the document's own spelling (FR-663); a refusal that
    // names none is located by its typed steps.
    let folded = || {
        record.path.iter().fold(String::new(), |mut pointer, step| {
            match step {
                PathStep::Field(member) => {
                    pointer.push('/');
                    pointer.push_str(&member.replace('~', "~0").replace('/', "~1"));
                }
                PathStep::Index(index) => {
                    pointer.push('/');
                    pointer.push_str(&index.to_string());
                }
                PathStep::OptionValue => {}
            }
            pointer
        })
    };
    let pointer = match record.fields.get("path") {
        Some(path) if path.starts_with('/') => path.clone(),
        _ => folded(),
    };
    let identity = fsl_foundation::source::provenance::RawSourceRef::new(
        document.authority.clone(),
        document.identity.clone(),
    )
    .ok();
    let object = record
        .fields
        .get("object")
        .zip(record.fields.get("population"))
        .map(|(key, population)| DocumentObjectLocus {
            population: population.clone(),
            key: key.clone(),
        });
    Some(OutcomeLocus::Document {
        document: identity,
        path: path.map(str::to_owned),
        pointer,
        object,
        member: failing_member(record).cloned(),
    })
}

/// The document member that failed (FR-663). A refusal whose `path` is a
/// document pointer names it in `field`: the field, parameter or `result`
/// whose value was refused. A `member` the refusal names is nearer the
/// defect, a member inside that value, and is the one reported, except for
/// `ill_typed`, whose `member` names the model declaration that has no
/// checked type (FR-056-AC-43).
#[implements("FR-663-AC-5")]
fn failing_member(record: &fsl_semantics::model::observation::AdmissionRecord) -> Option<&String> {
    let member = record.fields.get("member");
    let field = record
        .fields
        .get("path")
        .filter(|path| path.starts_with('/'))
        .and_then(|_| record.fields.get("field"));
    if record.catalog.code() == Code::IllTyped.as_str() {
        field.or(member)
    } else {
        member.or(field)
    }
}

fn pointer_member(pointer: &str) -> Option<String> {
    let token = pointer.rsplit('/').next()?;
    if token.is_empty() && pointer.is_empty() {
        return None;
    }
    Some(token.replace("~1", "/").replace("~0", "~"))
}

impl From<&Locus> for OutcomeLocus {
    fn from(locus: &Locus) -> Self {
        match locus {
            Locus::Region(region) => Self::Region {
                source: region.source().clone(),
                start: region.start(),
                end: region.end(),
            },
            Locus::Occurrence(location) => Self::Occurrence {
                occurrence: fsl_foundation::source::provenance::occurrence_key(location)
                    .to_string(),
            },
            Locus::Artifact { identity, pointer } => Self::Artifact {
                identity: identity.clone(),
                pointer: pointer.to_string(),
            },
            Locus::Input {
                operand,
                member,
                pointer,
            } => Self::Input {
                operand: operand.clone(),
                member: member.clone(),
                pointer: pointer.as_ref().map(ToString::to_string),
            },
        }
    }
}

/// One diagnostic: its typed cause, catalog code, locus and message.
/// A source blank-label refusal also retains the owner's typed label.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OutcomeDiagnostic {
    recording: Option<RecordingDiagnostic>,
    use_shared_recording_details: bool,
    cause: Option<Box<str>>,
    code: String,
    construct: Option<String>,
    declaration: Option<String>,
    /// FR-286 "Diagnostic details": `null`, or the closed object that locates
    /// the refusal inside the request and the call.
    details: Option<serde_json::Map<String, serde_json::Value>>,
    /// FR-286's catalog hint for the diagnostic's code and cause.
    hint: Option<&'static str>,
    label: Option<SourceLabel>,
    locus: Option<OutcomeLocus>,
    message: String,
    profile: Option<String>,
    /// FR-286 "Missing selections": the kind of thing a
    /// `missing_import`/`missing-selection` diagnostic says is missing.
    selection: Option<hint::MissingSelection>,
    text: Option<String>,
}

impl Serialize for OutcomeDiagnostic {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut output = serializer.serialize_map(None)?;
        output.serialize_entry("cause", &self.cause())?;
        output.serialize_entry("code", self.code())?;
        if let Some(value) = &self.construct {
            output.serialize_entry("construct", value)?;
        }
        if let Some(value) = &self.declaration {
            output.serialize_entry("declaration", value)?;
        }
        if self.use_shared_recording_details {
            let actual = self
                .recording
                .as_ref()
                .expect("shared details have their original diagnostic");
            output.serialize_entry("details", &actual.item().detail)?;
        } else {
            output.serialize_entry("details", &self.details)?;
        }
        if let Some(value) = &self.hint {
            output.serialize_entry("hint", value)?;
        }
        if let Some(value) = self.label {
            output.serialize_entry("label", value.as_str())?;
        }
        output.serialize_entry("locus", &self.locus)?;
        output.serialize_entry("message", &self.message)?;
        if let Some(value) = &self.profile {
            output.serialize_entry("profile", value)?;
        }
        if let Some(value) = &self.selection {
            output.serialize_entry("selection", value)?;
        }
        if let Some(value) = &self.text {
            output.serialize_entry("text", value)?;
        }
        output.end()
    }
}

impl OutcomeDiagnostic {
    /// The actual stored diagnostic detail members.
    pub fn details(&self) -> Option<&serde_json::Map<String, serde_json::Value>> {
        self.details.as_ref()
    }
    /// The original construct name.
    pub fn construct(&self) -> Option<&str> {
        self.construct.as_deref()
    }
    /// The original declaration name.
    pub fn declaration(&self) -> Option<&str> {
        self.declaration.as_deref()
    }
    /// The original profile name.
    pub fn profile(&self) -> Option<&str> {
        self.profile.as_deref()
    }
    /// The original diagnostic text.
    pub fn text(&self) -> Option<&str> {
        self.text.as_deref()
    }
    /// The original action hint.
    pub fn hint(&self) -> Option<&str> {
        self.hint
    }
    /// The original authored source label.
    pub fn source_label(&self) -> Option<SourceLabel> {
        self.label
    }
    /// The original missing-selection kind.
    pub fn selection(&self) -> Option<hint::MissingSelection> {
        self.selection
    }
    /// Project the original codec failure through its catalog pair and native
    /// detail helpers, borrowing its request-owner refusal without replacement.
    /// QSL-3899 requires this transport; no broader funding claim is made.
    #[implements("FR-286-AC-43")]
    pub fn from_cause_codec_error(error: &crate::CauseCodecError) -> Self {
        let (code, cause) = error.catalog();
        let diagnostic = Self::new(Some(cause), code.as_str(), None, error.to_string());
        if let Some(failure) = error.output_admission_failure() {
            return diagnostic.with_output_admission_details(failure);
        }
        if let Some(requested) = error.native_allocation_requested() {
            return diagnostic.with_details(Some(native_allocation_details(requested, None)));
        }
        diagnostic
    }

    /// Attach the original request output owner's counters without changing
    /// its catalog classification. Shared by replay and analyze retention.
    /// QSL-3899's owner-forwarding ruling requires these native counters;
    /// no separate acceptance-criterion mapping is claimed here.
    pub fn with_output_admission_details(
        self,
        failure: &fsl_foundation::budget::OutputAdmissionFailure,
    ) -> Self {
        use fsl_foundation::budget::OutputAdmissionFailure;

        let (kind, limit, consumed) = match failure {
            OutputAdmissionFailure::Work {
                limit, consumed, ..
            } => ("work", limit, consumed),
            OutputAdmissionFailure::OutputBytes {
                limit, consumed, ..
            } => ("output_bytes", limit, consumed),
        };
        self.with_details(Some(serde_json::Map::from_iter([
            ("limit_kind".to_owned(), kind.into()),
            ("limit".to_owned(), (*limit).into()),
            ("consumed".to_owned(), (*consumed).into()),
        ])))
    }

    /// A diagnostic with the catalog `code` and its typed `cause` (the
    /// catalog's cause tag, where the code has one), raised at `locus`.
    pub fn new(
        cause: Option<&str>,
        code: impl Into<String>,
        locus: Option<OutcomeLocus>,
        message: impl Into<String>,
    ) -> Self {
        let code = code.into();
        let hint = Code::from_code(&code).and_then(|code| hint::hint_for(code, cause, None));
        Self {
            recording: None,
            use_shared_recording_details: false,
            cause: cause.map(Into::into),
            code,
            construct: None,
            declaration: None,
            hint,
            label: None,
            locus,
            message: message.into(),
            profile: None,
            selection: None,
            text: None,
            details: None,
        }
    }

    /// The original diagnostic of a refused selected snapshot admission,
    /// located in its population-relative document spelling.
    #[implements("FR-663-AC-3", "FR-663-AC-5")]
    pub fn from_snapshot_admission(
        record: &fsl_semantics::model::observation::AdmissionRecord,
        document: &fsl_semantics::model::observation::DocumentRef,
        path: Option<&str>,
        message: impl Into<String>,
    ) -> Self {
        Self::new(
            Some(record.catalog.cause()),
            record.catalog.code(),
            snapshot_admission_locus(record, document, path),
            message,
        )
    }

    /// Existing typed Document diagnostic with pre-funded shared native detail.
    /// `locus` and message are moved from the original producer's preparation;
    /// this constructor neither infers provenance nor allocates a detail map.
    #[implements("FR-990-AC-20")]
    pub fn from_recording_diagnostic(
        recording: RecordingDiagnostic,
        locus: OutcomeLocus,
        message: String,
    ) -> Self {
        let catalog = recording.catalog();
        let mut diagnostic = Self::new(None, String::new(), Some(locus), message);
        diagnostic.hint = Code::from_code(catalog.code())
            .and_then(|code| hint::hint_for(code, Some(catalog.cause()), None));
        diagnostic.recording = Some(recording);
        diagnostic.use_shared_recording_details = true;
        diagnostic
    }

    /// This diagnostic located at a caller-input position.
    #[must_use]
    pub fn with_locus(mut self, locus: Option<OutcomeLocus>) -> Self {
        self.locus = locus;
        self
    }

    /// This diagnostic with the source label a blank-label refusal names.
    #[must_use]
    pub fn with_source_label(mut self, label: Option<SourceLabel>) -> Self {
        self.label = label;
        self
    }

    /// This diagnostic with the kind of the missing thing (FR-286 "Missing
    /// selections") and the hint of that kind's catalog row. A `None` kind
    /// leaves the diagnostic as built, and so does a diagnostic that is not
    /// the `missing_import`/`missing-selection` pair, which alone carries a
    /// `selection`.
    #[must_use]
    pub fn with_selection(mut self, selection: Option<hint::MissingSelection>) -> Self {
        let pair = self.code == Code::MissingImport.as_str()
            && self.cause.as_deref() == Some("missing-selection");
        if let Some(kind) = selection.filter(|_| pair) {
            self.hint = hint::hint_for(
                Code::MissingImport,
                self.cause.as_deref(),
                Some(kind.as_str()),
            );
            self.selection = Some(kind);
        }
        self
    }

    /// This diagnostic with `details` (FR-286 "Diagnostic details"): the closed
    /// object that locates the refusal, never empty.
    #[must_use]
    pub fn with_details(
        mut self,
        details: Option<serde_json::Map<String, serde_json::Value>>,
    ) -> Self {
        self.use_shared_recording_details = false;
        self.details = details.filter(|members| !members.is_empty());
        self
    }

    /// Project a source diagnostic without bytes or an admitted source.
    ///
    /// Retains the typed cause, optional region and human message. A blank
    /// label retains the source owner's exact label; other causes omit it.
    pub(crate) fn project_source_diagnostic(
        diagnostic: &fsl_cst::diagnostic::CompleteDiagnostic,
    ) -> Self {
        let mut projected = Self::new(
            Some(diagnostic.cause.as_str()),
            diagnostic.code.as_str(),
            diagnostic
                .region
                .as_ref()
                .map(|region| OutcomeLocus::from(&Locus::Region(region.clone()))),
            diagnostic.message.clone(),
        );
        projected.label = match diagnostic.cause.identity_cause() {
            Some(SourceReadCause::BlankLabel { label }) => Some(label),
            _ => None,
        };
        projected
    }

    /// The diagnostic of a spine compile refusal: its catalog code, cause,
    /// region and message.
    pub fn from_compile_refusal(refusal: &CompileRefusal) -> Self {
        if let CompileRefusal::Source(diagnostic) = refusal {
            return Self::project_source_diagnostic(diagnostic);
        }
        let mut diagnostic = Self::new(
            refusal.cause(),
            refusal.code().as_str(),
            refusal
                .region()
                .map(|region| OutcomeLocus::from(&Locus::Region(region.clone()))),
            refusal.to_string(),
        );
        if let Some(origin) = refusal.unbounded_parameter_origin() {
            diagnostic.locus = origin.map(|origin| OutcomeLocus::ImportedLocated {
                file: origin.path.clone(),
                source_identity: origin.artifact.clone(),
                span: origin.span,
            });
        }
        if let CompileRefusal::Forms { failure, .. } = refusal {
            match &failure.cause {
                fsl_forms::FormsCause::NoDispatchEntry {
                    construct,
                    text,
                    declaration,
                    profile,
                    ..
                }
                | fsl_forms::FormsCause::UnrepresentedConstruct {
                    construct,
                    text,
                    declaration,
                    profile,
                    ..
                } => {
                    diagnostic.construct = Some(construct.as_str().to_owned());
                    diagnostic.text = Some(text.to_string());
                    diagnostic.declaration = declaration.as_deref().map(str::to_owned);
                    diagnostic.profile = profile.as_deref().map(str::to_owned);
                }
                _ => {}
            }
        }
        diagnostic.with_selection(refusal.selection())
    }

    /// Project a compile refusal with the limit advice of the request the
    /// named operation takes: replay also names its `stage_limits` entry,
    /// every other operation only the CLI `--limit` option.
    fn from_compile_refusal_for_operation(operation: Operation, refusal: &CompileRefusal) -> Self {
        let diagnostic = Self::from_compile_refusal(refusal);
        Self::for_operation(operation, refusal, diagnostic)
    }

    /// Project every retained compile diagnostic with the limit advice of
    /// the request the named operation takes.
    fn from_compile_refusal_diagnostics_for_operation(
        operation: Operation,
        refusal: &CompileRefusal,
    ) -> Vec<Self> {
        refusal
            .outcome_diagnostics()
            .into_iter()
            .map(|diagnostic| Self::for_operation(operation, refusal, diagnostic))
            .collect()
    }

    fn for_operation(operation: Operation, refusal: &CompileRefusal, mut diagnostic: Self) -> Self {
        if operation == Operation::Replay && refusal.limit().is_some() {
            diagnostic.message = refusal.render_for(RequestKind::Replay);
        }
        diagnostic
    }

    /// The diagnostic of a refused call: its catalog code and cause, and
    /// the resolved region its record carries as locus.
    pub fn from_call_refusal(refusal: &CallRefusal) -> Self {
        let (CallRefusal::Record { code, .. } | CallRefusal::Family { code, .. }) = refusal;
        let locus = match refusal {
            CallRefusal::Record {
                locus: Some(locus), ..
            } => Some(OutcomeLocus::Located {
                file: locus.file.clone(),
                span: locus.span,
            }),
            CallRefusal::Record { locus: None, .. } | CallRefusal::Family { .. } => None,
        };
        let diagnostic = Self::new(Some(code.cause()), code.code(), locus, code.to_string());
        match refusal {
            CallRefusal::Record {
                code,
                fields,
                location,
                ..
            } if *code == fsl_foundation::diagnostic::ALLOCATION_FAILED => {
                let mut details: serde_json::Map<String, serde_json::Value> = fields
                    .iter()
                    .map(|(name, value)| {
                        ((*name).to_owned(), serde_json::Value::String(value.clone()))
                    })
                    .collect();
                if let Some(location) = location {
                    details.insert(
                        "location".to_owned(),
                        crate::result::expression_location_json(location),
                    );
                }
                diagnostic.with_details(Some(details))
            }
            _ => diagnostic,
        }
    }

    /// The diagnostic of a refused call site: its catalog code and cause, the
    /// kind of a missing selection and the refusal's message.
    pub fn from_call_site_refusal(refusal: &crate::CallSiteRefusal) -> Self {
        Self::new(
            refusal.cause(),
            refusal.code().as_str(),
            None,
            refusal.to_string(),
        )
        .with_selection(refusal.selection())
    }

    /// The catalog code.
    pub fn code(&self) -> &str {
        self.recording
            .as_ref()
            .map_or(self.code.as_str(), |actual| actual.item().code)
    }

    /// The typed cause tag.
    pub fn cause(&self) -> Option<&str> {
        self.recording
            .as_ref()
            .map_or(self.cause.as_deref(), |actual| Some(actual.item().cause))
    }

    /// The diagnostic's typed position, when present.
    pub fn locus(&self) -> Option<&OutcomeLocus> {
        self.locus.as_ref()
    }

    /// The message.
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// A completed call's value, in FR-650's run value form.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
pub struct ResultValue(serde_json::Value);

impl ResultValue {
    /// The value's JSON form.
    pub fn form(&self) -> &serde_json::Value {
        &self.0
    }
}

/// The evaluation result of an `execute` outcome (FR-286's `result`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ExecuteResult {
    /// The call completed with a value.
    Completed {
        /// The value.
        value: ResultValue,
    },
    /// The call's result is undefined.
    Undefined {
        /// The reason, as FR-100's tables spell it.
        reason: &'static str,
    },
    /// An accounting limit stopped the call.
    Incomplete {
        /// The exhausted limit.
        limit: ResultLimit,
    },
    /// A semantic family incomplete cause, distinct from meter exhaustion.
    #[serde(rename = "incomplete")]
    FamilyIncomplete {
        /// The shared family catalog code.
        code: String,
        /// The shared family catalog cause.
        cause: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        /// The optional shared catalog fields.
        fields: Option<serde_json::Value>,
        #[serde(skip_serializing_if = "Option::is_none")]
        /// The source occurrence index when the cause exposes one.
        occurrence_index: Option<usize>,
        /// Exact typed FR-207 source path, when the cause owns one.
        #[serde(skip_serializing_if = "Option::is_none")]
        value_path: Option<serde_json::Value>,
    },
    /// A typed relationship-correlation incompleteness (FR-1045).
    #[serde(rename = "incomplete")]
    IncompleteReasons {
        /// Every exact resolver reason and payload, in resolver order.
        reasons: Vec<serde_json::Value>,
    },
    /// A relationship resolver resource limit (FR-1045).
    #[serde(rename = "incomplete")]
    IncompleteLimit {
        /// Exact exhausted resolver limit.
        limit: &'static str,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum OutcomeResult {
    Execute(ExecuteResult),
    Parsed(ParsedOutcome),
    Formatted(FormattedOutcome),
    Exported(ExportedOutcome),
    Packaged(PackagedOutcome),
    Replayed(ReplayedOutcome),
    #[cfg(feature = "test-support")]
    Raw(serde_json::Value),
}

/// FR-286 "Compile results": the `packaged` result of a compile success.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct PackagedOutcome {
    kind: &'static str,
    package: PackagedMembers,
}

/// What a compile produced and where it went.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct PackagedMembers {
    bytes: usize,
    output: Option<String>,
    handoff: Option<String>,
}

/// FR-286 "Export outcomes": the `exported` result holding the FSpec FR-817
/// export outcome document as the run outcome's `export` member carries it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct ExportedOutcome {
    kind: &'static str,
    export: serde_json::Value,
}

/// A replay outcome's `replayed` result: each entry is the row of the FSpec
/// FR-323 `results` document, unchanged and in row order (FR-286).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct ReplayedOutcome {
    kind: &'static str,
    results: Vec<serde_json::Value>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct ParsedOutcome {
    kind: &'static str,
    source: fsl_foundation::source::provenance::RawSourceRef,
    path: String,
    bytes: String,
    usage: Vec<ParseUsage>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct FormattedOutcome {
    kind: &'static str,
    text: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct ParseUsage {
    setting: &'static str,
    bound: String,
    used: String,
}

impl From<&crate::spine::ParseReport> for ParsedOutcome {
    fn from(report: &crate::spine::ParseReport) -> Self {
        let count = |value: usize| value.to_string();
        Self {
            kind: "parsed",
            source: report.source.clone(),
            path: report.path.clone(),
            bytes: count(report.bytes),
            usage: vec![
                ParseUsage {
                    setting: "s1.input_bytes",
                    bound: count(report.limits.source_bytes),
                    used: count(report.bytes),
                },
                ParseUsage {
                    setting: "s1.tokens",
                    bound: count(report.limits.tokens),
                    used: count(report.tokens),
                },
                ParseUsage {
                    setting: "s1.nodes",
                    bound: count(report.limits.nodes),
                    used: count(report.nodes),
                },
                ParseUsage {
                    setting: "s1.work_units",
                    bound: count(report.limits.work_units),
                    used: report.work_units.to_string(),
                },
            ],
        }
    }
}

/// The exhausted limit of an incomplete `execute` result (FR-277): bound and
/// counter (FR-277's counter at the failed charge) are
/// ASCII decimal strings.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ResultLimit {
    kind: &'static str,
    bound: String,
    counter: String,
    field: &'static str,
    setting: &'static str,
}

impl From<&CallIncomplete> for ResultLimit {
    fn from(incomplete: &CallIncomplete) -> Self {
        Self {
            kind: incomplete.record.limit_kind.as_str(),
            bound: incomplete.record.limit.to_string(),
            counter: incomplete.counter().to_string(),
            field: incomplete.limits_field(),
            setting: incomplete.setting_name(),
        }
    }
}

/// The `filament-outcome/1` document (FR-286).
///
/// `items` is always written, an empty array for an operation with no
/// requested items. `last_stage` is `null` when no stage is known to have
/// run. `result` is always written, either `null` or the operation's result
/// payload. `artifacts` is always written as an empty array.
#[derive(Debug)]
pub struct OutcomeDocument {
    #[cfg(feature = "filament-extraction")]
    native_fences: Option<crate::spine::NativeFenceReport>,
    #[cfg(feature = "filament-extraction")]
    filament_fences: Option<crate::spine::FenceReport>,
    format: &'static str,
    operation: Operation,
    last_stage: Option<OutcomeStage>,
    category: Category,
    items: Vec<OutcomeItem>,
    retained_recording_items: Option<std::sync::Arc<Vec<OutcomeItem>>>,
    diagnostics: Vec<OutcomeDiagnostic>,
    result: Option<OutcomeResult>,
    requirements: Option<Box<RequirementItems>>,
    generate: Option<Box<GenerateItems>>,
    /// An `analyze` or `prove` document writes an `aggregate` and `registry`.
    empty_lifecycle_members: bool,
}

/// A complete, schema-validated `filament-outcome/1` document read from wire.
/// Variable payloads retain their JSON values because their shapes are defined
/// by the published outcome schema and their owning format readers.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OutcomeDocumentRead {
    format: String,
    operation: Operation,
    last_stage: Option<OutcomeStage>,
    category: String,
    items: Vec<serde_json::Value>,
    diagnostics: Vec<serde_json::Value>,
    artifacts: Vec<serde_json::Value>,
    result: Option<serde_json::Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    registry: Option<Vec<serde_json::Value>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    aggregate: Option<serde_json::Value>,
    #[serde(skip)]
    accounting: Vec<Option<accounting::ItemAccounting>>,
}

/// The terminal result of one `native-generate/1` request item (FR-286-AC-44).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenerateItemResult {
    /// The selected target produced its requested artifacts.
    Generated,
    /// The request claim or capability was invalid.
    InvalidRequest,
    /// The request was refused.
    Refusal,
    /// No selected backend supports the requested capability.
    Unsupported,
    /// A limit or cancellation stopped generation.
    Incomplete,
    /// An internal or output failure stopped generation.
    InternalFailure,
}

impl GenerateItemResult {
    fn result(self) -> &'static str {
        match self {
            Self::Generated => "generated",
            Self::InvalidRequest => "invalid-request",
            Self::Refusal => "refusal",
            Self::Unsupported => "unsupported",
            Self::Incomplete => "incomplete",
            Self::InternalFailure => "internal-failure",
        }
    }

    fn category(self) -> Category {
        match self {
            Self::Generated => Category::Success,
            Self::InvalidRequest | Self::Refusal => Category::Refusal,
            Self::Unsupported => Category::Unsupported,
            Self::Incomplete => Category::Incomplete,
            Self::InternalFailure => Category::InternalFailure,
        }
    }
}

/// A requested generation target.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum GenerateTarget {
    /// A Kani proof harness.
    ProofHarness,
    /// An ahead-of-time crate.
    AotCrate,
    /// A runtime monitor.
    RuntimeMonitor,
}

impl GenerateTarget {
    /// Read the exact closed generation target spelling.
    #[implements("FR-286-AC-44")]
    pub fn parse(value: &str) -> Option<Self> {
        match value {
            "proof-harness" => Some(Self::ProofHarness),
            "aot-crate" => Some(Self::AotCrate),
            "runtime-monitor" => Some(Self::RuntimeMonitor),
            _ => None,
        }
    }

    /// The canonical wire spelling of this target.
    #[implements("FR-286-AC-44")]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProofHarness => "proof-harness",
            Self::AotCrate => "aot-crate",
            Self::RuntimeMonitor => "runtime-monitor",
        }
    }
}

/// The typed terminal record of a generate item.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "settled_by", rename_all = "kebab-case")]
pub enum GenerateItemRecord {
    /// The selected backend produced the item.
    Backend {
        /// The backend selected for this request item.
        backend: String,
    },
    /// FSL or the driver settled the item with a typed diagnostic.
    Disposition {
        /// The typed diagnostic that settled this request item.
        diagnostic: OutcomeDiagnostic,
    },
}

/// One generated artifact with its original bytes and byte-based source map.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenerateArtifact {
    request_index: usize,
    data: GenerateArtifactData,
}

/// Exact generated bytes and source attribution before request indexing.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenerateArtifactData {
    /// The FR-331 artifact kind.
    pub kind: String,
    /// The provider's original artifact identity.
    pub identity: String,
    /// Exact generated bytes.
    pub bytes: Vec<u8>,
    /// Source attribution over those bytes.
    pub source_map: Vec<GenerateSourceMapEntry>,
}

/// A source-map range in UTF-8 byte offsets.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct GenerateSourceMapEntry {
    /// Canonical checked node identity.
    pub node: String,
    /// Canonical checked occurrence identity.
    pub occurrence: String,
    /// Inclusive byte offset.
    pub start: u64,
    /// Exclusive byte offset.
    pub end: u64,
}

impl GenerateSourceMapEntry {
    /// Attribute the complete artifact to its authenticated checked occurrence.
    #[implements("FR-286-AC-44")]
    pub fn whole_artifact(
        occurrence: &filament_semantic_value::provenance::OccurrenceKey,
        byte_len: usize,
    ) -> Self {
        Self::new(
            occurrence.node().to_string(),
            occurrence.to_string(),
            0,
            u64::try_from(byte_len).expect("supported pointer widths fit in u64"),
        )
    }

    /// Construct one typed source-map entry.
    #[implements("FR-286-AC-44")]
    pub fn new(node: String, occurrence: String, start: u64, end: u64) -> Self {
        Self {
            node,
            occurrence,
            start,
            end,
        }
    }
}

impl GenerateArtifact {
    /// Associate an existing artifact payload with its request item.
    #[implements("FR-286-AC-44")]
    pub fn from_data(request_index: usize, data: GenerateArtifactData) -> Self {
        Self {
            request_index,
            data,
        }
    }

    /// Construct one indexed wire artifact from its original provider data.
    #[implements("FR-286-AC-44")]
    pub fn new(
        request_index: usize,
        kind: String,
        identity: String,
        bytes: Vec<u8>,
        source_map: Vec<GenerateSourceMapEntry>,
    ) -> Self {
        Self::from_data(
            request_index,
            GenerateArtifactData {
                kind,
                identity,
                bytes,
                source_map,
            },
        )
    }
}

impl Serialize for GenerateArtifact {
    #[implements("FR-286-AC-44")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use base64::Engine as _;
        let mut artifact = serializer.serialize_struct("GenerateArtifact", 5)?;
        artifact.serialize_field("request_index", &self.request_index)?;
        artifact.serialize_field("kind", &self.data.kind)?;
        artifact.serialize_field("identity", &self.data.identity)?;
        artifact.serialize_field(
            "bytes",
            &base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(&self.data.bytes),
        )?;
        artifact.serialize_field("source_map", &self.data.source_map)?;
        artifact.end()
    }
}

/// One typed item in the native-generate outcome.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct GenerateOutcomeItem {
    request_index: usize,
    target: GenerateTarget,
    required: bool,
    result: &'static str,
    #[serde(serialize_with = "category_str")]
    category: Category,
    record: GenerateItemRecord,
    diagnostics: Vec<OutcomeDiagnostic>,
    artifacts: Vec<GenerateArtifact>,
}

impl GenerateOutcomeItem {
    /// Construct one ordered item using the terminal's closed result/category.
    #[implements("FR-286-AC-44")]
    pub fn new(
        request_index: usize,
        target: GenerateTarget,
        required: bool,
        result: GenerateItemResult,
        record: GenerateItemRecord,
        diagnostics: Vec<OutcomeDiagnostic>,
        artifacts: Vec<GenerateArtifact>,
    ) -> Self {
        let category = result.category();
        Self {
            request_index,
            target,
            required,
            result: result.result(),
            category,
            record,
            diagnostics,
            artifacts,
        }
    }

    fn category(&self) -> Category {
        self.category
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct GenerateItems {
    items: Vec<GenerateOutcomeItem>,
    registry: Vec<serde_json::Value>,
    aggregate: GenerateAggregate,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct GenerateAggregate {
    status: &'static str,
    gaps: Vec<GenerateGap>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct GenerateGap {
    request_index: usize,
    reason: &'static str,
    result: &'static str,
}

impl OutcomeDocumentRead {
    /// Borrow an item's admitted accounting core, absent for non-analysis items.
    pub fn accounting(&self, position: usize) -> Option<&accounting::ItemAccounting> {
        self.accounting.get(position).and_then(Option::as_ref)
    }

    /// Resolve accounting references in the request's own or named dependency graph.
    ///
    /// # Errors
    /// Returns the exact item scope/reference refusal; a node's package does not select a graph.
    #[implements("FR-621-AC-38")]
    pub fn validate_accounting_references(
        &self,
        own: &fsl_semantics::check::wire_id::WireGraph,
        dependencies: &BTreeMap<String, fsl_semantics::check::wire_id::WireGraph>,
    ) -> Result<(), OutcomeReadError> {
        for (position, accounting) in self.accounting.iter().enumerate() {
            let Some(accounting) = accounting else {
                continue;
            };
            let item = &self.items[position];
            let graph =
                match item.get("package") {
                    Some(serde_json::Value::String(package)) => dependencies
                        .get(package)
                        .ok_or_else(|| OutcomeReadError::Schema {
                            pointer: format!("/items/{position}/package"),
                            message: "accounting names an unknown dependency graph".to_owned(),
                        })?,
                    Some(_) => {
                        return Err(OutcomeReadError::Schema {
                            pointer: format!("/items/{position}/package"),
                            message: "an item package names a dependency".to_owned(),
                        });
                    }
                    None => own,
                };
            accounting
                .validate_references_in(graph)
                .map_err(|error| OutcomeReadError::Schema {
                    pointer: format!("/items/{position}/accounting"),
                    message: error.to_string(),
                })?;
        }
        Ok(())
    }
    /// Build and validate a settled `prove` document through the published
    /// outcome schema. Source and package settlement share this constructor.
    #[implements("FSpec-FR-833-AC-20")]
    #[ix_trace_rs::string_edge]
    pub fn prove(value: serde_json::Value) -> Result<Self, OutcomeReadError> {
        if value.get("operation").and_then(serde_json::Value::as_str) != Some("prove") {
            return Err(OutcomeReadError::Schema {
                pointer: "/operation".to_owned(),
                message: "the prove document builder requires operation `prove`".to_owned(),
            });
        }
        let bytes = fsl_foundation::canonical_json::encode(&value)?;
        read_outcome_document(&bytes)
    }

    /// The complete document as RFC 8785 JSON bytes.
    pub fn to_bytes(&self) -> Result<Vec<u8>, fsl_foundation::canonical_json::CanonicalJsonError> {
        fsl_foundation::canonical_json::encode(&self.as_json())
    }

    /// The wire format identifier.
    pub fn format(&self) -> &str {
        &self.format
    }

    /// The parsed operation.
    pub fn operation(&self) -> Operation {
        self.operation
    }

    /// The last entered stage, if known.
    pub fn last_stage(&self) -> Option<OutcomeStage> {
        self.last_stage
    }

    /// The outcome category spelling.
    pub fn category(&self) -> &str {
        &self.category
    }

    /// The complete item payloads in writer order.
    pub fn items(&self) -> &[serde_json::Value] {
        &self.items
    }

    /// The complete diagnostics in writer order.
    pub fn diagnostics(&self) -> &[serde_json::Value] {
        &self.diagnostics
    }

    /// The document's artifact payloads.
    pub fn artifacts(&self) -> &[serde_json::Value] {
        &self.artifacts
    }

    /// The operation result, absent only when the wire member is `null`.
    pub fn result(&self) -> Option<&serde_json::Value> {
        self.result.as_ref()
    }

    /// The optional analyze/execute registry.
    pub fn registry(&self) -> Option<&[serde_json::Value]> {
        self.registry.as_deref()
    }

    /// The optional analyze aggregate.
    pub fn aggregate(&self) -> Option<&serde_json::Value> {
        self.aggregate.as_ref()
    }

    /// The complete document as a JSON value, retaining every payload.
    pub fn as_json(&self) -> serde_json::Value {
        serde_json::to_value(self).expect("the outcome read model is JSON serializable")
    }
}

/// Why a complete `filament-outcome/1` document could not be read.
#[derive(Debug, thiserror::Error)]
pub enum OutcomeReadError {
    /// A new diagnostic stream lacks or contradicts actual caller context.
    #[error(transparent)]
    Diagnostics(#[from] crate::DiagnosticReadError),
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
    #[error("outcome schema violation at {pointer}: {message}")]
    Schema {
        /// The JSON pointer of the first invalid instance.
        pointer: String,
        /// The schema validator's reason for rejection.
        message: String,
    },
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

/// Strict-read the complete `filament-outcome/1` document.
///
/// The exact bytes are parsed as canonical JSON, validated against the
/// published draft 2020-12 schema, then decoded into the top-level read model.
/// Items, diagnostics, artifacts and results retain their complete JSON forms.
///
/// # Errors
/// Returns a canonical JSON error, the first schema violation with its JSON
/// pointer, or a typed member decoding error. No partial document is returned.
#[implements("FR-267-AC-33")]
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-81")]
#[implements("FR-621-AC-38")]
#[implements("FR-630-AC-14")]
#[implements(
    "FR-990-AC-16",
    "FR-990-AC-17",
    "FR-990-AC-18",
    "FR-990-AC-19",
    "FR-990-AC-20"
)]
pub fn read_outcome_document(bytes: &[u8]) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    read_outcome_document_in_context(bytes, None, None)
}

/// Strict-read an outcome under the caller's replay input byte ceiling.
///
/// # Errors
/// Preserves canonical, schema and member refusals. Diagnostic streams still
/// require their original grant and route context.
#[implements("FSpec-FR-331-AC-81", "FR-621-AC-38")]
pub fn read_outcome_document_bounded(
    bytes: &[u8],
    limits: crate::ReplayLimits,
) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    read_outcome_document_in_context(bytes, Some(limits), None)
}

/// Read diagnostics against an explicit input bound and the actual caller route/grant.
///
/// # Errors
/// Preserves canonical/schema/member refusals and diagnostic context failures.
#[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-81")]
pub fn read_outcome_document_with_diagnostics(
    bytes: &[u8],
    limits: crate::ReplayLimits,
    context: &crate::DiagnosticReadContext<'_>,
) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    read_outcome_document_in_context(bytes, Some(limits), Some(context))
}

#[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-81")]
fn read_outcome_document_in_context(
    bytes: &[u8],
    limits: Option<crate::ReplayLimits>,
    context: Option<&crate::DiagnosticReadContext<'_>>,
) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    let _canonical =
        filament_canonical::read(bytes, limits.map_or(u64::MAX, |limits| limits.input_bytes))?;
    let wire: serde_json::Value =
        serde_json::from_slice(bytes).map_err(|source| OutcomeReadError::Member {
            path: String::new(),
            source,
        })?;
    read_outcome_document_owned_in_context(wire, context)
}

/// Validate an already materialized outcome value through the shared semantic,
/// schema and accounting readers. This admits shape, without native authority.
/// Callers that accept bytes must first perform canonical byte admission.
///
/// # Errors
/// Returns the same typed shape and member errors as [`read_outcome_document`].
#[implements("FR-621-AC-38", "FR-621-AC-42", "FR-990-AC-20")]
pub fn read_outcome_document_owned(
    wire: serde_json::Value,
) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    read_outcome_document_owned_in_context(wire, None)
}

fn read_outcome_document_owned_in_context(
    wire: serde_json::Value,
    context: Option<&crate::DiagnosticReadContext<'_>>,
) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    let mut accounting_omissions = Vec::new();
    if let Some(items) = wire.get("items").and_then(serde_json::Value::as_array) {
        for (index, item) in items.iter().enumerate() {
            recording::read_in_document(item, item, &wire, &format!("/items/{index}"))?;
            if let Some(record) = item.get("record") {
                recording::read_in_document(
                    record,
                    item,
                    &wire,
                    &format!("/items/{index}/record"),
                )?;
            }
            accounting_omissions.push(recording::accounting_may_be_absent(item, &wire)?);
        }
    }
    let schema = outcome_schema().map_err(OutcomeReadError::SchemaDefinition)?;
    if let Err(errors) = schema.validate(&wire) {
        let error = errors
            .into_iter()
            .next()
            .expect("a failed validation has at least one error");
        return Err(OutcomeReadError::Schema {
            pointer: error.instance_path.to_string(),
            message: error.to_string(),
        });
    }

    let items = wire
        .get("items")
        .and_then(serde_json::Value::as_array)
        .expect("the schema requires items");
    fn record(item: &serde_json::Value) -> &serde_json::Value {
        item.get("record").unwrap_or(item)
    }
    let has_stream = items
        .iter()
        .any(|item| record(item).get("load_buffering_diagnostics").is_some());
    if context.is_none() && has_stream {
        return Err(crate::DiagnosticReadError::ContextRequired.into());
    }
    if let Some(context) = context {
        let mut streams = Vec::new();
        for (position, item) in items.iter().enumerate() {
            let index = item
                .get("request_index")
                .and_then(serde_json::Value::as_u64)
                .and_then(|index| usize::try_from(index).ok())
                .map(RequestIndex::new)
                .ok_or_else(|| OutcomeReadError::Schema {
                    pointer: format!("/items/{position}/request_index"),
                    message: "request index is outside the native domain".into(),
                })?;
            if !context.items.iter().any(|item| item.request_index == index) {
                return Err(crate::DiagnosticReadError::ItemContext(index).into());
            }
            let record = record(item);
            if streams.iter().any(|(prior, _, _)| *prior == index) {
                return Err(crate::DiagnosticReadError::ItemContext(index).into());
            }
            let stream = record
                .get("load_buffering_diagnostics")
                .map(|value| {
                    serde_json::from_value::<crate::RecordedDiagnosticStream>(value.clone())
                        .map_err(|source| OutcomeReadError::Member {
                            path: format!("/items/{position}/load_buffering_diagnostics"),
                            source,
                        })
                })
                .transpose()?;
            let legacy_pairs = record
                .get("warnings")
                .and_then(serde_json::Value::as_array)
                .is_some_and(|warnings| {
                    warnings.iter().any(|warning| {
                        warning.get("code").and_then(serde_json::Value::as_str)
                            == Some("memory.load-buffering-shape")
                    })
                });
            streams.push((index, stream, legacy_pairs));
        }
        crate::shared_wire::validate_diagnostic_context(context, |index| {
            streams
                .iter()
                .find(|(candidate, _, _)| *candidate == index)
                .map(|(_, stream, legacy)| (stream.as_ref(), *legacy))
        })?;
    }
    if let Some(items) = wire.get("items").and_then(serde_json::Value::as_array) {
        for (index, item) in items.iter().enumerate() {
            if let Some(replay) = item
                .get("replay")
                .filter(|replay| replay.get("status").is_some())
            {
                let replay: RefinementReplayOutput = serde_json::from_value(replay.clone())
                    .map_err(|source| OutcomeReadError::Member {
                        path: format!("/items/{index}/replay"),
                        source,
                    })?;
                replay
                    .validate_shape()
                    .map_err(|error| OutcomeReadError::Schema {
                        pointer: format!("/items/{index}/replay"),
                        message: error.to_string(),
                    })?;
            }
        }
    }
    let mut document: OutcomeDocumentRead =
        serde_path_to_error::deserialize(wire).map_err(|error| OutcomeReadError::Member {
            path: error.path().to_string(),
            source: error.into_inner(),
        })?;
    document.accounting = document
        .items
        .iter()
        .enumerate()
        .map(|(position, item)| {
            if !matches!(
                document.operation,
                Operation::Analyze | Operation::Prove | Operation::Execute
            ) || item.get("kind").and_then(serde_json::Value::as_str) == Some("simulation")
            {
                return Ok(None);
            }
            let pointer = format!("/items/{position}/accounting");
            let failure = |message| OutcomeReadError::Schema {
                pointer: pointer.clone(),
                message,
            };
            let value = item.get("accounting").cloned();
            let Some(value) = value else {
                if accounting_omissions.get(position) == Some(&true) {
                    return Ok(None);
                }
                return Err(failure("analysis item has no accounting".to_owned()));
            };
            let accounting = accounting::ItemAccounting::read_native(value)
                .map_err(|error| failure(error.to_string()))?;
            let index = item
                .get("request_index")
                .and_then(serde_json::Value::as_u64)
                .and_then(|index| usize::try_from(index).ok())
                .ok_or_else(|| failure("analysis item has no exact request index".to_owned()))?;
            let settlement = match item
                .get("record")
                .and_then(|record| record.get("settled_by"))
                .and_then(serde_json::Value::as_str)
            {
                Some("result") => accounting::AccountingSettlement::Result,
                Some("disposition") => accounting::AccountingSettlement::Disposition,
                _ => return Err(failure("analysis item has no settlement owner".to_owned())),
            };
            accounting
                .validate_identity(RequestIndex::new(index), settlement)
                .map_err(|error| failure(error.to_string()))?;
            Ok(Some(accounting))
        })
        .collect::<Result<_, OutcomeReadError>>()?;
    Ok(document)
}

/// The published outcome schema, compiled for one read: the reader keeps no
/// process-wide cache (FR-284-AC-4).
fn outcome_schema() -> Result<jsonschema::JSONSchema, String> {
    let schema: serde_json::Value =
        serde_json::from_str(OUTCOME_SCHEMA_1).map_err(|error| error.to_string())?;
    jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .map_err(|error| error.to_string())
}

/// The settled requirement items of an `execute` call (FR-963): one FR-621
/// item entry per item, written in place of `items`, and FR-635's `registry`.
#[derive(Clone, Debug, Eq, PartialEq)]
struct RequirementItems {
    entries: Vec<serde_json::Value>,
    registry: serde_json::Value,
}

impl Serialize for OutcomeDocument {
    #[implements("FR-286-AC-44")]
    #[implements(
        "FR-355-AC-1",
        "FR-355-AC-2",
        "FR-355-AC-3",
        "FR-355-AC-4",
        "FR-355-AC-5"
    )]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let fields = if self.generate.is_some() || self.empty_lifecycle_members {
            10
        } else if self.requirements.is_some() {
            9
        } else {
            8
        };
        let mut document = serializer.serialize_struct("OutcomeDocument", fields)?;
        document.serialize_field("format", &self.format)?;
        document.serialize_field("operation", &self.operation)?;
        document.serialize_field("last_stage", &self.last_stage)?;
        document.serialize_field("category", self.category.as_str())?;
        if let Some(generate) = &self.generate {
            document.serialize_field("items", &generate.items)?;
        } else if let Some(requirements) = &self.requirements {
            document.serialize_field("items", &requirements.entries)?;
        } else {
            #[cfg(feature = "filament-extraction")]
            if let Some(report) = &self.filament_fences {
                document.serialize_field("items", &report.fences)?;
            } else if let Some(report) = &self.native_fences {
                document.serialize_field("items", &report.fences)?;
            } else {
                document.serialize_field("items", self.items())?;
            }
            #[cfg(not(feature = "filament-extraction"))]
            document.serialize_field("items", self.items())?;
        }
        document.serialize_field("diagnostics", &self.diagnostics)?;
        document.serialize_field("artifacts", &[(); 0])?;
        document.serialize_field("result", &self.result)?;
        if let Some(generate) = &self.generate {
            document.serialize_field("registry", &generate.registry)?;
            document.serialize_field("aggregate", &generate.aggregate)?;
        } else if let Some(requirements) = &self.requirements {
            document.serialize_field("registry", &requirements.registry)?;
        } else if self.empty_lifecycle_members {
            document.serialize_field("registry", &[(); 0])?;
            document.serialize_field(
                "aggregate",
                &serde_json::json!({"status": "incomplete", "gaps": []}),
            )?;
        }
        document.end()
    }
}

/// Why a document could not be written.
#[derive(Debug, thiserror::Error)]
#[error("the outcome document could not be encoded: {0}")]
pub struct OutcomeWriteError(#[from] fsl_foundation::canonical_json::CanonicalJsonError);

impl OutcomeDocument {
    /// The original published format identifier.
    pub fn format(&self) -> &str {
        self.format
    }
    /// The operation that produced this document.
    pub fn operation(&self) -> Operation {
        self.operation
    }
    /// The original typed execute result.
    pub fn execute_result(&self) -> Option<&ExecuteResult> {
        match self.result.as_ref()? {
            OutcomeResult::Execute(result) => Some(result),
            _ => None,
        }
    }
    /// The original packaged result's byte count and destinations.
    pub fn packaged_result(&self) -> Option<(usize, Option<&str>, Option<&str>)> {
        match self.result.as_ref()? {
            OutcomeResult::Packaged(result) => Some((
                result.package.bytes,
                result.package.output.as_deref(),
                result.package.handoff.as_deref(),
            )),
            _ => None,
        }
    }
    /// Whether the original operation stored any result variant.
    pub fn has_result(&self) -> bool {
        self.result.is_some()
    }
    /// The original requirement entries and registry, without formatting them.
    pub fn requirement_items(&self) -> Option<(&[serde_json::Value], &serde_json::Value)> {
        self.requirements
            .as_ref()
            .map(|items| (items.entries.as_slice(), &items.registry))
    }
    /// Whether the original operation stored generation items.
    pub fn has_generate_items(&self) -> bool {
        self.generate.is_some()
    }
    /// Whether the original document writes the empty lifecycle members.
    pub fn empty_lifecycle_members(&self) -> bool {
        self.empty_lifecycle_members
    }
    /// The original Filament fence report.
    #[cfg(feature = "filament-extraction")]
    pub fn filament_fences(&self) -> Option<&crate::spine::FenceReport> {
        self.filament_fences.as_ref()
    }
    /// This document with `last_stage` (FR-286): the greatest stage it entered.
    #[must_use]
    pub fn with_last_stage(mut self, last_stage: Option<OutcomeStage>) -> Self {
        self.last_stage = last_stage;
        self
    }

    /// One check document carrying an independent result for every native fence.
    #[cfg(feature = "filament-extraction")]
    pub fn from_native_fences(report: &crate::spine::NativeFenceReport) -> Self {
        let category =
            Category::most_severe(report.fences.iter().map(|fence| fence.category.exit_code()))
                .and_then(|worst| {
                    report
                        .fences
                        .iter()
                        .find(|fence| fence.category.exit_code() == worst)
                })
                .map_or(Category::Success, |fence| fence.category);
        let mut document = Self::new(Operation::Check, Some(OutcomeStage::S4), category);
        document.native_fences = Some(report.clone());
        document
    }

    /// One Check-stage document carrying every Filament fence result (FR-355).
    #[cfg(feature = "filament-extraction")]
    #[implements(
        "FR-355-AC-1",
        "FR-355-AC-2",
        "FR-355-AC-3",
        "FR-355-AC-4",
        "FR-355-AC-5",
        "FR-355-AC-6",
        "FR-355-AC-8"
    )]
    pub fn from_filament_fences(report: &crate::spine::FenceReport) -> Self {
        let category =
            Category::most_severe(report.fences.iter().map(|fence| fence.category.exit_code()))
                .and_then(|worst| {
                    report
                        .fences
                        .iter()
                        .find(|fence| fence.category.exit_code() == worst)
                })
                .map_or(Category::Success, |fence| fence.category);
        let mut document = Self::new(Operation::CheckFences, Some(OutcomeStage::S3), category);
        document.filament_fences = Some(report.clone());
        document
    }

    /// A whole-inventory Filament fence operation stopped before its report.
    #[cfg(feature = "filament-extraction")]
    #[implements("FR-355-AC-7")]
    pub fn from_filament_fence_failure(
        failure: &StageFailure<crate::spine::FilamentFenceCheckCause>,
    ) -> Self {
        match failure {
            StageFailure::Refused(cause) => Self::new(
                Operation::CheckFences,
                Some(OutcomeStage::S0),
                cause.code().category(),
            )
            .with_diagnostics(vec![OutcomeDiagnostic::new(
                None,
                cause.code().as_str(),
                None,
                cause.to_string(),
            )]),
            StageFailure::RefusedWithPayload(cause, _) => Self::new(
                Operation::CheckFences,
                Some(OutcomeStage::S0),
                cause.code().category(),
            )
            .with_diagnostics(vec![OutcomeDiagnostic::new(
                None,
                cause.code().as_str(),
                None,
                cause.to_string(),
            )]),
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
                Self::from_stopped(Operation::CheckFences, Stopped::Limit(limit.clone()))
            }
            StageFailure::Cancelled(cause) => {
                Self::from_stopped(Operation::CheckFences, Stopped::Cancelled(*cause))
            }
            StageFailure::Fault(fault) => {
                Self::from_stopped(Operation::CheckFences, Stopped::Fault(fault.clone()))
            }
        }
    }

    /// The document of a native-fence check that failed as a whole, before or
    /// instead of reporting any fence: extraction refusal, a limit, cancellation
    /// or an internal fault. It carries no items.
    #[cfg(feature = "filament-extraction")]
    pub fn from_native_fence_failure(
        failure: &StageFailure<crate::spine::FenceCheckCause>,
    ) -> Self {
        let refused = |cause: &crate::spine::FenceCheckCause| {
            let crate::spine::FenceCheckCause::Extraction(diagnostic) = cause;
            Self::new(Operation::Check, None, cause.code().category()).with_diagnostics(vec![
                OutcomeDiagnostic::new(None, cause.code().as_str(), None, diagnostic.to_string()),
            ])
        };
        match failure {
            StageFailure::Refused(cause) => refused(cause),
            StageFailure::RefusedWithPayload(cause, ()) => refused(cause),
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, ()) => {
                let refusal = crate::spine::CompileRefusal::Limit(limit.clone());
                Self::new(
                    Operation::Check,
                    Some(refusal.stage().into()),
                    Category::Incomplete,
                )
                .with_diagnostics(vec![
                    OutcomeDiagnostic::from_compile_refusal_for_operation(
                        Operation::Check,
                        &refusal,
                    ),
                ])
            }
            StageFailure::Cancelled(cause) => Self::cancelled(Operation::Check, *cause),
            StageFailure::Fault(fault) => Self::faulted(Operation::Check, fault),
        }
    }
    /// Report an original native physical allocation failure, retaining its
    /// request and the original expression point when evaluation supplied one.
    #[implements("FR-286-AC-43")]
    pub fn native_allocation(
        operation: Operation,
        requested: usize,
        location: Option<&ExpressionLocation>,
    ) -> Self {
        let details = native_allocation_details(requested, location);
        Self::new(operation, None, Category::Incomplete).with_diagnostics(vec![
            OutcomeDiagnostic::new(
                Some("allocation-failed"),
                Code::ResourceExhausted.as_str(),
                None,
                "the original native allocation failed",
            )
            .with_details(Some(details)),
        ])
    }

    /// A document of `operation` that last reached `last_stage` with the
    /// outcome's `category`, and no items, diagnostics or artifacts.
    pub fn new(operation: Operation, last_stage: Option<OutcomeStage>, category: Category) -> Self {
        Self {
            #[cfg(feature = "filament-extraction")]
            native_fences: None,
            #[cfg(feature = "filament-extraction")]
            filament_fences: None,
            format: OUTCOME_FORMAT,
            operation,
            last_stage,
            category,
            items: Vec::new(),
            retained_recording_items: None,
            diagnostics: Vec::new(),
            result: None,
            requirements: None,
            generate: None,
            empty_lifecycle_members: false,
        }
    }

    /// The last lifecycle stage represented by this typed document.
    pub const fn last_stage(&self) -> Option<OutcomeStage> {
        self.last_stage
    }

    /// Build the typed `native-generate/1` outcome with ordered item artifacts,
    /// a backend registry and the required aggregate (FR-286-AC-44).
    #[implements("FR-286-AC-44")]
    pub fn from_generate(
        items: Vec<GenerateOutcomeItem>,
        registry: Vec<serde_json::Value>,
    ) -> Self {
        Self::from_generate_at(Some(OutcomeStage::S5), items, registry)
    }

    /// Build the typed generate outcome at the stage the caller actually
    /// reached, including source/package admission failures before S5.
    #[implements("FR-286-AC-44")]
    pub fn from_generate_at(
        last_stage: Option<OutcomeStage>,
        items: Vec<GenerateOutcomeItem>,
        registry: Vec<serde_json::Value>,
    ) -> Self {
        let gaps = items
            .iter()
            .filter(|item| {
                item.required && (item.result != "generated" || item.artifacts.is_empty())
            })
            .map(|item| GenerateGap {
                request_index: item.request_index,
                reason: "required-item-not-generated",
                result: item.result,
            })
            .collect::<Vec<_>>();
        let category = Category::most_severe(items.iter().map(|item| item.category().exit_code()))
            .and_then(|worst| {
                items
                    .iter()
                    .find(|item| item.category().exit_code() == worst)
            })
            .map_or(Category::Success, |item| item.category());
        let aggregate = GenerateAggregate {
            status: if gaps.is_empty() {
                "complete"
            } else {
                "incomplete"
            },
            gaps,
        };
        let mut document = Self::new(Operation::Generate, last_stage, category);
        document.generate = Some(Box::new(GenerateItems {
            items,
            registry,
            aggregate,
        }));
        document
    }

    /// A document of `operation` over its requested `items`, in request
    /// order. Its category is the most severe item's under ADR-029 CB-4
    /// (FR-285's order 30, 20, 21, 22, 10, 11, 0), the first such item's on a
    /// tie, and `success` with no items. A clause still pending when the
    /// trace ends has the category `pending`, whose catalog exit is 0.
    pub fn settled(
        operation: Operation,
        last_stage: Option<OutcomeStage>,
        items: Vec<OutcomeItem>,
    ) -> Self {
        let code = |item: &OutcomeItem| item.category.exit_code();
        let category = Category::most_severe(items.iter().map(code))
            .and_then(|worst| items.iter().find(|item| code(item) == worst))
            .map_or(Category::Success, |item| item.category);
        Self::new(operation, last_stage, category).with_items(items)
    }

    /// The `monitor` document of `runs`, one item per clause run in request
    /// order: each run is `(clause, report)`, its request index its position
    /// in `runs`. The category is [`Self::settled`]'s, so a document whose
    /// only item is a pending clause is pending, exit 0 (FR-286-AC-8).
    ///
    /// # Errors
    ///
    /// [`ClauseRunNotAnItem`] for the first run that is an evaluator fault or
    /// inconclusive: the request fails as a whole (FR-283).
    pub fn from_clause_runs<'a>(
        last_stage: Option<OutcomeStage>,
        runs: impl IntoIterator<Item = (&'a str, &'a ClauseRunReport)>,
    ) -> Result<Self, ClauseRunNotAnItem> {
        let items = runs
            .into_iter()
            .enumerate()
            .map(|(index, (clause, report))| {
                OutcomeItem::from_clause_run(RequestIndex::new(index), clause, report)
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self::settled(Operation::Monitor, last_stage, items))
    }

    /// This document with one entry per requested item, in request order.
    ///
    /// An item whose `certificate-rejected` cause pairs a rule with a locus
    /// that FSpec FR-331 does not list is FSL's own fault: the document is
    /// the internal-failure document of that invariant
    /// (`certificate-rejection-pair`) and holds no item.
    #[must_use]
    #[implements("FR-338-AC-13")]
    pub fn with_items(mut self, items: Vec<OutcomeItem>) -> Self {
        if items.iter().any(OutcomeItem::has_unlisted_rejection_pair) {
            let fault = filament_semantic_value::catalog::InternalFault::new(
                "outcome",
                "certificate-rejection-pair",
            );
            return Self::faulted(self.operation, &fault);
        }
        #[cfg(feature = "filament-extraction")]
        {
            self.native_fences = None;
            self.filament_fences = None;
        }
        self.retained_recording_items = None;
        self.items = items;
        self
    }

    /// Share already funded recording failure items without copying their rows.
    #[must_use]
    #[implements("FR-621-AC-42")]
    pub fn with_retained_recording_items(
        mut self,
        items: std::sync::Arc<Vec<OutcomeItem>>,
    ) -> Self {
        if items.iter().any(OutcomeItem::has_unlisted_rejection_pair) {
            return Self::faulted(
                self.operation,
                &filament_semantic_value::catalog::InternalFault::new(
                    "outcome",
                    "certificate-rejection-pair",
                ),
            );
        }
        #[cfg(feature = "filament-extraction")]
        {
            self.native_fences = None;
            self.filament_fences = None;
        }
        self.items.clear();
        self.retained_recording_items = Some(items);
        self
    }

    /// This `package` document carrying what the compile produced as its
    /// `packaged` result (FR-286 "Compile results"): the package's length in
    /// bytes, the path of the package file written and the path of the
    /// handoff directory written, each `None` when nothing was written.
    #[must_use]
    pub fn with_packaged(
        mut self,
        bytes: usize,
        output: Option<String>,
        handoff: Option<String>,
    ) -> Self {
        self.result = Some(OutcomeResult::Packaged(PackagedOutcome {
            kind: "packaged",
            package: PackagedMembers {
                bytes,
                output,
                handoff,
            },
        }));
        self
    }

    /// This `export` document carrying FSpec FR-817's outcome `export` as its
    /// `exported` result (FR-286 "Export outcomes").
    #[must_use]
    pub fn with_export(mut self, export: serde_json::Value) -> Self {
        self.result = Some(OutcomeResult::Exported(ExportedOutcome {
            kind: "exported",
            export,
        }));
        self
    }

    /// This document with its diagnostics.
    #[must_use]
    pub fn with_diagnostics(mut self, diagnostics: Vec<OutcomeDiagnostic>) -> Self {
        self.diagnostics = diagnostics;
        self
    }

    /// This `analyze` or `prove` document of a whole-request refusal, with the
    /// empty `aggregate` and `registry` required by FR-621 and FSpec FR-833.
    #[implements("FSpec-FR-833-AC-20")]
    #[must_use]
    pub fn with_empty_lifecycle_members(mut self) -> Self {
        self.empty_lifecycle_members =
            matches!(self.operation, Operation::Analyze | Operation::Prove);
        self
    }

    /// This `analyze` document with the empty lifecycle members FR-621
    /// requires. Kept for existing analyze callers.
    #[must_use]
    pub fn with_empty_analyze_members(mut self) -> Self {
        self.empty_lifecycle_members = self.operation == Operation::Analyze;
        self
    }

    /// This `execute` document with the settled requirement items of its
    /// call (FR-963): `items` holds one FR-621 item `entries` entry per item,
    /// in package order, `registry` is FR-635's `{backend, tool}` list the
    /// items were negotiated against, and `category` is the most severe of
    /// the call's and the items' categories. `result` stays the call's.
    #[must_use]
    pub fn with_requirement_items(
        mut self,
        category: Category,
        entries: Vec<serde_json::Value>,
        registry: serde_json::Value,
    ) -> Self {
        self.category = category;
        self.requirements = Some(Box::new(RequirementItems { entries, registry }));
        self
    }

    /// The outcome's O-16 category, from which FR-285 derives the exit code.
    pub fn category(&self) -> Category {
        self.category
    }

    /// The document's terminal-record items, in request order.
    /// Native fence check items are available through `native_fences`.
    pub fn items(&self) -> &[OutcomeItem] {
        self.retained_recording_items
            .as_deref()
            .map_or(self.items.as_slice(), Vec::as_slice)
    }

    /// Native fence check items, when this is a Markdown check document.
    #[cfg(feature = "filament-extraction")]
    pub fn native_fences(&self) -> Option<&crate::spine::NativeFenceReport> {
        self.native_fences.as_ref()
    }

    /// The document's diagnostics.
    pub fn diagnostics(&self) -> &[OutcomeDiagnostic] {
        &self.diagnostics
    }

    /// The document of a `parse` outcome. Completed S1/S2 work carries its
    /// parsed report, including when S2 later refuses recovered syntax.
    #[implements("FR-663-AC-1")]
    #[implements("FR-663-AC-2")]
    pub fn from_parse(result: &Result<Staged<ParsedUnitSource>, FrontEndFailure>) -> Self {
        match result {
            Ok(staged) => {
                let parsed = crate::spine::ParseReport {
                    source: staged.value().source().reference().clone(),
                    path: staged.value().source().path().to_owned(),
                    bytes: staged.value().source().text().len(),
                    limits: staged.value().syntax().effective_limits(),
                    tokens: staged.value().syntax().cst().tokens().len(),
                    nodes: staged.value().syntax().cst().nodes().len(),
                    work_units: staged.work().s1,
                };
                let mut document =
                    Self::new(Operation::Parse, Some(OutcomeStage::S2), Category::Success);
                document.result = Some(OutcomeResult::Parsed(ParsedOutcome::from(&parsed)));
                document
            }
            Err(failure) => {
                let mut document = Self::from_failure(Operation::Parse, failure);
                let parsed = match failure {
                    StageFailure::RefusedWithPayload(_, payload)
                    | StageFailure::LimitWithPayload(_, payload) => payload.parsed.as_deref(),
                    _ => None,
                };
                document.result =
                    parsed.map(|parsed| OutcomeResult::Parsed(ParsedOutcome::from(parsed)));
                document
            }
        }
    }

    /// The document of a `format` outcome. The complete UTF-8 text is carried
    /// in the formatted result; S2 is the reporting default, not a stage run
    /// by this adapter.
    /// Refusals retain their original typed diagnostic and catalog category;
    /// internal failures report no stage (FR-286).
    pub fn from_format<E>(result: &Result<Staged<String>, E>) -> Self
    where
        for<'a> &'a E: Into<FormatOutcomeRefusal>,
    {
        match result {
            Ok(staged) => {
                let mut document =
                    Self::new(Operation::Format, Some(OutcomeStage::S2), Category::Success);
                document.result = Some(OutcomeResult::Formatted(FormattedOutcome {
                    kind: "formatted",
                    text: staged.value().clone(),
                }));
                document
            }
            Err(refusal) => {
                let refusal: FormatOutcomeRefusal = refusal.into();
                let stage = if refusal.category == Category::InternalFailure {
                    None
                } else {
                    Some(OutcomeStage::S2)
                };
                Self::new(Operation::Format, stage, refusal.category)
                    .with_diagnostics(vec![refusal.diagnostic])
            }
        }
    }

    /// The document of a `check` outcome: success at S4, which mints no
    /// identity, so no artifact; a failure names its category and retains
    /// every diagnostic the refused stage reported.
    pub fn from_check(result: &Result<Staged<CheckedUnit>, FrontEndFailure>) -> Self {
        match result {
            Ok(_) => Self::new(Operation::Check, Some(OutcomeStage::S4), Category::Success),
            Err(failure) => Self::from_failure(Operation::Check, failure),
        }
    }

    /// The document of a `package` outcome: success at S4.
    pub fn from_package(result: &Result<Staged<EmittedUnit>, FrontEndFailure>) -> Self {
        match result {
            Ok(_) => Self::new(
                Operation::Package,
                Some(OutcomeStage::S4),
                Category::Success,
            ),
            Err(failure) => Self::from_failure(Operation::Package, failure),
        }
    }

    /// The document of a front-end operation's failure.
    fn from_failure(operation: Operation, failure: &FrontEndFailure) -> Self {
        match failure {
            StageFailure::Refused(refusal) => Self::new(
                operation,
                Some(refusal.stage().into()),
                refusal.code().category(),
            )
            .with_diagnostics(
                OutcomeDiagnostic::from_compile_refusal_diagnostics_for_operation(
                    operation, refusal,
                ),
            ),
            StageFailure::RefusedWithPayload(refusal, _) => Self::new(
                operation,
                Some(refusal.stage().into()),
                refusal.code().category(),
            )
            .with_diagnostics(
                OutcomeDiagnostic::from_compile_refusal_diagnostics_for_operation(
                    operation, refusal,
                ),
            ),
            StageFailure::Limit(limit) => {
                let refusal = CompileRefusal::Limit(limit.clone());
                Self::new(
                    operation,
                    Some(refusal.stage().into()),
                    Category::Incomplete,
                )
                .with_diagnostics(vec![
                    OutcomeDiagnostic::from_compile_refusal_for_operation(operation, &refusal),
                ])
            }
            StageFailure::LimitWithPayload(limit, _) => {
                let refusal = CompileRefusal::Limit(limit.clone());
                Self::new(
                    operation,
                    Some(refusal.stage().into()),
                    Category::Incomplete,
                )
                .with_diagnostics(vec![
                    OutcomeDiagnostic::from_compile_refusal_for_operation(operation, &refusal),
                ])
            }
            StageFailure::Cancelled(cause) => Self::cancelled(operation, *cause),
            StageFailure::Fault(fault) => Self::faulted(operation, fault),
        }
    }

    /// The document of an `operation` whose stage stopped without a result:
    /// a reached limit is incomplete at its stage (as `check` and `package`
    /// write it), a cancel is incomplete at no stage with the cancel's cause,
    /// and a fault is an internal failure at no stage (FR-286).
    pub fn from_stopped(operation: Operation, stopped: Stopped) -> Self {
        match stopped {
            Stopped::Limit(limit) => {
                let refusal = CompileRefusal::Limit(limit);
                Self::new(
                    operation,
                    Some(refusal.stage().into()),
                    Category::Incomplete,
                )
                .with_diagnostics(vec![
                    OutcomeDiagnostic::from_compile_refusal_for_operation(operation, &refusal),
                ])
            }
            Stopped::Cancelled(cause) => Self::cancelled(operation, cause),
            Stopped::Fault(fault) => Self::faulted(operation, &fault),
        }
    }

    /// The document of a cancelled `operation`: incomplete, at no stage, with
    /// the cancel's cause as the diagnostic's.
    fn cancelled(operation: Operation, cause: CancelCause) -> Self {
        Self::new(operation, None, Category::Incomplete).with_diagnostics(vec![
            OutcomeDiagnostic::new(
                Some(match cause {
                    CancelCause::Requested => "requested",
                    CancelCause::Deadline => "deadline",
                }),
                Code::Cancelled.as_str(),
                None,
                "the operation was cancelled",
            ),
        ])
    }

    /// The document of an `operation` that hit a broken internal invariant:
    /// internal failure, at no stage, with the fault's catalog code.
    fn faulted(
        operation: Operation,
        fault: &filament_semantic_value::catalog::InternalFault,
    ) -> Self {
        Self::new(operation, None, fault.category()).with_diagnostics(vec![OutcomeDiagnostic::new(
            Some(fault.catalog_code().cause()),
            fault.catalog_code().code(),
            None,
            format!(
                "internal invariant {} broken in {}",
                fault.invariant(),
                fault.stage()
            ),
        )])
    }

    /// The document of a `replay` outcome: a settled arm's category at S8,
    /// or the refusal's category and diagnostic.
    pub fn from_replay(result: &Result<ReplayResult, ReplayRefusal>) -> Self {
        match result {
            Ok(arm) => {
                let row = arm
                    .to_function_json(None)
                    .and_then(|row| serde_json::from_str(&row).map_err(Into::into));
                Self::from_replay_row(arm, 0, row)
            }
            Err(refusal) => Self::from_replay_refusal(refusal),
        }
    }

    /// A successful replay outcome document with its already encoded result
    /// row. Callers that need the row in a separate result document can encode
    /// it once and pass the parsed value here.
    pub fn from_replay_with_row(result: &ReplayResult, row: serde_json::Value) -> Self {
        Self::from_replay_row(result, 0, Ok(row))
    }

    /// An FR-286 outcome when one FR-323 result row failed to serialize.
    /// Original owner and native failures retain their classification; the
    /// row position identifies the failed row, without a partial result.
    pub fn from_replay_output_failure(
        row_position: usize,
        error: &crate::result::CauseCodecError,
    ) -> Self {
        replay_row_output_failure(row_position, error)
    }

    /// Supply a raw result solely to exercise malformed outcome handling in
    /// downstream test targets.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn with_raw_result_for_test(mut self, result: serde_json::Value) -> Self {
        self.result = Some(OutcomeResult::Raw(result));
        self
    }

    /// The document of a refused replay.
    pub fn from_replay_refusal(refusal: &ReplayRefusal) -> Self {
        Self::from_replay_refusal_at(refusal, None)
    }

    /// The document of a refused replay, with the caller's request path when known.
    pub fn from_replay_refusal_at(refusal: &ReplayRefusal, request_path: Option<&str>) -> Self {
        Self::from_replay_refusal_with_context(refusal, request_path, None)
    }

    /// The document of a refused replay with its request path and package binding.
    #[implements("FR-286-AC-21")]
    #[implements("FR-286-AC-43")]
    pub fn from_replay_refusal_with_context(
        refusal: &ReplayRefusal,
        request_path: Option<&str>,
        artifact_identity: Option<&fsl_foundation::source::provenance::RawSourceRef>,
    ) -> Self {
        let locus = match refusal {
            ReplayRefusal::Request(crate::ReplayRequestRefusal::PackageMember { .. })
            | ReplayRefusal::PackageSources(_)
            | ReplayRefusal::DependencySources { .. }
            | ReplayRefusal::DependencySelections(_)
            | ReplayRefusal::RefinementInternals { .. } => refusal
                .pointer()
                .map(|pointer| request_document_locus(&pointer, request_path)),
            ReplayRefusal::Package(_) => artifact_identity
                .and_then(|identity| refusal.pointer().map(|pointer| (identity, pointer)))
                .map(|(identity, pointer)| OutcomeLocus::Artifact {
                    identity: identity.clone(),
                    pointer: package_artifact_pointer(&pointer),
                }),
            ReplayRefusal::PackageWithIdentity { identity, .. } => {
                identity.as_ref().and_then(|identity| {
                    refusal.pointer().map(|pointer| OutcomeLocus::Artifact {
                        identity: identity.clone(),
                        pointer: package_artifact_pointer(&pointer),
                    })
                })
            }
            _ => None,
        };
        if let ReplayRefusal::ObservedTemporalRefusal(
            fsl_eval::temporal::TemporalRefusal::NativeConstruction(
                fsl_eval::simulation::model::ClauseOutcome::Allocation {
                    requested,
                    location,
                },
            ),
        ) = refusal
        {
            return Self::native_allocation(Operation::Replay, *requested, location.as_ref())
                .with_last_stage(replay_stage(refusal));
        }
        if let ReplayRefusal::WitnessCodec(error) = refusal {
            return Self::new(
                Operation::Replay,
                replay_stage(refusal),
                error.catalog().0.category(),
            )
            .with_diagnostics(vec![OutcomeDiagnostic::from_cause_codec_error(error)]);
        }
        if let Some(failure) = refusal.output_admission_failure() {
            let (code, cause) = crate::execute::output_admission_catalog(failure);
            return Self::new(Operation::Replay, replay_stage(refusal), code.category())
                .with_diagnostics(vec![OutcomeDiagnostic::new(
                    Some(cause),
                    code.as_str(),
                    locus,
                    refusal.to_string(),
                )
                .with_output_admission_details(failure)]);
        }
        Self::new(
            Operation::Replay,
            replay_stage(refusal),
            refusal.code().category(),
        )
        .with_diagnostics(vec![OutcomeDiagnostic::new(
            refusal.cause(),
            refusal.code().as_str(),
            locus,
            refusal.to_string(),
        )
        .with_selection(refusal.selection())
        .with_details(match refusal {
            ReplayRefusal::ValueMaterialization(_)
            | ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
            | ReplayRefusal::RuntimeValuePathComparison(_) => refusal
                .native_allocation_requested()
                .map(|requested| native_allocation_details(requested, None)),
            ReplayRefusal::RefinementSubject(refusal) => match refusal.as_ref() {
                crate::ProtocolSystemsRefusal::Package(
                    fsl_eval::simulation::model::PendingPackageForm::World(
                        fsl_package::BareSelectionFailure::NativeJoin(failure),
                    )
                    | fsl_eval::simulation::model::PendingPackageForm::Reward(
                        fsl_package::BareSelectionFailure::NativeJoin(failure),
                    ),
                ) => failure
                    .limit()
                    .and_then(|limit| limit.catalog_fields())
                    .map(|fields| {
                        fields
                            .into_iter()
                            .map(|(name, value)| {
                                (name.to_owned(), serde_json::Value::String(value))
                            })
                            .collect()
                    }),
                _ => None,
            },
            ReplayRefusal::Admission(
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
            ) if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED => Some(
                record
                    .fields
                    .iter()
                    .map(|(name, value)| {
                        ((*name).to_owned(), serde_json::Value::String(value.clone()))
                    })
                    .collect(),
            ),
            _ => None,
        })])
    }

    fn from_replay_row(
        arm: &ReplayResult,
        row_position: usize,
        row: Result<serde_json::Value, crate::result::CauseCodecError>,
    ) -> Self {
        match row {
            Ok(row) => {
                let mut document =
                    Self::new(Operation::Replay, Some(OutcomeStage::S8), arm.category());
                document.result = Some(OutcomeResult::Replayed(ReplayedOutcome {
                    kind: "replayed",
                    results: vec![row],
                }));
                document
            }
            Err(error) => replay_row_output_failure(row_position, &error),
        }
    }

    /// The document of an `execute` outcome, last reaching S6a. A refused
    /// call carries its catalog code, cause and locus as one diagnostic; a
    /// completed or undefined call carries its `result`. An undefined call has category `undefined`, the one place that label
    /// appears.
    pub fn from_call(
        outcome: &mut CallOutcome,
        mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    ) -> Result<Self, crate::result::CauseCodecError> {
        let mut document = Self::new(
            Operation::Execute,
            match outcome {
                CallOutcome::RelationshipIncomplete(_) | CallOutcome::RelationshipLimit(_) => None,
                _ => Some(OutcomeStage::S6a),
            },
            outcome.category(),
        );
        match outcome {
            CallOutcome::Refused(refusal) => {
                document.diagnostics = vec![OutcomeDiagnostic::from_call_refusal(refusal)];
            }
            CallOutcome::Completed(value) => {
                document.result = Some(OutcomeResult::Execute(ExecuteResult::Completed {
                    value: ResultValue(value.form()),
                }));
            }
            CallOutcome::Undefined { reason, .. } => {
                document.result = Some(OutcomeResult::Execute(ExecuteResult::Undefined { reason }));
            }
            CallOutcome::Incomplete(incomplete) => {
                document.result = Some(OutcomeResult::Execute(ExecuteResult::Incomplete {
                    limit: ResultLimit::from(&*incomplete),
                }));
            }
            CallOutcome::FamilyIncomplete(cause) => {
                let owner = output_owner
                    .as_deref_mut()
                    .ok_or(crate::result::CauseCodecError::OutputAdmissionUnavailable)?;
                let projection =
                    cause.project_fields(&mut |request| owner.admit_value_funding(request));
                if let Err(failure) = projection {
                    if !matches!(
                        failure,
                        fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Unavailable
                    ) {
                        return Err(match failure {
                        fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Pending => {
                            crate::result::CauseCodecError::IncompleteProjection(
                                fsl_foundation::semantic_incomplete::IncompleteProjectionState::Pending,
                            )
                        }
                        fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Unavailable => unreachable!(),
                        fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Funding(
                            filament_exact::ValueFundingError::Policy(error),
                        ) => crate::result::CauseCodecError::IncompleteProjectionAdmission(error),
                        fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Funding(
                            filament_exact::ValueFundingError::Allocation { requested },
                        ) => crate::result::CauseCodecError::IncompleteProjectionNative(
                            crate::result::IncompleteProjectionNativeFailure::Allocation {
                                requested,
                            },
                        ),
                        fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Funding(
                            filament_exact::ValueFundingError::Capacity { requested },
                        ) => crate::result::CauseCodecError::IncompleteProjectionNative(
                            crate::result::IncompleteProjectionNativeFailure::Capacity {
                                requested,
                            },
                        ),
                    });
                    }
                }
                let fields = match cause.projected_fields() {
                    Ok(fields) => fields
                        .map(|fields| crate::projected_fields_json(fields, owner))
                        .transpose()?,
                    Err(fsl_foundation::semantic_incomplete::IncompleteProjectionState::Unavailable) => None,
                    Err(state @ fsl_foundation::semantic_incomplete::IncompleteProjectionState::Pending) => {
                        return Err(crate::result::CauseCodecError::IncompleteProjection(state));
                    }
                };
                let value_path = cause
                    .source_value_path()
                    .map(|path| crate::runtime_value_path_json(path, output_owner.as_deref_mut()))
                    .transpose()?;
                document.result = Some(OutcomeResult::Execute(ExecuteResult::FamilyIncomplete {
                    code: cause.code.clone(),
                    cause: cause.cause.clone(),
                    fields,
                    occurrence_index: cause.occurrence_index,
                    value_path,
                }));
            }
            CallOutcome::RelationshipIncomplete(reasons) => {
                document.result = Some(OutcomeResult::Execute(ExecuteResult::IncompleteReasons {
                    reasons: reasons.clone(),
                }));
            }
            CallOutcome::RelationshipLimit(limit) => {
                document.result = Some(OutcomeResult::Execute(ExecuteResult::IncompleteLimit {
                    limit,
                }));
            }
        }
        Ok(document)
    }

    /// The document of a `run`: a call that ran is [`Self::from_call`]'s
    /// document; a refusal is an
    /// `execute` document at the stage it reached with the refusal's
    /// category and every retained diagnostic; a cancel is incomplete; a
    /// fault is internal failure with its catalog code.
    pub fn from_run(
        result: &mut Result<CallOutcome, Box<RunRefusal>>,
        owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    ) -> Result<Self, crate::result::CauseCodecError> {
        match result {
            Ok(outcome) => Self::from_call(outcome, owner),
            Err(refusal) => Ok(Self::from_run_refusal(Operation::Execute, refusal)),
        }
    }

    /// Project an existing run refusal without taking ownership or executing it.
    /// The caller names the operation whose pipeline produced the refusal.
    pub fn from_run_refusal(operation: Operation, refusal: &RunRefusal) -> Self {
        let mut document = Self::run_refusal_document(operation, refusal);
        if let Some(details) = refusal.details() {
            document.diagnostics = std::mem::take(&mut document.diagnostics)
                .into_iter()
                .map(|diagnostic| diagnostic.with_details(Some(details.clone())))
                .collect();
        }
        document
    }

    #[implements("FR-404-AC-11")]
    fn run_refusal_document(operation: Operation, refusal: &RunRefusal) -> Self {
        match refusal {
            RunRefusal::RelationshipRequest { .. } => {
                Self::new(operation, None, refusal.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        None,
                        refusal.code().as_str(),
                        None,
                        refusal.to_string(),
                    ),
                ])
            }
            RunRefusal::Compile(compile) => {
                Self::new(operation, Some(compile.stage().into()), refusal.category())
                    .with_diagnostics(
                        OutcomeDiagnostic::from_compile_refusal_diagnostics_for_operation(
                            operation, compile,
                        ),
                    )
            }
            RunRefusal::Cancelled(cause) => Self::cancelled(operation, *cause),
            RunRefusal::Fault(fault) => Self::faulted(operation, fault),
            RunRefusal::SourceEnum(error) => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        RunRefusal::source_enum_cause(error),
                        refusal.code().as_str(),
                        None,
                        error.to_string(),
                    )],
                )
            }
            RunRefusal::ReferenceCatalog(error) => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        RunRefusal::catalog_cause(error),
                        refusal.code().as_str(),
                        None,
                        error.to_string(),
                    )],
                )
            }
            RunRefusal::Reference(error) => {
                if let Some(cause) = refusal.cancel_cause() {
                    return Self::cancelled(operation, cause);
                }
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        RunRefusal::reference_cause(error),
                        refusal.code().as_str(),
                        None,
                        error.to_string(),
                    )],
                )
            }
            // FR-277: a supplied-phase stop is phase-marked, not a
            // catalog record. Its category is the document's; the shared
            // result contract has no field for the phase context yet, so
            // nothing is invented for it here.
            RunRefusal::Supplied(stop) => match stop.cause {
                filament_semantic_value::supplied_stop::SuppliedCause::Cancelled(cause) => {
                    Self::cancelled(operation, cause)
                }
                filament_semantic_value::supplied_stop::SuppliedCause::Limit(_) => {
                    Self::new(operation, Some(OutcomeStage::S6a), refusal.category())
                }
                filament_semantic_value::supplied_stop::SuppliedCause::Input { .. }
                | filament_semantic_value::supplied_stop::SuppliedCause::Storage(_)
                | filament_semantic_value::supplied_stop::SuppliedCause::Capacity(_) => {
                    Self::new(operation, Some(OutcomeStage::S6a), refusal.category())
                        .with_diagnostics(vec![OutcomeDiagnostic::new(
                            fsl_eval::value::supplied_stop_cause(stop),
                            fsl_eval::value::supplied_stop_code(stop).as_str(),
                            None,
                            refusal.to_string(),
                        )])
                }
            },
            RunRefusal::UnsupportedHelper(_) => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category())
            }
            RunRefusal::ObjectEnvironment(record) => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        Some(record.catalog.cause()),
                        refusal.code().as_str(),
                        None,
                        refusal.to_string(),
                    )],
                )
            }
            RunRefusal::PopulationIncomplete { incomplete, .. } => {
                let mut document =
                    Self::new(operation, Some(OutcomeStage::S6a), refusal.category());
                document.result = Some(OutcomeResult::Execute(ExecuteResult::IncompleteLimit {
                    limit: incomplete.limit_kind.setting().name(),
                }));
                document.with_diagnostics(vec![OutcomeDiagnostic::new(
                    Some("insufficient-next-charge"),
                    refusal.code().as_str(),
                    None,
                    refusal.to_string(),
                )])
            }
            RunRefusal::Unsupported(entry) => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        Some(entry.catalog_code().cause()),
                        refusal.code().as_str(),
                        None,
                        refusal.to_string(),
                    )],
                )
            }
            RunRefusal::SourceNotSupplied { .. } => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        Some("missing-member"),
                        refusal.code().as_str(),
                        None,
                        refusal.to_string(),
                    )],
                )
            }
            RunRefusal::Argument { defect, .. } => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        Some(defect.cause),
                        refusal.code().as_str(),
                        None,
                        refusal.to_string(),
                    )],
                )
            }
            RunRefusal::UnsupportedResult { .. }
            | RunRefusal::UnsupportedParameter { .. }
            | RunRefusal::PackageProjection(_) => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        Some("unsupported-feature"),
                        refusal.code().as_str(),
                        None,
                        refusal.to_string(),
                    )],
                )
            }
            RunRefusal::MissingDeclaration { .. }
            | RunRefusal::RunTokenExhausted
            | RunRefusal::UnknownParameter { .. }
            | RunRefusal::DuplicateArgument { .. }
            | RunRefusal::UnboundParameter { .. }
            | RunRefusal::WrongValueKind { .. }
            | RunRefusal::Admission { .. }
            | RunRefusal::Storage { .. }
            | RunRefusal::PrepareLimit(_)
            | RunRefusal::DanglingReference { .. } => {
                Self::new(operation, Some(OutcomeStage::S6a), refusal.category()).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        None,
                        refusal.code().as_str(),
                        None,
                        refusal.to_string(),
                    )],
                )
            }
        }
    }

    /// The document's bytes: the same document gives the same bytes.
    pub fn to_bytes(&self) -> Result<Vec<u8>, OutcomeWriteError> {
        Ok(fsl_foundation::canonical_json::encode(self)?)
    }
}

fn request_document_locus(pointer: &str, request_path: Option<&str>) -> OutcomeLocus {
    let pointer = match request_path {
        Some(_) => format!("/request{pointer}"),
        None => pointer.to_owned(),
    };
    OutcomeLocus::Document {
        document: None,
        path: request_path.map(str::to_owned),
        member: pointer_member(&pointer),
        pointer,
        object: None,
    }
}

#[ix_trace_rs::string_edge]
fn package_artifact_pointer(pointer: &str) -> String {
    match pointer.strip_prefix("/package") {
        Some("") => String::new(),
        Some(remainder) if remainder.starts_with('/') => remainder.to_owned(),
        _ => pointer.to_owned(),
    }
}

/// The last stage a replay refusal reached: a recompile refusal's own spine
/// stage, S8 for every other refusal (the replay itself refused), and none
/// for a fault, whose stage is untyped.
#[implements("FR-286-AC-21")]
fn replay_row_output_failure(
    row_position: usize,
    error: &crate::result::CauseCodecError,
) -> OutcomeDocument {
    let mut diagnostic = OutcomeDiagnostic::from_cause_codec_error(error);
    diagnostic.message =
        format!("replay result row at position {row_position} did not serialize: {error}");
    OutcomeDocument::new(Operation::Replay, None, error.catalog().0.category())
        .with_diagnostics(vec![diagnostic])
}

fn replay_stage(refusal: &ReplayRefusal) -> Option<OutcomeStage> {
    match refusal {
        ReplayRefusal::WitnessCodec(error) => match error.catalog().0 {
            Code::OutputFailure | Code::RuntimeInvariant => None,
            _ => Some(OutcomeStage::S8),
        },
        ReplayRefusal::Recompile { refusal, .. } => Some(refusal.stage().into()),
        ReplayRefusal::RecompileWithProtocolResults { refusal, .. }
        | ReplayRefusal::RefinementInternals { refusal, .. } => Some(refusal.stage().into()),
        ReplayRefusal::Fault(_)
        | ReplayRefusal::HostAllocationFailed(_)
        | ReplayRefusal::CatalogUnavailable(_)
        | ReplayRefusal::InvalidPackageName(_)
        | ReplayRefusal::ObservedTemporalRefusal(fsl_eval::temporal::TemporalRefusal::Fault(_))
        | ReplayRefusal::Admission(AdmissionFailure::Fault(_)) => None,
        ReplayRefusal::ConsumingUse { .. }
        | ReplayRefusal::FamilyIncomplete(_)
        | ReplayRefusal::Request(_)
        | ReplayRefusal::Package(_)
        | ReplayRefusal::PackageWithIdentity { .. }
        | ReplayRefusal::PackageEvidence(_)
        | ReplayRefusal::DomainPackages(_)
        | ReplayRefusal::LimitAboveReader(_)
        | ReplayRefusal::SourceCount(_)
        | ReplayRefusal::PackageSources(_)
        | ReplayRefusal::PackageRead(_)
        | ReplayRefusal::CatalogPackage(_)
        | ReplayRefusal::DependencySources { .. }
        | ReplayRefusal::DependencySelections(_)
        | ReplayRefusal::DependencyInput(_)
        | ReplayRefusal::UnknownFunction { .. }
        | ReplayRefusal::UnknownRefinement { .. }
        | ReplayRefusal::RefinementSubject(_)
        | ReplayRefusal::UnknownOwner { .. }
        | ReplayRefusal::NotImportable { .. }
        | ReplayRefusal::ImportedFunctionTarget { .. }
        | ReplayRefusal::ClaimOccurrence { .. }
        | ReplayRefusal::UnknownOperation { .. }
        | ReplayRefusal::WrongReplayTarget { .. }
        | ReplayRefusal::WrongObservedTemporalTarget { .. }
        | ReplayRefusal::WrongObservedTemporalSource
        | ReplayRefusal::WrongModelGraphEntry
        | ReplayRefusal::ModelGraphMismatch { .. }
        | ReplayRefusal::ModelGraphEvidence { .. }
        | ReplayRefusal::WrongModelGraphSource
        | ReplayRefusal::WrongProtocolAnalysisEntry
        | ReplayRefusal::TargetMismatch { .. }
        | ReplayRefusal::MalformedOperationTarget { .. }
        | ReplayRefusal::AmbiguousOperation { .. }
        | ReplayRefusal::FrameIdentity(_)
        | ReplayRefusal::ClauseIdentity(_)
        | ReplayRefusal::UnknownClause { .. }
        | ReplayRefusal::WrongObservation { .. }
        | ReplayRefusal::Admission(_)
        | ReplayRefusal::UnusedObjectEnvironment
        | ReplayRefusal::UnusedProfileSelections { .. }
        | ReplayRefusal::ForeignReference { .. }
        | ReplayRefusal::UnitBound { .. }
        | ReplayRefusal::ObjectEnvironment(_)
        | ReplayRefusal::UnknownParameter(_)
        | ReplayRefusal::DuplicateArgument(_)
        | ReplayRefusal::UnboundParameter(_)
        | ReplayRefusal::Witness { .. }
        | ReplayRefusal::Storage { .. }
        | ReplayRefusal::NotAPredicate { .. }
        | ReplayRefusal::NotAValueFunction { .. }
        | ReplayRefusal::ScalarIdentity(_)
        | ReplayRefusal::ParityBound(_)
        | ReplayRefusal::Supplied(_)
        | ReplayRefusal::UnsupportedHelper(_)
        | ReplayRefusal::Cancelled(_)
        | ReplayRefusal::NativePayload { .. }
        | ReplayRefusal::ModelTrace(_)
        | ReplayRefusal::HybridTrace(_)
        | ReplayRefusal::HybridCertificate(_)
        | ReplayRefusal::UnfairLasso { .. }
        | ReplayRefusal::MissingFairnessPremise { .. }
        | ReplayRefusal::ObservedTemporalMismatch { .. }
        | ReplayRefusal::ObservedTemporalInput { .. }
        | ReplayRefusal::ObservedTemporalRefusal(_)
        | ReplayRefusal::Input(_) => Some(OutcomeStage::S8),
        ReplayRefusal::RuntimeValuePathComparison(_) => Some(OutcomeStage::S8),
        ReplayRefusal::CertificateRetention { .. } => Some(OutcomeStage::S8),
        ReplayRefusal::OutputAdmission(_) | ReplayRefusal::ValueMaterialization(_) => {
            Some(OutcomeStage::S8)
        }
        ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
        | ReplayRefusal::ReplayMaterializationReservationSizeOverflow => Some(OutcomeStage::S8),
    }
}

fn category_str<S: Serializer>(category: &Category, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.serialize_str(category.as_str())
}

/// FR-286-AC-40 (tests): the document holding `diagnostic` validates against
/// `OUTCOME_SCHEMA_1`; returns the diagnostic's wire value.
#[cfg(test)]
pub(crate) fn assert_diagnostic_valid(diagnostic: &OutcomeDiagnostic) -> serde_json::Value {
    let document = OutcomeDocument::new(Operation::Check, None, Category::Refusal)
        .with_diagnostics(vec![diagnostic.clone()]);
    let wire: serde_json::Value =
        serde_json::from_slice(&document.to_bytes().expect("the document serializes"))
            .expect("the document is JSON");
    let schema: serde_json::Value =
        serde_json::from_str(OUTCOME_SCHEMA_1).expect("the schema is JSON");
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("the schema compiles");
    assert!(schema.is_valid(&wire), "{wire}");
    wire["diagnostics"][0].clone()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::OnceLock;

    use filament_semantic_value::selection::DefinitionRef;
    use fsl_foundation::{BackendId, Position, RequestIndex, SourceIdentity};
    use ix_trace_rs::trace;

    use filament_exact::{Cancel, CancelCause, Identifier, ScalarLimits};
    use filament_semantic_value::catalog::{CatalogCode, InternalFault};
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use serde_json::{json, Value};

    use super::*;
    use crate::identity::QualifiedName;
    use crate::SpillStorageFailure;

    /// FR-621-AC-38: an item that names a dependency package resolves its
    /// accounting references in that dependency's graph, not the request's own.
    #[test]
    #[trace("FR-621-AC-38")]
    fn accounting_references_resolve_in_the_named_dependency_graph() {
        use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment};
        use fsl_semantics::check::wire_id::WireGraph;

        let constraint = CheckedNodeId {
            package: "dep".into(),
            path: vec![
                CheckedNodePathSegment::Name("claim".into()),
                CheckedNodePathSegment::Index(0),
            ],
            ordinal: 0,
        };
        let mut accounting = accounting::ItemAccounting::new(
            RequestIndex::new(0),
            accounting::AccountingSettlement::Result,
        )
        .expect("accounting");
        accounting
            .set_constraint(constraint.clone())
            .expect("a result item keeps its constraint");
        let document = |item: Value| {
            let mut document: OutcomeDocumentRead = serde_json::from_value(json!({
                "format": "filament-outcome/1",
                "operation": "analyze",
                "last_stage": null,
                "category": "ok",
                "items": [item],
                "diagnostics": [],
                "artifacts": [],
                "result": null
            }))
            .expect("a shape-only document");
            document.accounting = vec![Some(accounting.clone())];
            document
        };
        let own = WireGraph::new(std::iter::empty()).expect("an empty own graph");
        let held = CheckedNodeId {
            package: "dep".into(),
            path: vec![CheckedNodePathSegment::Name("held".into())],
            ordinal: 0,
        };
        let dependency = WireGraph::new([&held]).expect("a dependency graph");
        let dependencies = BTreeMap::from([("dep".to_owned(), dependency)]);

        document(json!({"request_index": 0, "package": "dep"}))
            .validate_accounting_references(&own, &dependencies)
            .expect("the reference resolves in the named dependency graph");
        let own_scope = document(json!({"request_index": 0}))
            .validate_accounting_references(&own, &dependencies)
            .expect_err("the own graph has no node at the held index");
        assert!(matches!(
            own_scope,
            OutcomeReadError::Schema { ref pointer, .. } if pointer == "/items/0/accounting"
        ));
        let unknown = document(json!({"request_index": 0, "package": "elsewhere"}))
            .validate_accounting_references(&own, &dependencies)
            .expect_err("an unnamed dependency graph is refused");
        assert!(matches!(
            unknown,
            OutcomeReadError::Schema { ref pointer, .. } if pointer == "/items/0/package"
        ));
    }

    #[test]
    #[trace("FR-286-AC-44")]
    fn generate_outcome_writes_typed_items_and_artifacts() {
        let item = GenerateOutcomeItem::new(
            0,
            GenerateTarget::ProofHarness,
            true,
            GenerateItemResult::Generated,
            GenerateItemRecord::Backend {
                backend: "kani".to_owned(),
            },
            Vec::new(),
            vec![GenerateArtifact::new(
                0,
                "proof-harness".to_owned(),
                "Counter::step".to_owned(),
                b"fn harness() {}".to_vec(),
                vec![GenerateSourceMapEntry::new(
                    "test/input/Counter/step".to_owned(),
                    "declaration:0".to_owned(),
                    0,
                    15,
                )],
            )],
        );
        let document = OutcomeDocument::from_generate(vec![item], Vec::new());

        let wire = json_of(&document);
        assert_eq!(wire["operation"], "generate");
        assert_eq!(wire["registry"], json!([]));
        assert_eq!(wire["items"][0]["target"], "proof-harness");
        assert_eq!(
            wire["items"][0]["artifacts"][0]["bytes"],
            "Zm4gaGFybmVzcygpIHt9"
        );
        assert_eq!(wire["artifacts"], json!([]));
        assert_eq!(
            read_outcome_document(&document.to_bytes().expect("encodes"))
                .expect("strict schema reader accepts the writer")
                .operation(),
            Operation::Generate
        );
    }

    #[trace("FR-286-AC-44")]
    #[test]
    fn generate_item_diagnostic_admits_only_the_typed_claim_occurrence_detail() {
        let occurrence = json!({
            "node": "test/package/node/claim",
            "role": "claim",
            "ordinal": 0
        });
        let details = serde_json::Map::from_iter([
            ("request_index".to_owned(), json!(0)),
            ("claim".to_owned(), json!("sq")),
            ("kind".to_owned(), json!("value-validity")),
            ("target".to_owned(), json!("aot-crate")),
            ("locus".to_owned(), json!("/request/items/0/claim")),
            ("claim_occurrence".to_owned(), occurrence.clone()),
        ]);
        let diagnostic = OutcomeDiagnostic::new(
            Some("unsupported-requested-capability"),
            "unsupported_projection",
            None,
            "the requested item is not supported",
        )
        .with_details(Some(details));
        let item = GenerateOutcomeItem::new(
            0,
            GenerateTarget::AotCrate,
            true,
            GenerateItemResult::Unsupported,
            GenerateItemRecord::Disposition {
                diagnostic: diagnostic.clone(),
            },
            vec![diagnostic.clone()],
            Vec::new(),
        );
        let document = OutcomeDocument::from_generate(vec![item], Vec::new());
        let wire = json_of(&document);
        assert_eq!(
            wire["items"][0]["diagnostics"][0]["details"]["claim_occurrence"],
            occurrence
        );

        let mut bad_role = wire.clone();
        bad_role["items"][0]["diagnostics"][0]["details"]["claim_occurrence"]["role"] =
            json!("invented");
        let bad_role_bytes = fsl_foundation::canonical_json::encode(&bad_role)
            .expect("the malformed role remains canonical JSON");
        assert!(matches!(
            read_outcome_document(&bad_role_bytes),
            Err(OutcomeReadError::Schema { .. })
        ));

        let mut extra_detail = wire.clone();
        extra_detail["items"][0]["diagnostics"][0]["details"]["unowned"] = json!(true);
        let extra_detail_bytes = fsl_foundation::canonical_json::encode(&extra_detail)
            .expect("the extra detail remains canonical JSON");
        assert!(matches!(
            read_outcome_document(&extra_detail_bytes),
            Err(OutcomeReadError::Schema { .. })
        ));

        let non_generate = OutcomeDocument::new(Operation::Check, None, Category::Unsupported)
            .with_diagnostics(vec![diagnostic]);
        let non_generate_bytes = non_generate.to_bytes().expect("the document serializes");
        assert!(matches!(
            read_outcome_document(&non_generate_bytes),
            Err(OutcomeReadError::Schema { .. })
        ));
    }

    #[trace("TC-3136", "FR-621-AC-15")]
    #[test]
    fn witness_limit_note_writes_exact_kept_and_found_counts() {
        let probability = filament_exact::Rational::new(
            filament_exact::Integer::one(),
            filament_exact::Integer::one(),
        )
        .expect("nonzero denominator");
        let mut verdict = measured_verdict_for_reader(Decision::Rejected);
        verdict.witnesses = (0..2)
            .map(|trace| statistical::SampledWitness {
                test: 0,
                trace,
                steps: Vec::new(),
                end: None,
                path_probability: probability.clone(),
                value: statistical::WitnessValue::Event(false),
                wire: None,
            })
            .collect();
        verdict.witnesses_found = 5;

        let note = witnesses_beyond_limit(&verdict).expect("three were dropped");
        assert_eq!(
            serde_json::to_value(ItemNote::WitnessesBeyondLimit(note))
                .expect("the note is serializable"),
            json!({"code": "witnesses-beyond-limit",
                "details": {"kept": "2", "found": "5"}})
        );
    }

    #[test]
    #[trace("TC-3244", "FR-127-AC-20")]
    fn fingerprint_collision_cause_reports_its_selected_parameters() {
        let seed = [0xab; 32];
        let cause =
            ReportedInconclusiveCause::Cause(&InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits: 64,
                fingerprint_seed: seed,
                fingerprint_key_inputs: 19,
            });

        let written = serde_json::to_value(ItemCause::inconclusive(&cause))
            .expect("the fingerprint cause serializes");

        assert_eq!(written["kind"], "fingerprint-collision-bound");
        assert_eq!(written["fingerprint_bits"], 64);
        assert_eq!(written["fingerprint_seed"], "ab".repeat(32));
        assert_eq!(written["fingerprint_key_inputs"], 19);
    }

    /// FR-331-AC-77 (TC-3245): spill storage failures settle as failed with
    /// the provider cause's complete, path-free payload.
    #[trace("TC-3245", "FSpec-FR-331-AC-77")]
    #[test]
    fn spill_storage_failure_serializes_the_provider_cause() {
        let mut record = TerminalRecord::spill_storage_failed(
            RequestIndex::new(0),
            BackendId::new("fsl-model-check"),
            SpillStorageFailure {
                store: "frontier",
                operation: "write",
                category: "no-space",
                segment: Some(3),
            },
        );
        let item = OutcomeItem::from_terminal(&mut record);
        let written = serde_json::to_value(item).expect("the failure cause serializes");

        assert_eq!(written["result"], "failed");
        assert_eq!(
            written["cause"],
            json!({
                "type": "spill-storage-failed",
                "store": "frontier",
                "operation": "write",
                "category": "no-space",
                "segment": 3,
            })
        );
        assert!(written.get("basis").is_none());
        assert!(written.get("certificate").is_none());
    }

    fn measured_verdict_for_reader(decision: Decision) -> StatisticalVerdict {
        let ratio = |n: i64, d: i64| {
            filament_exact::Rational::new(
                filament_exact::Integer::from(n),
                filament_exact::Integer::from(d),
            )
            .expect("nonzero denominator")
        };
        let confidence = statistical::Confidence::new(ratio(1, 100), ratio(1, 100), ratio(1, 10))
            .expect("valid confidence");
        let estimate = match decision {
            Decision::Undecided(statistical::UndecidedCause::UndecidedSuccessor) => None,
            Decision::Accepted | Decision::Rejected | Decision::Undecided(_) => Some(ratio(1, 2)),
        };
        let bound = statistical::VerdictBound {
            form: statistical::ClaimForm::Probability,
            comparison: statistical::BoundComparison::GreaterOrEqual,
            threshold: ratio(1, 2),
            level: None,
        };
        StatisticalVerdict {
            decision,
            bound,
            estimate: estimate.clone(),
            interval: None,
            quantile: None,
            basis: statistical::StatisticalBasis {
                method: statistical::StatisticalMethod::Sprt,
                delay_grid_bits: None,
                confidence,
                samples: 1,
                draws: 1,
                tests: 1,
                alpha_per_test: ratio(1, 100),
                beta_per_test: ratio(1, 100),
                coverage: statistical::Coverage::FiniteSample,
            },
            provenance: statistical::StatisticalProvenance {
                seed: 7,
                sampler: DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
                    .expect("sampler"),
                timed_horizon: None,
                delay_grid_bits: None,
                max_sample_steps: None,
                tests: vec![statistical::TestProvenance {
                    index: 0,
                    initial: 0,
                    binding: None,
                    reference: None,
                    binding_wire: None,
                    traces: statistical::TraceRange {
                        first: 0,
                        step: 1,
                        count: 1,
                    },
                }],
            },
            tests: vec![statistical::TestResult {
                index: 0,
                initial: 0,
                binding: None,
                reference: None,
                decision,
                estimate,
                interval: None,
                quantile: None,
                samples: 1,
                draws: 1,
                undefined: None,
            }],
            witnesses: Vec::new(),
            witnesses_found: 0,
        }
    }

    #[trace("TC-627", "FR-192-AC-9")]
    #[test]
    fn fr192_ac9_strict_reader_validates_writer_roundtrip_and_witnessed_wire() {
        let expected = statistical::VerdictBound {
            form: statistical::ClaimForm::Probability,
            comparison: statistical::BoundComparison::GreaterOrEqual,
            threshold: filament_exact::Rational::new(
                filament_exact::Integer::one(),
                filament_exact::Integer::from(2_i64),
            )
            .expect("threshold"),
            level: None,
        };
        let wire_for = |decision| {
            statistical_verdict_wire(&measured_verdict_for_reader(decision))
                .expect("the writer produces an FR-410 verdict")
        };
        for (cause, name) in [
            (
                statistical::UndecidedCause::IndifferenceRegion,
                "indifference-region",
            ),
            (
                statistical::UndecidedCause::UndecidedSuccessor,
                "undecided-successor",
            ),
        ] {
            assert_eq!(cause.name(), name);
            assert_eq!(
                wire_for(Decision::Undecided(cause))["decision"],
                json!({"type": "undecided", "cause": {"type": name}})
            );
        }
        for decision in [
            Decision::Accepted,
            Decision::Rejected,
            Decision::Undecided(statistical::UndecidedCause::IndifferenceRegion),
            Decision::Undecided(statistical::UndecidedCause::UndecidedSuccessor),
        ] {
            let wire = wire_for(decision);
            let read = statistical::read_statistical_verdict(&wire, &expected)
                .expect("the strict reader admits its writer's verdict");
            assert_eq!(read.decision(), decision);
            assert_eq!(
                serde_json::to_value(read.bound()).expect("typed bound serializes"),
                wire["bound"]
            );
        }

        let rejected = wire_for(Decision::Rejected);
        let mut missing = rejected.clone();
        missing
            .as_object_mut()
            .expect("verdict object")
            .remove("bound");
        assert!(matches!(
            statistical::read_statistical_verdict(&missing, &expected),
            Err(statistical::StatisticalVerdictReadError::Bound(
                statistical::StatisticalBoundReadError::Missing
            ))
        ));

        let mut malformed = rejected.clone();
        malformed["bound"]["threshold"]["numerator"] = json!("one");
        assert!(matches!(
            statistical::read_statistical_verdict(&malformed, &expected),
            Err(statistical::StatisticalVerdictReadError::Bound(
                statistical::StatisticalBoundReadError::Malformed
            ))
        ));

        let mut mismatched = rejected.clone();
        mismatched["bound"]["comparison"] = json!("less-or-equal");
        assert!(matches!(
            statistical::read_statistical_verdict(&mismatched, &expected),
            Err(statistical::StatisticalVerdictReadError::Bound(
                statistical::StatisticalBoundReadError::Mismatch
            ))
        ));

        let mut extra_member = rejected.clone();
        extra_member["unexpected"] = json!(true);
        assert!(matches!(
            statistical::read_statistical_verdict(&extra_member, &expected),
            Err(statistical::StatisticalVerdictReadError::Schema { .. })
        ));

        let mut invalid_decision_shape = wire_for(Decision::Accepted);
        invalid_decision_shape
            .as_object_mut()
            .expect("verdict object")
            .remove("estimate");
        assert!(matches!(
            statistical::read_statistical_verdict(&invalid_decision_shape, &expected),
            Err(statistical::StatisticalVerdictReadError::Schema { .. })
        ));

        // A hand-built schema-valid witness is read without losing its full
        // wire value; OutcomeDocumentRead remains the raw payload owner.
        let mut witnessed = rejected;
        witnessed["witnesses"] = json!([{
            "test": 0,
            "trace_index": "0",
            "steps": [],
            "probability": {"numerator": "1", "denominator": "1"},
            "value": {"type": "event", "value": false}
        }]);
        let read = statistical::read_statistical_verdict(&witnessed, &expected)
            .expect("a schema-valid witnessed verdict is admitted");
        assert_eq!(read.decision(), Decision::Rejected);
        assert_eq!(
            witnessed["witnesses"]
                .as_array()
                .expect("witness list")
                .len(),
            1
        );
    }

    /// FR-286-AC-28: each diagnostic constructor attaches the exact catalog hint.
    #[trace("TC-3112", "FR-286-AC-28")]
    #[test]
    fn outcome_diagnostic_construction_looks_up_hints_by_exact_pair() {
        let typed = OutcomeDiagnostic::new(
            Some("type-mismatch"),
            Code::IllTyped.as_str(),
            None,
            "types differ",
        );
        assert_eq!(
            typed.hint,
            hint::hint_for(Code::IllTyped, Some("type-mismatch"), None)
        );

        let io = OutcomeDiagnostic::new(None, Code::IoError.as_str(), None, "cannot read file");
        assert_eq!(io.hint, hint::hint_for(Code::IoError, None, None));

        let generic =
            OutcomeDiagnostic::new(None, Code::InvalidRequest.as_str(), None, "invalid request");
        assert_eq!(generic.hint, None);
    }

    /// FR-120-AC-40 (TC-471): the task-source writer writes a declaration
    /// identity text as its `node` URI, and a name identity as the name unless
    /// the name is spelled like an identity text.
    #[trace("TC-471", "FR-120-AC-40", "FR-237-AC-10", "FSpec-FR-364-AC-23")]
    #[test]
    fn task_source_transition_wire_writes_the_declaration_identity_text() {
        for (identity, written) in [
            (
                r#"{"node":"ix://test/timed/Call/send","package":"test/timed"}"#,
                "ix://test/timed/Call/send",
            ),
            (r#"{"name":"send"}"#, r#"{"name":"send"}"#),
            (r#""tick""#, "tick"),
            (r#""Call::send""#, "Call::send"),
            (r#""{}""#, r#""{}""#),
        ] {
            let transition = filament_semantic_value::model_transition::ModelTransition::new(
                identity.to_owned(),
                None,
                Vec::new(),
                filament_canonical::Limits::new(u64::MAX),
            )
            .expect("valid canonical model transition");

            let wire = task_source_transition_wire(&transition).expect("a spelling");

            assert_eq!(wire["operation"], written, "{identity}");
        }
    }

    /// FR-120-AC-40 (TC-471): source transitions encode every reference's
    /// object identity bytes as FR-181 lowercase hexadecimal.
    #[trace("TC-471", "FR-120-AC-40", "FSpec-FR-181-AC-21")]
    #[test]
    fn task_source_transition_wire_encodes_reference_identity_bytes() {
        let reference = json!({
            "type": "reference",
            "universe": {
                "package": "example/counter-cas",
                "path": ["model", "object_type", "ix://example/counter-cas/Counter"],
                "ordinal": 0,
            },
            "object_type": {
                "owner_effective_type": null,
                "original": {
                    "package": "example/counter-cas",
                    "node": "ix://example/counter-cas/Counter",
                },
            },
            "identity": "c",
        });
        let reference_text = serde_json::to_string(&reference).expect("reference JSON");
        let unicode_reference = json!({"type": "reference",
            "universe": reference["universe"],
            "object_type": reference["object_type"],
            "identity": "é",
        });
        let transition = filament_semantic_value::model_transition::ModelTransition::new(
            r#""inc""#.to_owned(),
            Some(reference_text.clone()),
            vec![
                reference_text,
                serde_json::to_string(&unicode_reference).expect("unicode reference JSON"),
            ],
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("valid canonical model transition");

        let wire = task_source_transition_wire(&transition).expect("a spelling");

        assert_eq!(wire["receiver"]["identity"], "63");
        assert_eq!(wire["arguments"][0]["identity"], "63");
        assert_eq!(wire["arguments"][1]["identity"], "c3a9");
        assert_eq!(
            wire["receiver"]["object_type"],
            json!({
                "owner_effective_type": null,
                "original": {
                    "package": "example/counter-cas",
                    "node": "ix://example/counter-cas/Counter",
                },
            })
        );
    }

    #[trace("FR-237-AC-10")]
    #[test]
    fn task_source_transition_wire_preserves_other_canonical_operation_identities() {
        let transition = filament_semantic_value::model_transition::ModelTransition::new(
            "[]".to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("canonical operation identity");

        let wire = task_source_transition_wire(&transition).expect("canonical operation identity");

        assert_eq!(wire["operation"], "[]");
    }

    #[trace("TC-720", "FR-255-AC-2")]
    #[test]
    fn run_limit_message_omits_stage_limits_while_replay_keeps_it() {
        let run_refusal = RunRefusal::Compile(Box::new(CompileRefusal::Limit(LimitExceeded::new(
            Setting::S1Tokens,
            3,
            4,
        ))));
        let run = OutcomeDocument::from_run_refusal(Operation::Execute, &run_refusal);
        let run_message = run.diagnostics()[0].message();
        assert_eq!(
            run_message,
            "S1 token limit 3 reached (4); raise it with `--limit s1.tokens=<n>`"
        );
        assert!(!run_message.contains("stage_limits"), "{run_message}");

        let replay_refusal = ReplayRefusal::Recompile {
            refusal: Box::new(CompileRefusal::Limit(LimitExceeded::new(
                Setting::S1Tokens,
                3,
                4,
            ))),
            pointer: None,
        };
        let replay = OutcomeDocument::from_replay(&Err(replay_refusal));
        let replay_message = replay.diagnostics()[0].message();
        assert_eq!(
            replay_message,
            "the recompile refused at stage source: S1 token limit 3 reached (4); raise it with \
             `--limit s1.tokens=<n>` or the replay \
             request's `stage_limits` entry `s1.tokens`"
        );
    }

    /// A limit reached while compiling a library keeps the library prefix and
    /// names the replay request's `stage_limits` entry in replay output only.
    #[trace("TC-720", "FR-255-AC-2")]
    #[test]
    fn a_library_limit_names_stage_limits_in_replay_output_only() {
        let library =
            || CompileRefusal::Dependency {
                path: vec![fsl_semantics::library::LibraryName::new("lib/a".to_owned()).unwrap()],
                refusal: crate::spine::NestedRefusal::new(CompileRefusal::Limit(
                    LimitExceeded::new(Setting::S1Tokens, 3, 4),
                )),
            };
        let replay = OutcomeDocument::from_replay(&Err(ReplayRefusal::Recompile {
            refusal: Box::new(library()),
            pointer: None,
        }));
        assert_eq!(
            replay.diagnostics()[0].message(),
            "the recompile refused at stage source: the library lib/a refused: S1 token limit 3 \
             reached (4); raise it with `--limit s1.tokens=<n>` or the replay request's \
             `stage_limits` entry `s1.tokens`"
        );
        assert_eq!(
            library().to_string(),
            "the library lib/a refused: S1 token limit 3 reached (4); raise it with \
             `--limit s1.tokens=<n>`"
        );
    }

    #[trace("FR-1045-AC-6", "FR-100-AC-6")]
    #[test]
    fn post_snapshot_relationship_request_refusal_has_request_path_and_no_result() {
        let refusal = RunRefusal::RelationshipRequest {
            member: "/call/snapshot/relationships/1/relationship".to_owned(),
        };
        let document = OutcomeDocument::from_run_refusal(Operation::Execute, &refusal);
        let wire = json_of(&document);
        assert_eq!(wire["format"], "filament-outcome/1");
        assert_eq!(wire["category"], "refusal");
        assert_eq!(wire.get("result"), Some(&serde_json::Value::Null), "{wire}");
        assert_eq!(wire["diagnostics"][0]["code"], "invalid-request");
        assert_eq!(
            wire["diagnostics"][0]["details"]["path"],
            "/call/snapshot/relationships/1/relationship"
        );
    }

    #[test]
    fn timed_statistical_refusal_carries_typed_state_and_transition() {
        let state = fsl_eval::simulation::StateKey::from_canonical_bytes(b"[0,[]]".to_vec());
        let transition = filament_semantic_value::model_transition::ModelTransition::new(
            r#"{"name":"timeout"}"#.to_owned(),
            None,
            vec![r#"{"type":"integer","value":"1"}"#.to_owned()],
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("canonical transition values");
        let mut item = ItemCause::kind("not-stochastic");
        item.state = Some((&state).into());
        item.identity = Some(CauseTransition::Native(TransitionIdentity::owned(
            transition.clone(),
        )));

        let value = serde_json::to_value(item).expect("wire cause serializes");
        assert_eq!(value["kind"], "not-stochastic");
        assert_eq!(value["state"]["key"], "WzAsW11d");
        assert_eq!(value["identity"]["type"], "transition");
        assert_eq!(value["identity"]["operation"], r#"{"name":"timeout"}"#);
        assert_eq!(value["identity"]["receiver"], serde_json::Value::Null);
        assert_eq!(value["identity"]["arguments"][0]["value"], "1");
    }

    /// FR-120-AC-40 (TC-471): a cause's `identity` and drawn `transition`
    /// write a name identity as the bare name.
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn a_cause_writes_a_name_identity_as_the_name() {
        let transition = filament_semantic_value::model_transition::ModelTransition::new(
            r#""tick""#.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("canonical transition values");
        let mut item = ItemCause::kind("not-markov");
        item.identity = Some(CauseTransition::Native(TransitionIdentity::owned(
            transition.clone(),
        )));
        item.transition = Some(CauseTransition::Native(TransitionIdentity::owned(
            transition.clone(),
        )));

        let value = serde_json::to_value(item).expect("wire cause serializes");
        assert_eq!(value["identity"]["operation"], "tick");
        assert_eq!(value["transition"]["operation"], "tick");
    }

    #[trace("TC-639", "FR-204-AC-2", "FR-204-AC-3", "FR-204-AC-4")]
    #[test]
    fn digital_unsupported_causes_keep_their_detail_on_the_wire() {
        let cases = [
            (
                UnavailabilityCause::StrictClockConstraint {
                    span: fsl_foundation::Span { start: 8, end: 17 },
                },
                "strict-clock-constraint",
                "8..17",
                None,
            ),
            (
                UnavailabilityCause::DelayDistribution {
                    operation: "M::Call::send".to_owned(),
                },
                "delay-distribution",
                "M::Call::send",
                None,
            ),
            (
                UnavailabilityCause::ZeroDelayCycle {
                    states: vec!["product-state-a".to_owned(), "product-state-b".to_owned()],
                },
                "zero-delay-cycle",
                "3",
                Some(vec!["product-state-a", "product-state-b"]),
            ),
        ];

        for (cause, kind, detail, states) in cases {
            let mut record = TerminalRecord::unsupported(
                RequestIndex::new(0),
                BackendId::new("fsl-en-5"),
                cause,
            );
            let wire = serde_json::to_value(OutcomeItem::from_terminal(&mut record))
                .expect("the FR-331 item serializes");
            assert_eq!(wire["cause"]["kind"], kind);
            if kind == "strict-clock-constraint" {
                assert_eq!(wire["cause"]["where"], detail);
            } else if kind == "delay-distribution" {
                assert_eq!(wire["cause"]["operation"], detail);
            } else {
                assert_eq!(wire["cause"]["states"], serde_json::json!(states.unwrap()));
            }
        }

        let mut timed_form = TerminalRecord::unsupported(
            RequestIndex::new(1),
            BackendId::new("fsl-en-5"),
            UnavailabilityCause::TimedFormShape {
                span: fsl_foundation::Span { start: 20, end: 32 },
                claim: None,
                member: None,
            },
        );
        let wire = serde_json::to_value(OutcomeItem::from_terminal(&mut timed_form))
            .expect("the FR-331 item serializes");
        assert_eq!(wire["cause"]["kind"], "timed-form-shape");
        assert_eq!(wire["cause"]["where"], "20..32");
    }

    /// QSL-381: a node id nested 200 deep, past serde_json's 128-level
    /// recursion limit, writes and reads back without a depth cap.
    #[test]
    fn a_wire_node_nested_two_hundred_deep_round_trips() {
        let mut key = NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text("leaf".into())],
            0,
        )
        .expect("a fixture key");
        for ordinal in 1..=200 {
            key = NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Node(key)],
                ordinal,
            )
            .expect("a nested key");
        }
        let text = serde_json::to_string(&WireNode::of(&key)).expect("writes");
        let mut deserializer = serde_json::Deserializer::from_str(&text);
        deserializer.disable_recursion_limit();
        let read = <WireNode as serde::Deserialize>::deserialize(&mut deserializer).expect("reads");
        assert_eq!(read.into_key(), key);
    }
    use crate::proof_result::{IncompleteCause, ProofRefusalCause, UnavailabilityCause};
    use crate::result::{DisagreementCause, EvaluatedValue, InputArmResult, Verdict, WitnessCheck};
    use crate::spine::{
        check, default_accounting, package, parse, run, select, Call, CallLocus, DependencyInput,
        PackageLimits, ParseRequest, SpineLimits,
    };

    const FIXTURE: &str = include_str!("../../tests/fixtures/spine-compile.native");
    const ILL_TYPED: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        type Digit = Int[0, 9];\n\
        function inv using v(x: Digit): Boolean pure { 1 / x > 0 }\n";

    type Checked = Result<Staged<CheckedUnit>, FrontEndFailure>;
    type Packaged = Result<Staged<EmittedUnit>, FrontEndFailure>;

    /// `check`, then `package`, over `text`.
    fn compiled(text: &str) -> (Checked, Option<Packaged>) {
        let source = SourceIdentity::new("agent-ix", "test:outcome");
        let limits = SpineLimits::default();
        let cancel = Cancel::new();
        let request = ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        };
        let parsed = parse(&request, limits.source, &cancel)
            .expect("parses")
            .into_value();
        let models = select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            limits.model,
            &cancel,
        )
        .expect("selects")
        .into_value();
        let checked = check(
            &parsed,
            crate::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                &cancel,
            ),
        );
        let emitted = checked
            .as_ref()
            .ok()
            .map(|staged| package(staged.value(), PackageLimits::default(), &cancel));
        (checked, emitted)
    }

    fn encoded_wire(document: &OutcomeDocument) -> (Vec<u8>, Value) {
        let bytes = document.to_bytes().expect("encodes");
        let wire = serde_json::from_slice(&bytes).expect("is JSON");
        (bytes, wire)
    }

    fn wire_value_of(document: &OutcomeDocument) -> Value {
        encoded_wire(document).1
    }

    fn json_of(document: &OutcomeDocument) -> Value {
        let (bytes, wire) = encoded_wire(document);
        static SCHEMA: OnceLock<jsonschema::JSONSchema> = OnceLock::new();
        let schema = SCHEMA.get_or_init(|| {
            let schema: Value = serde_json::from_str(OUTCOME_SCHEMA_1).expect("the schema is JSON");
            jsonschema::JSONSchema::options()
                .with_draft(jsonschema::Draft::Draft202012)
                .compile(&schema)
                .expect("the schema compiles")
        });
        assert!(schema.is_valid(&wire), "{wire}");
        let decoded = read_outcome_document(&bytes).expect("the full outcome strict-reads");
        assert_eq!(decoded.as_json(), wire);
        wire
    }

    fn assert_outcome_round_trip(document: &OutcomeDocument, expected: Value) {
        let bytes = document.to_bytes().expect("the outcome writes");
        let wire: Value = serde_json::from_slice(&bytes).expect("the outcome is JSON");
        let schema: Value = serde_json::from_str(OUTCOME_SCHEMA_1).expect("the schema is JSON");
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema)
            .expect("the schema compiles");
        assert!(schema.is_valid(&wire), "{wire}");
        assert_eq!(wire, expected);
        let decoded = read_outcome_document(&bytes).expect("the complete document strict-reads");
        assert_eq!(decoded.as_json(), expected);
    }

    #[trace("TC-770", "FR-286-AC-1", "FR-621-AC-1", "FR-267-AC-33")]
    #[test]
    fn filament_outcome_imported_diagnostic_locus_validates_against_published_schema() {
        let mut expected = OutcomeDocument::new(
            Operation::Analyze,
            Some(OutcomeStage::S2),
            Category::Refusal,
        )
        .with_diagnostics(vec![OutcomeDiagnostic::new(
            Some("unbounded-parameter-origin"),
            "unsupported-feature",
            Some(OutcomeLocus::ImportedLocated {
                file: "lib/source.fsl".to_owned(),
                source_identity: "pkg:lib/source.fsl".to_owned(),
                span: fsl_foundation::SourceCoordinates {
                    start: fsl_foundation::SourcePoint {
                        line: std::num::NonZeroU64::new(7).expect("nonzero line"),
                        column: std::num::NonZeroU64::new(3).expect("nonzero column"),
                    },
                    end: fsl_foundation::SourcePoint {
                        line: std::num::NonZeroU64::new(7).expect("nonzero line"),
                        column: std::num::NonZeroU64::new(19).expect("nonzero column"),
                    },
                },
            }),
            "the imported declaration cannot be analyzed",
        )]);
        expected.empty_lifecycle_members = true;
        let bytes = expected.to_bytes().expect("the outcome writes");
        let wire: Value = serde_json::from_slice(&bytes).expect("the outcome is JSON");
        let schema: Value = serde_json::from_str(OUTCOME_SCHEMA_1).expect("the schema is JSON");
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema)
            .expect("the schema compiles");
        assert!(schema.is_valid(&wire), "{wire}");
        assert_eq!(
            wire["diagnostics"][0]["locus"],
            json!({
                "kind": "located",
                "file": "lib/source.fsl",
                "sourceIdentity": "pkg:lib/source.fsl",
                "span": {
                    "start": {"line": 7, "column": 3},
                    "end": {"line": 7, "column": 19}
                }
            })
        );
        assert_eq!(wire["items"], json!([]));
        assert_eq!(wire["artifacts"], json!([]));
        assert_eq!(wire["result"], Value::Null);
        assert_eq!(wire["registry"], json!([]));
        assert_eq!(
            wire["aggregate"],
            json!({"status": "incomplete", "gaps": []})
        );

        let decoded = read_outcome_document(&bytes).expect("the full outcome is strict-read");
        assert_eq!(decoded.format(), OUTCOME_FORMAT);
        assert_eq!(decoded.operation(), Operation::Analyze);
        assert_eq!(decoded.last_stage(), Some(OutcomeStage::S2));
        assert_eq!(decoded.category(), "refusal");
        assert!(decoded.items().is_empty());
        assert_eq!(
            decoded.diagnostics(),
            wire["diagnostics"].as_array().unwrap()
        );
        assert!(decoded.artifacts().is_empty());
        assert!(decoded.result().is_none());
        assert_eq!(decoded.registry(), Some(&[][..]));
        assert_eq!(decoded.aggregate(), Some(&wire["aggregate"]));
        assert_eq!(decoded.as_json(), wire);

        let mut unknown_member = wire;
        unknown_member["unrecognized"] = json!(true);
        let malformed = fsl_foundation::canonical_json::encode(&unknown_member)
            .expect("the malformed document is canonical JSON");
        assert!(matches!(
            read_outcome_document(&malformed),
            Err(OutcomeReadError::Schema { .. })
        ));
    }

    #[trace("TC-770", "FR-286-AC-5", "FR-100-AC-1")]
    #[test]
    fn filament_outcome_execute_completed_round_trips() {
        let mut outcome = run_source(FIXTURE, "seven", &Cancel::new());
        let document = OutcomeDocument::from_run(&mut outcome, None)
            .expect("non-semantic call outcome serializes");
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": "S6a",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "completed", "value": {"integer": "7"}}
            }),
        );
    }

    #[trace("TC-770", "FR-286-AC-5", "FR-100-AC-6", "FR-255-AC-7")]
    #[test]
    fn filament_outcome_execute_incomplete_limit_round_trips() {
        let call = Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: "seven".to_owned(),
            arguments: Vec::new(),
            accounting: default_accounting(0),
            supplied: Default::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
        };
        let mut outcome = run(crate::RunRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("agent-ix", "test:outcome"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: FIXTURE.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .expect("the bounded call returns an incomplete outcome");
        let document = OutcomeDocument::from_call(&mut outcome, None)
            .expect("non-semantic call outcome serializes");
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": "S6a",
                "category": "incomplete",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "incomplete", "limit": {
                    "kind": "work_units",
                    "bound": "0",
                    "counter": "1",
                    "field": "work_units",
                    "setting": "accounting.work_units"
                }}
            }),
        );
    }

    /// FSpec FR-145-AC-15 and FR-331-AC-87: semantic incompleteness keeps
    /// its typed source path and unavailable occurrence index on the wire.
    #[trace("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    #[test]
    fn filament_outcome_execute_semantic_incomplete_keeps_typed_path() {
        use filament_semantic_value::incomplete::UnavailableObservation;
        use filament_semantic_value::value_path::{
            InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath,
            ValuePathStep, ValuePathSubject,
        };

        let observation = |identity: &str| ObservationIdentity {
            authority: "test".to_owned(),
            identity: identity.to_owned(),
        };
        let path = RuntimeValuePath {
            observation: observation("request"),
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Observation(observation("invocation")),
                binding: InvocationBinding::Parameter("argument".to_owned()),
            },
            steps: vec![
                ValuePathStep::Member("settings".to_owned()),
                ValuePathStep::MapKey(filament_exact::Value::Boolean(true)),
                ValuePathStep::Reference(filament_exact::ObjectReference::new(
                    crate::fixture_universe(1),
                    crate::fixture_effective(2),
                    filament_exact::ObjectId::new("r1").unwrap(),
                )),
            ],
        };
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 256,
                output_bytes: 32_768,
            },
        );
        let cause = UnavailableObservation::new(3)
            .attach_value_path(path, 2, &mut |request| owner.admit_value_funding(request))
            .expect("the source index is funded and appended to the typed prefix");
        let cause = fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(cause.index()),
            value_path: None,
            source: Some(Box::new(cause)),
        };
        let document =
            OutcomeDocument::from_call(&mut CallOutcome::FamilyIncomplete(cause), Some(&mut owner))
                .expect("the semantic incomplete cause serializes");
        let wire = wire_value_of(&document);

        assert_eq!(wire["result"]["kind"], "incomplete");
        assert_eq!(wire["result"]["code"], "unavailable_observation");
        assert_eq!(wire["result"]["cause"], "missing-required-valuation");
        assert_eq!(wire["result"]["occurrence_index"], 3);
        assert_eq!(
            wire["result"]["value_path"]["root"]["observation"]["identity"],
            "request"
        );
        assert_eq!(
            wire["result"]["value_path"]["root"]["subject"]["tag"],
            "invocation"
        );
        assert_eq!(
            wire["result"]["value_path"]["root"]["subject"]["binding"],
            "parameter"
        );
        assert_eq!(
            wire["result"]["value_path"]["root"]["observation"]["authority"],
            "test"
        );
        assert_eq!(
            wire["result"]["value_path"]["steps"],
            json!([
                {"tag": "member", "name": "settings"},
                {"tag": "map_key", "key": {"kind": "boolean", "value": true}},
                {"tag": "reference", "object": {"universe": crate::id_text::universe_text(&crate::fixture_universe(1)).unwrap(), "type": crate::id_text::effective_text(&crate::fixture_effective(2)).unwrap(), "object_identity": "r1"}},
                {"tag": "index", "index": 2}
            ])
        );
        assert_eq!(
            wire["result"]["value_path"]["steps"][2]["object"]["object_identity"],
            "r1"
        );
    }

    /// FSpec-FR-331-AC-87: owned and retained shared incomplete records keep
    /// one wire spelling, and the request owner refuses output before emit.
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    #[test]
    fn funded_terminal_projection_preserves_shared_wire_and_refusal_boundary() {
        use std::sync::Arc;

        let make = || IncompleteCause::TimedOut;
        let owned =
            TerminalRecord::from_value(RequestIndex::new(0), TerminalValue::Incomplete(make()));
        let shared = TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::IncompleteShared(Arc::new(make())),
        );
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 16,
                output_bytes: 4096,
            },
        );
        let owned_wire = OutcomeItem::wire_from_terminal_using(&owned, &mut owner)
            .expect("funded owned terminal projection");
        let shared_wire = OutcomeItem::wire_from_terminal_using(&shared, &mut owner)
            .expect("funded shared terminal projection");
        assert_eq!(owned_wire, shared_wire);
        assert!(owner.output_bytes() > 0);

        let mut refusing = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 16,
                output_bytes: 0,
            },
        );
        assert!(matches!(
            OutcomeItem::wire_from_terminal_using(&owned, &mut refusing),
            Err(crate::CauseCodecError::OutputAdmission(
                fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { consumed: 0, .. }
            ))
        ));
        assert_eq!(refusing.output_bytes(), 0);
    }

    #[trace("TC-770", "FR-286-AC-5", "FR-100-AC-10")]
    #[test]
    fn filament_outcome_execute_undefined_round_trips() {
        let document = OutcomeDocument::from_call(
            &mut CallOutcome::Undefined {
                reason: "sum-out-of-domain",
                location: None,
            },
            None,
        )
        .expect("non-semantic call outcome serializes");
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": "S6a",
                "category": "undefined",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "undefined", "reason": "sum-out-of-domain"}
            }),
        );
    }

    #[trace("TC-770", "FR-286-AC-6", "FR-1045-AC-5")]
    #[test]
    fn filament_outcome_execute_incomplete_reasons_round_trips() {
        let reasons = vec![json!({
            "code": "missing-relationship",
            "fields": {"required": "{\"declarationIdentity\":\"ix://test/R\"}"}
        })];
        let document = OutcomeDocument::from_call(
            &mut CallOutcome::RelationshipIncomplete(reasons.clone()),
            None,
        )
        .expect("non-semantic call outcome serializes");
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": null,
                "category": "incomplete",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "incomplete", "reasons": reasons}
            }),
        );
    }

    #[trace("TC-770", "FR-286-AC-6", "FR-1045-AC-5")]
    #[test]
    fn filament_outcome_execute_incomplete_named_limit_round_trips() {
        let document =
            OutcomeDocument::from_call(&mut CallOutcome::RelationshipLimit("max_records"), None)
                .expect("non-semantic call outcome serializes");
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": null,
                "category": "incomplete",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "incomplete", "limit": "max_records"}
            }),
        );
    }

    #[trace("TC-770", "FR-663-AC-1", "FR-663-AC-2")]
    #[test]
    fn filament_outcome_parsed_round_trips() {
        let source = SourceIdentity::new("agent-ix", "test:outcome");
        let limits = SpineLimits::default();
        let request = ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: FIXTURE.as_bytes(),
        };
        let result = parse(&request, limits.source, &Cancel::new());
        let staged = result.as_ref().expect("the fixture parses");
        let source_ref = staged.value().source().reference();
        let parsed = crate::spine::ParseReport {
            source: source_ref.clone(),
            path: staged.value().source().path().to_owned(),
            bytes: staged.value().source().text().len(),
            limits: staged.value().syntax().effective_limits(),
            tokens: staged.value().syntax().cst().tokens().len(),
            nodes: staged.value().syntax().cst().nodes().len(),
            work_units: staged.work().s1,
        };
        let document = OutcomeDocument::from_parse(&result);
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "parse",
                "last_stage": "S2",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {
                    "kind": "parsed",
                    "source": source_ref,
                    "path": "unit.native",
                    "bytes": FIXTURE.len().to_string(),
                    "usage": [
                        {"setting": "s1.input_bytes", "bound": parsed.limits.source_bytes.to_string(), "used": parsed.bytes.to_string()},
                        {"setting": "s1.tokens", "bound": parsed.limits.tokens.to_string(), "used": parsed.tokens.to_string()},
                        {"setting": "s1.nodes", "bound": parsed.limits.nodes.to_string(), "used": parsed.nodes.to_string()},
                        {"setting": "s1.work_units", "bound": parsed.limits.work_units.to_string(), "used": parsed.work_units.to_string()}
                    ]
                }
            }),
        );
    }

    #[trace("TC-2178", "FR-286-AC-16")]
    #[test]
    fn filament_outcome_formatted_round_trips() {
        let text = "module Formatted\n".to_owned();
        let formatted: Result<Staged<String>, FormatRefusal> = Ok(Staged::new(text.clone()));
        let document = OutcomeDocument::from_format(&formatted);
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "format",
                "last_stage": "S2",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "formatted", "text": text}
            }),
        );
    }

    #[trace("TC-2994", "FR-286-AC-22")]
    #[test]
    fn filament_outcome_exported_round_trips() {
        let export = json!({"format": "filament-export/1", "items": [{"name": "counter"}]});
        let document =
            OutcomeDocument::new(Operation::Export, Some(OutcomeStage::S4), Category::Success)
                .with_export(export.clone());
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "export",
                "last_stage": "S4",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "exported", "export": export}
            }),
        );
    }

    #[trace("TC-3203", "FR-286-AC-39")]
    #[test]
    fn filament_outcome_packaged_round_trips() {
        let document = OutcomeDocument::new(
            Operation::Package,
            Some(OutcomeStage::S4),
            Category::Success,
        )
        .with_packaged(17, Some("out/package.json".to_owned()), None);
        assert_outcome_round_trip(
            &document,
            json!({
                "format": "filament-outcome/1",
                "operation": "package",
                "last_stage": "S4",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "packaged", "package": {
                    "bytes": 17,
                    "output": "out/package.json",
                    "handoff": null
                }}
            }),
        );
    }

    fn text_of(document: &OutcomeDocument) -> String {
        String::from_utf8(document.to_bytes().expect("encodes")).expect("is UTF-8")
    }

    fn clause_document(disposition: ClauseDisposition) -> Value {
        let report = ClauseRunReport {
            binding: None,
            disposition,
            usage: Default::default(),
            basis: crate::proof_result::SettlementBasis::Unavailable,
            witness: None,
            state_clause_counterexample: None,
            frame_field_values: None,
            consequent_source_events: Default::default(),
            ledger: None,
            finite_window: None,
            counterexample: None,
            decisive: None,
            authenticated_temporal_selection: None,
            refused_at: None,
        };
        let document =
            OutcomeDocument::from_clause_runs(Some(OutcomeStage::S6c), [("claim", &report)])
                .expect("refusal and undefined dispositions settle as items");
        json_of(&document)
    }

    /// FR-867-AC-3: an undefined function claim carries its retained
    /// expression location in `where` and its evaluator reason in `cause`.
    #[trace("TC-2951", "FR-867-AC-3", "FR-286-AC-13")]
    #[test]
    fn undefined_claim_item_serializes_location_and_cause() {
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};

        let location = ExpressionLocation::root(ExpressionOwner::Body {
            function: "claim".to_owned(),
            index: 0,
        });
        let document = clause_document(ClauseDisposition::Evaluate(CallOutcome::Undefined {
            reason: "division-by-zero",
            location: Some(location),
        }));
        assert_eq!(
            document["items"][0]["cause"],
            json!({
                "kind": "undefined-evaluation",
                "where": {
                    "declaration": {"kind": "body", "function": "claim", "index": 0},
                    "path": [],
                },
                "cause": "division-by-zero",
            })
        );
    }

    /// FR-867-AC-4: an integer function claim emits its type-mismatch detail.
    #[trace("TC-2951", "FR-867-AC-4", "FR-286-AC-13")]
    #[test]
    fn integer_claim_item_serializes_diagnostic_detail() {
        let document = clause_document(ClauseDisposition::NotAPredicate {
            name: "integerClaim".to_owned(),
            actual: "Integer".to_owned(),
            result_type_locus: None,
        });
        assert_eq!(
            document["items"][0]["cause"],
            json!({"kind": "type-mismatch", "code": "ill_typed"})
        );
        assert_eq!(
            document["items"][0]["diagnostic"],
            json!({
                "code": "ill_typed",
                "cause": "type-mismatch",
                "detail": {
                    "function": "integerClaim",
                    "expected": "Boolean",
                    "actual": "Integer",
                },
            })
        );
    }

    /// FR-867-AC-4: a bounded integer function claim preserves its declared
    /// result type in its detail.
    #[trace("TC-2951", "FR-867-AC-4", "FR-286-AC-13")]
    #[test]
    fn bounded_claim_item_serializes_diagnostic_detail() {
        let document = clause_document(ClauseDisposition::NotAPredicate {
            name: "boundedClaim".to_owned(),
            actual: "Int[0, 3]".to_owned(),
            result_type_locus: None,
        });
        assert_eq!(
            document["items"][0]["cause"],
            json!({"kind": "type-mismatch", "code": "ill_typed"})
        );
        assert_eq!(
            document["items"][0]["diagnostic"]["detail"]["actual"],
            "Int[0, 3]"
        );
    }

    /// FR-867-AC-4: an unknown function claim emits missing-name detail.
    #[trace("TC-2951", "FR-867-AC-4", "FR-286-AC-13")]
    #[test]
    fn unknown_claim_item_serializes_diagnostic_detail() {
        let document = clause_document(ClauseDisposition::MissingName {
            name: "missingClaim".to_owned(),
        });
        assert_eq!(
            document["items"][0]["cause"],
            json!({"kind": "missing-name", "code": "missing_declaration"})
        );
        assert_eq!(
            document["items"][0]["diagnostic"],
            json!({
                "code": "missing_declaration",
                "cause": "missing-name",
                "detail": {"name": "missingClaim"},
            })
        );
    }

    /// FR-520-AC-15: item diagnostics retain the canonical Document locus
    /// while the terminal record keeps its own typed refusal.
    #[trace("FSpec-FR-520-AC-15", "FSpec-FR-331-AC-74")]
    #[test]
    fn item_diagnostics_accept_canonical_document_loci() {
        let mut terminal = TerminalRecord::declined_with(
            RequestIndex::new(0),
            BackendId::new("fsl-analyze"),
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
        );
        let document = OutcomeDocument::new(Operation::Analyze, None, Category::Refusal)
            .with_items(vec![OutcomeItem::from_terminal(&mut terminal)
                .with_outcome_diagnostics(vec![OutcomeDiagnostic::new(
                    Some("invalid-value"),
                    "invalid_runtime_input",
                    Some(OutcomeLocus::Document {
                        document: Some(
                            fsl_foundation::source::provenance::RawSourceRef::new(
                                "test",
                                "population",
                            )
                            .expect("valid source identity"),
                        ),
                        path: None,
                        pointer: "/traces/0/states/0/record/fields/value".to_owned(),
                        object: None,
                        member: Some("value".to_owned()),
                    }),
                    "admission refused: invalid_runtime_input/invalid-value",
                )])])
            .with_empty_analyze_members();
        let bytes = document.to_bytes().expect("outcome writes");
        // The analyze item writer owns `record` and the shared accounting
        // owner builds its accounting; add both as the real item carries them.
        let mut wire: Value = serde_json::from_slice(&bytes).expect("outcome is JSON");
        wire["items"][0]["record"] = json!({"settled_by": if terminal.settled_by_disposition() { "disposition" } else { "result" }});
        wire["items"][0]["accounting"] = serde_json::to_value(
            accounting::ItemAccounting::from_terminal(&terminal).expect("terminal accounting"),
        )
        .expect("accounting writes");
        let bytes = serde_json::to_vec(&wire).expect("outcome encodes");
        let read = read_outcome_document(&bytes).expect("schema accepts the item diagnostic");
        assert_eq!(
            read.items()[0]["diagnostics"].as_array().map(Vec::len),
            Some(1)
        );
        assert_eq!(
            read.items()[0]["diagnostics"][0]["locus"]["document"]["identity"],
            "population"
        );
        assert_eq!(
            read.items()[0]["diagnostics"][0]["locus"]["pointer"],
            "/traces/0/states/0/record/fields/value"
        );
    }

    /// FR-621-AC-18 / FSpec FR-520-AC-15: an analyze item diagnostic with code
    /// `invalid_result` keeps its separate `{code, cause, reason}` spelling
    /// under the published schema; the same shape with an extra member, a
    /// wrong cause, an unknown or missing reason is refused, and a general
    /// diagnostic still validates beside it.
    #[trace("FR-621-AC-18", "FSpec-FR-520-AC-15")]
    #[test]
    fn invalid_result_item_diagnostic_keeps_its_code_cause_reason_shape() {
        let mut terminal = TerminalRecord::declined_with(
            RequestIndex::new(0),
            BackendId::new("fsl-analyze"),
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
        );
        let document = OutcomeDocument::new(Operation::Analyze, None, Category::Refusal)
            .with_items(vec![OutcomeItem::from_terminal(&mut terminal)])
            .with_empty_analyze_members();
        let mut base: Value = serde_json::from_slice(&document.to_bytes().expect("outcome writes"))
            .expect("outcome is JSON");
        base["items"][0]["record"] = json!({"settled_by": "disposition"});
        base["items"][0]["accounting"] = serde_json::to_value(
            accounting::ItemAccounting::from_terminal(&terminal).expect("terminal accounting"),
        )
        .expect("accounting writes");

        let schema: Value = serde_json::from_str(OUTCOME_SCHEMA_1).expect("the schema is JSON");
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema)
            .expect("the schema compiles");
        let valid_with = |diagnostics: Value| {
            let mut wire = base.clone();
            wire["items"][0]["diagnostics"] = diagnostics;
            schema.is_valid(&wire)
        };

        let reason = "package-graph-unreadable";
        assert!(valid_with(json!([
            {"code": "invalid_result", "cause": "invalid-value", "reason": reason}
        ])));
        assert!(valid_with(json!([{
            "code": "invalid_runtime_input",
            "cause": "invalid-value",
            "details": null,
            "locus": null,
            "message": "admission refused",
        }])));
        for refused in [
            json!([]),
            json!([{"code": "invalid_result", "cause": "invalid-value", "reason": reason,
                    "message": "extra"}]),
            json!([{"code": "invalid_result", "cause": "missing-name", "reason": reason}]),
            json!([{"code": "invalid_result", "cause": "invalid-value", "reason": "invented"}]),
            json!([{"code": "invalid_result", "cause": "invalid-value"}]),
        ] {
            assert!(!valid_with(refused.clone()), "{refused}");
        }
    }

    fn record(index: usize, value: TerminalValue) -> OutcomeItem {
        OutcomeItem::from_terminal(&mut TerminalRecord::from_value(
            RequestIndex::new(index),
            value,
        ))
    }

    /// This fixture funds one retained point; request-owner reuse is exercised
    /// by shared_certificate_locus_admits_once_and_returns_original_on_denial.
    fn retained_locus(at: CertificateLocus) -> crate::proof_result::SharedCertificateLocus {
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1,
                output_bytes: u64::try_from(
                    crate::proof_result::SharedCertificateLocus::retained_bytes(),
                )
                .expect("one retained point fits the fixture budget"),
            },
        );
        crate::proof_result::SharedCertificateLocus::try_new(at, &mut owner)
            .expect("the fixture funds its original locus")
    }

    /// FR-628-AC-4: a claim-level state-graph record preserves its selected
    /// binding even when it has no evidence to carry that binding.
    #[trace("FR-621-AC-24", "FR-628-AC-4")]
    #[test]
    fn state_graph_item_writes_selected_instance_without_evidence() {
        let item = record(
            0,
            TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 1 }),
        )
        .with_state_graph_instance(Some(
            StateGraphInstance::new(
                Some("c"),
                Some(&filament_exact::ObjectReference::new(
                    crate::fixture_universe(1),
                    crate::fixture_effective(2),
                    filament_exact::ObjectId::new("a").expect("a key"),
                )),
            )
            .expect("the reference spells"),
        ));

        assert_eq!(
            serde_json::to_value(item).expect("serializes"),
            json!({
                "request_index": 0,
                "record": {"settled_by": "result"},
                "accounting": {"request_index": 0, "settled_by": "result"},
                "result": "inconclusive",
                "cause": {"kind": "bound-reached", "depth": 1},
                "instance": {"type": "instance", "parameter": "c", "key": {
                    "type": "reference",
                    "universe": {"package": "fixture", "path": ["1"], "ordinal": 0},
                    "object_type": {
                        "owner_effective_type": null,
                        "original": {"package": "fixture", "node": "node2"}
                    },
                    "identity": "61"
                }},
                "category": "inconclusive",
            })
        );

        let proved = record(
            0,
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            },
        )
        .with_state_graph_instance(None);
        assert!(!serde_json::to_value(proved)
            .expect("serializes")
            .as_object()
            .expect("item is an object")
            .contains_key("instance"));
    }

    /// FR-990 writes the structured result members on the settled item while
    /// retaining its terminal label and category.
    #[trace("TC-2800", "FR-990-AC-1")]
    #[test]
    fn protocol_conformance_members_serialize_at_item_level() {
        let item =
            record(0, TerminalValue::Tested).with_protocol_conformance(ProtocolConformanceOutput {
                obligations: vec![ConformanceObligationOutput {
                    attempt_outcomes: None,
                    obligation: json!({"kind": "closure"}),
                    verdict: "satisfied".to_owned(),
                    cause: None,
                    basis: "explored".to_owned(),
                    witness: None,
                    violations: Vec::new(),
                    awaiting: Vec::new(),
                }],
                closure: ConformanceClosureOutput {
                    state: "closed".to_owned(),
                    premises: vec![json!({"kind": "execution", "identity": "w-1"})],
                    producer: "engine".to_owned(),
                },
                instance_recovery: None,
                global: Some(ConformanceGlobalOutput {
                    label: "proved".to_owned(),
                    basis: "closed-scope".to_owned(),
                    complete: true,
                    cause: None,
                }),
                max_messages: None,
                projections: Some(vec![ConformanceProjectionOutput {
                    role: "Buyer".to_owned(),
                    label: "proved".to_owned(),
                    counterexample: None,
                }]),
                recording: None,
                replay: Some(ConformanceReplayOutput { reproduced: true }),
                prefixes: None,
            });
        let wire = serde_json::to_value(item).expect("serializes");
        assert_eq!(wire["result"], "tested");
        assert_eq!(wire["obligations"][0]["verdict"], "satisfied");
        assert!(wire["obligations"][0].get("violations").is_none());
        assert!(wire["obligations"][0].get("awaiting").is_none());
        assert_eq!(wire["closure"]["state"], "closed");
        assert_eq!(wire["global"]["complete"], true);
        assert_eq!(wire["projections"][0]["role"], "Buyer");
        assert_eq!(wire["replay"]["reproduced"], true);
    }

    #[trace("FR-990-AC-15")]
    #[test]
    fn conformance_compensation_members_preserve_order_and_omit_empty_sets() {
        let mut obligation = ConformanceObligationOutput {
            attempt_outcomes: None,
            obligation: json!({"kind": "compensation"}),
            verdict: "violated".to_owned(),
            cause: None,
            basis: "observed".to_owned(),
            witness: Some(json!([2, 4])),
            violations: vec![
                "compensation-before-forward-effect".to_owned(),
                "retry-bound-exceeded".to_owned(),
            ],
            awaiting: Vec::new(),
        };
        let wire = serde_json::to_value(&obligation).expect("serializes");
        assert_eq!(
            wire["violations"],
            json!(["compensation-before-forward-effect", "retry-bound-exceeded"])
        );
        assert!(wire.get("awaiting").is_none());
        assert_eq!(wire["witness"], json!([2, 4]));

        obligation.verdict = "pending".to_owned();
        obligation.violations.clear();
        obligation.awaiting = vec!["registration".to_owned(), "forward-effect".to_owned()];
        let wire = serde_json::to_value(&obligation).expect("serializes");
        assert_eq!(wire["awaiting"], json!(["registration", "forward-effect"]));
        assert!(wire.get("violations").is_none());
        assert_eq!(wire["witness"], json!([2, 4]));
    }

    /// FR-286-AC-1: `check` over the spine fixture is one whole document, at
    /// S4 with no diagnostics; the package identity is `package`'s.
    #[trace("TC-770", "FR-286-AC-1")]
    #[test]
    fn check_and_package_documents_over_the_fixture() {
        let (checked, emitted) = compiled(FIXTURE);
        assert_eq!(
            json_of(&OutcomeDocument::from_check(&checked)),
            json!({
                "format": "filament-outcome/1",
                "operation": "check",
                "last_stage": "S4",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": null,
            })
        );
        let emitted = emitted.expect("the fixture checks");
        assert_eq!(
            json_of(&OutcomeDocument::from_package(&emitted)),
            json!({
                "format": "filament-outcome/1",
                "operation": "package",
                "last_stage": "S4",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": null,
            })
        );
    }

    /// FR-286-AC-2: the `check` outcome of the `inv` source refuses with one
    /// diagnostic equal to the refusal's code, cause, locus and message. The
    /// integer `/` in a body that expects no rational refuses `type-mismatch`
    /// (FR-495-AC-9), and that pair has a catalog hint (FR-286 "Fix hints").
    #[trace("TC-770", "FR-286-AC-2")]
    #[test]
    fn check_refusal_document_carries_the_refusals_diagnostic() {
        let (result, _) = compiled(ILL_TYPED);
        let Err(StageFailure::Refused(refusal)) = &result else {
            panic!("expected a refusal");
        };
        let region = refusal.region().expect("the refusal is located");
        let document = json_of(&OutcomeDocument::from_check(&result));
        assert_eq!(
            document,
            json!({
                "format": "filament-outcome/1",
                "operation": "check",
                "last_stage": "S3",
                "category": "refusal",
                "items": [],
                "diagnostics": [{
                    "cause": "type-mismatch",
                    "code": "ill_typed",
                    "details": null,
                    "hint": hint::hint_for(Code::IllTyped, Some("type-mismatch"), None),
                    "locus": {
                        "kind": "region",
                        "source": serde_json::to_value(region.source()).expect("a source ref"),
                        "start": region.start(),
                        "end": region.end(),
                    },
                    "message": refusal.to_string(),
                }],
                "artifacts": [],
                "result": null,
            })
        );
    }

    /// FR-286-AC-3: three items serialize in request order with their
    /// records and categories, to exactly these bytes, twice over.
    #[trace("TC-770", "FR-286-AC-3")]
    #[test]
    fn analyze_items_keep_request_order_and_bytes_are_stable() {
        let document = OutcomeDocument::settled(
            Operation::Analyze,
            Some(OutcomeStage::S6c),
            vec![
                record(
                    0,
                    TerminalValue::Unsupported(UnavailabilityCause::SolverAbsent),
                ),
                record(
                    1,
                    TerminalValue::Proved {
                        basis: ProofBasis::Checks { success_checks: 3 },
                        certification: Certification::Certified,
                    },
                ),
                record(2, TerminalValue::Refuted),
            ],
        );
        // FR-286 "Canonical encoding and key order": RFC 8785, members sorted
        // by UTF-16 code units at every depth, independent of the order the
        // document serializes them in and of `serde_json`'s `preserve_order`.
        let expected = concat!(
            r#"{"artifacts":[],"category":"unsupported","diagnostics":[],"#,
            r#""format":"filament-outcome/1","items":["#,
            r#"{"accounting":{"request_index":0,"settled_by":"result"},"category":"unsupported","cause":{"kind":"solver-absent"},"record":{"settled_by":"result"},"request_index":0,"result":"unsupported"},"#,
            r#"{"accounting":{"request_index":1,"settled_by":"result"},"basis":{"checks":3,"type":"bounded-proof"},"category":"success","cause":null,"certification":"certified","record":{"settled_by":"result"},"request_index":1,"result":"proved"},"#,
            r#"{"accounting":{"request_index":2,"settled_by":"result"},"category":"violation","cause":null,"record":{"settled_by":"result"},"request_index":2,"result":"refuted"}"#,
            r#"],"last_stage":"S6c","operation":"analyze","result":null}"#
        );
        assert_eq!(text_of(&document), expected);
        assert_eq!(document.to_bytes().unwrap(), document.to_bytes().unwrap());
        let (refused, _) = compiled(ILL_TYPED);
        assert_eq!(
            OutcomeDocument::from_check(&refused).to_bytes().unwrap(),
            OutcomeDocument::from_check(&refused).to_bytes().unwrap()
        );
    }

    /// FSpec FR-331-AC-8: a proof with no SUCCESS check is `inconclusive`
    /// with its vacuity cause, never `proved`.
    #[trace("TC-770", "FR-286-AC-3")]
    #[test]
    fn a_vacuous_proof_is_inconclusive_never_proved() {
        let item = serde_json::to_value(record(
            4,
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                certification: Certification::Certified,
            },
        ))
        .expect("serializes");
        assert_eq!(
            item,
            json!({
                "request_index": 4,
                "record": {"settled_by": "result"},
                "accounting": {"request_index": 4, "settled_by": "result"},
                "result": "inconclusive",
                "cause": {"kind": "kani-vacuous-proof"},
                "category": "inconclusive",
            })
        );
    }

    /// FSpec FR-483: ValueValidity's no-assignment outcome is an
    /// `Inconclusive` terminal result carrying the same wire cause as a
    /// zero-check Kani proof, while remaining distinct in the typed record.
    #[trace("FSpec-TC-972", "FSpec-FR-483-AC-2")]
    #[test]
    fn value_validity_vacuity_is_an_inconclusive_terminal_value() {
        let value = TerminalValue::Inconclusive(InconclusiveCause::KaniVacuousProof);
        let item = serde_json::to_value(record(5, value)).expect("serializes");
        assert_eq!(
            item,
            json!({
                "request_index": 5,
                "record": {"settled_by": "result"},
                "accounting": {"request_index": 5, "settled_by": "result"},
                "result": "inconclusive",
                "cause": {"kind": "kani-vacuous-proof"},
                "category": "inconclusive",
            })
        );
    }

    #[trace("TC-522", "FR-127-AC-2", "FR-127-AC-9")]
    #[test]
    fn proof_wire_keeps_exact_basis_and_certification_only_on_proved() {
        let bases = [
            (
                ProofBasis::Checks { success_checks: 3 },
                json!({"type": "bounded-proof", "checks": 3}),
            ),
            (ProofBasis::Exhaustive, json!({"type": "exhaustive"})),
            (
                ProofBasis::BoundedComplete { depth: 5 },
                json!({"type": "bounded-complete", "depth": 5}),
            ),
            (
                ProofBasis::Inductive { depth: 2 },
                json!({"type": "inductive", "depth": 2}),
            ),
        ];
        for (basis, expected_basis) in bases {
            for (certification, expected_certification) in [
                (Certification::Certified, "certified"),
                (Certification::Uncertified, "uncertified"),
                (Certification::Trusted, "trusted"),
            ] {
                let document = OutcomeDocument::settled(
                    Operation::Prove,
                    Some(OutcomeStage::S8),
                    vec![record(
                        6,
                        TerminalValue::Proved {
                            basis: basis.clone(),
                            certification,
                        },
                    )],
                );
                let written: Value = serde_json::from_slice(&document.to_bytes().unwrap()).unwrap();
                assert_eq!(
                    written["items"],
                    json!([{
                        "request_index": 6,
                        "record": {"settled_by": "result"},
                        "accounting": {"request_index": 6, "settled_by": "result"},
                        "result": "proved",
                        "cause": null,
                        "basis": expected_basis,
                        "certification": expected_certification,
                        "category": "success",
                    }])
                );
            }
        }
        for value in [
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                certification: Certification::Trusted,
            },
            TerminalValue::Tested,
            TerminalValue::Refuted,
            TerminalValue::Failed,
        ] {
            let written = serde_json::to_value(record(0, value)).unwrap();
            assert!(written.get("certification").is_none(), "{written}");
            assert!(written.get("basis").is_none(), "{written}");
        }
    }

    /// ADR-021 RV-2 to RV-4: the reduction causes keep their payloads on the
    /// wire: the refused reduction and form, the population, initial state
    /// and generator, and the number of boundary states.
    #[test]
    fn reduction_cause_wire_keeps_its_payload() {
        use crate::proof_result::SymmetryBrokenCause;
        use filament_checked::key::DeclarationKey;
        use filament_semantic_value::fairness::PropertyForm;
        use fsl_eval::simulation::Permutation;
        use fsl_foundation::ReductionKind;

        let population = DeclarationKey {
            package: "test/sym".to_owned(),
            node: "ix://test/sym/counters".to_owned(),
        };
        let swap = Permutation::of(
            &population,
            [
                ("a".to_owned(), "b".to_owned()),
                ("b".to_owned(), "a".to_owned()),
            ],
        );
        for (value, cause) in [
            (
                InconclusiveCause::ReductionNotPreserving {
                    reduction: ReductionKind::PartialOrder,
                    form: PropertyForm::BoundedMltl,
                },
                json!({"kind": "reduction-not-preserving", "reduction": "partial-order",
                    "form": "bounded-mltl"}),
            ),
            (
                InconclusiveCause::ReductionNotPreserving {
                    reduction: ReductionKind::PartialOrder,
                    form: PropertyForm::Refinement { liveness: false },
                },
                json!({"kind": "reduction-not-preserving", "reduction": "partial-order",
                    "form": {"refinement": {"liveness": false}}}),
            ),
            (
                InconclusiveCause::ReductionNotPreserving {
                    reduction: ReductionKind::PartialOrder,
                    form: PropertyForm::Refinement { liveness: true },
                },
                json!({"kind": "reduction-not-preserving", "reduction": "partial-order",
                    "form": {"refinement": {"liveness": true}}}),
            ),
            (
                InconclusiveCause::SymmetryBroken {
                    population: population.clone(),
                    cause: SymmetryBrokenCause::InitialStatesNotClosed {
                        initial: 0,
                        generator: swap,
                    },
                },
                json!({"kind": "symmetry-broken", "population": "ix://test/sym/counters",
                    "initial": 0, "generator": [["a", "b"], ["b", "a"]]}),
            ),
            (
                InconclusiveCause::ConstraintReached {
                    boundary_states: 12,
                },
                json!({"kind": "constraint-reached", "boundary_states": 12}),
            ),
            (
                InconclusiveCause::ReductionHorizon { max_depth: 2 },
                json!({"kind": "reduction-horizon", "max_depth": 2}),
            ),
        ] {
            let written =
                serde_json::to_value(record(0, TerminalValue::Inconclusive(value))).unwrap();
            assert_eq!(written["cause"], cause, "{written}");
        }
    }

    /// FR-169-AC-8 on the wire (FSpec FR-391): a `well-definedness-unchecked`
    /// cause carries its witness source per initial state.
    #[trace("TC-614", "FR-169-AC-8")]
    #[test]
    fn well_definedness_unchecked_wire_keeps_its_sources() {
        use crate::model_check::state_graph::WitnessSource;

        let value = TerminalValue::Inconclusive(InconclusiveCause::WellDefinednessUnchecked {
            sources: vec![WitnessSource::Explored, WitnessSource::Explored],
        });
        let written = serde_json::to_value(record(0, value)).unwrap();
        assert_eq!(
            written["cause"],
            json!({"kind": "well-definedness-unchecked",
                "sources": [{"type": "explored"}, {"type": "explored"}]}),
            "{written}"
        );
    }

    #[trace("TC-522", "FR-127-AC-2", "FR-127-AC-4")]
    #[test]
    fn temporal_cause_wire_keeps_depth_and_cancellation_source() {
        for (value, cause, category) in [
            (
                TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 1 }),
                json!({"kind": "bound-reached", "depth": 1}),
                "inconclusive",
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 2 }),
                json!({"kind": "induction-not-closed", "depth": 2}),
                "inconclusive",
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor),
                json!({"kind": "undecided-successor"}),
                "inconclusive",
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::NoInitialState),
                json!({"kind": "no-initial-state"}),
                "inconclusive",
            ),
            (
                TerminalValue::Incomplete(IncompleteCause::Cancelled {
                    source: CancelCause::Requested,
                }),
                json!({"kind": "cancelled", "source": "requested"}),
                "incomplete",
            ),
            (
                TerminalValue::Incomplete(IncompleteCause::Cancelled {
                    source: CancelCause::Deadline,
                }),
                json!({"kind": "cancelled", "source": "deadline"}),
                "incomplete",
            ),
        ] {
            let written = serde_json::to_value(record(3, value)).unwrap();
            assert_eq!(
                written,
                json!({
                    "request_index": 3,
                    "record": {"settled_by": "result"},
                    "accounting": {"request_index": 3, "settled_by": "result"},
                    "result": category,
                    "cause": cause,
                    "category": category,
                })
            );
        }
    }

    /// FR-338-AC-12 (TC-1197): each stated rule and locus pair is written in
    /// its spelling, and FSpec FR-331's schema admits the written cause.
    #[trace("TC-1197", "FR-338-AC-12")]
    #[test]
    fn certificate_rejection_spellings_conform_to_fr331() {
        use base64::Engine as _;
        use fsl_eval::automaton::AutomatonStateKey;
        use fsl_eval::simulation::StateKey;

        use crate::{ProductStateRef, QueryPart};

        let published = |path: &str| -> Value {
            let bytes = filament_specification::published_file(path).expect("FSpec publishes it");
            serde_json::from_slice(bytes).expect("the schema is JSON")
        };
        let schema = published("proposals/backend-provider-v1/schema.json");
        let definition = json!({
            "$schema": schema["$schema"],
            "$defs": schema["$defs"],
            "$ref": "#/$defs/CertificateRejected",
        });
        let rejected = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .with_document(
                "urn:filament:checked-package:v2".to_owned(),
                published("proposals/checked-package-v2/schema.json"),
            )
            .compile(&definition)
            .expect("the schema compiles");
        let encode = |bytes: &[u8]| base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(bytes);

        let model_state = StateKey::from_canonical_bytes(b"model state".to_vec());
        let automaton_state = AutomatonStateKey::imported(b"automaton state".to_vec());
        let state = json!({"key": encode(model_state.as_bytes())});
        for (rule, at, spelled, written) in [
            (
                CertificateRule::SuccessorMissing,
                CertificateLocus::ProductState(ProductStateRef {
                    model_state: model_state.clone(),
                    automaton_state: automaton_state.clone(),
                }),
                "successor-missing",
                json!({
                    "model_state": state,
                    "automaton_state": encode(automaton_state.as_bytes()),
                }),
            ),
            (
                CertificateRule::QueryMismatch,
                CertificateLocus::Query {
                    part: QueryPart::Unrolling,
                },
                "query-mismatch",
                json!("unrolling"),
            ),
            (
                CertificateRule::ShapeMismatch,
                CertificateLocus::Query {
                    part: QueryPart::Step { row: Some(3) },
                },
                "shape-mismatch",
                json!("step/3"),
            ),
            (
                CertificateRule::NotRefutation,
                CertificateLocus::Query {
                    part: QueryPart::Step { row: None },
                },
                "not-refutation",
                json!("step"),
            ),
            (
                CertificateRule::ProofStepInvalid,
                CertificateLocus::ProofStep {
                    part: QueryPart::Step { row: Some(4) },
                    index: 41,
                },
                "proof-step-invalid",
                json!({"part": "step/4", "index": "41"}),
            ),
            (
                CertificateRule::RankMissing,
                CertificateLocus::ModelState(model_state.clone()),
                "rank-missing",
                state.clone(),
            ),
        ] {
            let item = record(
                0,
                TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                    rule,
                    at: retained_locus(at),
                }),
            );
            let bytes =
                OutcomeDocument::settled(Operation::Analyze, Some(OutcomeStage::S6c), vec![item])
                    .to_bytes()
                    .expect("the rejection document encodes");
            let document: Value = serde_json::from_slice(&bytes).expect("the outcome is JSON");
            let cause = &document["items"][0]["cause"];
            assert_eq!(
                cause,
                &json!({"kind": "certificate-rejected", "rule": spelled, "at": written})
            );
            // FR-331 names the writer's `kind` member `type`.
            let wire = json!({"type": cause["kind"], "rule": cause["rule"], "at": cause["at"]});
            assert!(rejected.is_valid(&wire), "{wire}");
        }
    }

    /// An item settled `CertificateRejected` with `rule` at `at`.
    fn rejected(rule: CertificateRule, at: CertificateLocus) -> OutcomeItem {
        record(
            0,
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                rule,
                at: retained_locus(at),
            }),
        )
    }

    /// FR-338-AC-13: a rule at a locus FSpec FR-331 does not list is FSL's
    /// internal fault; the document is the `runtime_invariant` failure of the
    /// `certificate-rejection-pair` invariant and holds no item.
    #[trace("TC-1197", "FR-338-AC-13")]
    #[test]
    fn an_unlisted_rejection_pair_is_an_internal_fault_and_is_not_written() {
        let model_state =
            fsl_eval::simulation::StateKey::from_canonical_bytes(b"model state".to_vec());
        for (rule, at) in [
            (
                CertificateRule::BadState,
                CertificateLocus::Query {
                    part: crate::QueryPart::Base,
                },
            ),
            (
                CertificateRule::QueryMismatch,
                CertificateLocus::ProofStep {
                    part: crate::QueryPart::Unrolling,
                    index: 0,
                },
            ),
            (
                CertificateRule::ProofStepInvalid,
                CertificateLocus::Query {
                    part: crate::QueryPart::Step { row: None },
                },
            ),
            (
                CertificateRule::WitnessFails,
                CertificateLocus::ModelState(model_state),
            ),
        ] {
            let document = OutcomeDocument::settled(
                Operation::Analyze,
                Some(OutcomeStage::S6c),
                vec![rejected(rule, at)],
            );
            let written: Value =
                serde_json::from_slice(&document.to_bytes().expect("the document encodes"))
                    .expect("the outcome is JSON");
            assert_eq!(written["category"], "internal-failure", "{rule:?}");
            assert_eq!(written["items"], json!([]), "{rule:?}");
            assert_eq!(written["diagnostics"][0]["code"], "runtime_invariant");
            assert!(
                written["diagnostics"][0]["message"]
                    .as_str()
                    .is_some_and(|message| message.contains("certificate-rejection-pair")),
                "{written}"
            );
            assert!(!written.to_string().contains("certificate-rejected"));
        }
    }

    /// FR-338-AC-13: the listed neighbours of the unlisted pairs are written.
    #[trace("TC-1197", "FR-338-AC-13")]
    #[test]
    fn a_listed_rejection_pair_is_written() {
        for (rule, at, spelled) in [
            (
                CertificateRule::NotRefutation,
                CertificateLocus::Query {
                    part: crate::QueryPart::Base,
                },
                "not-refutation",
            ),
            (
                CertificateRule::NotRefutation,
                CertificateLocus::ProofStep {
                    part: crate::QueryPart::Base,
                    index: 2,
                },
                "not-refutation",
            ),
            (
                CertificateRule::Malformed,
                CertificateLocus::Query {
                    part: crate::QueryPart::Unrolling,
                },
                "malformed",
            ),
        ] {
            let document = OutcomeDocument::settled(
                Operation::Analyze,
                Some(OutcomeStage::S6c),
                vec![rejected(rule, at)],
            );
            let written: Value =
                serde_json::from_slice(&document.to_bytes().expect("the document encodes"))
                    .expect("the outcome is JSON");
            assert_eq!(written["items"][0]["cause"]["kind"], "certificate-rejected");
            assert_eq!(written["items"][0]["cause"]["rule"], spelled);
        }
    }

    #[trace("TC-522", "FR-127-AC-9")]
    #[trace("TC-770", "FR-286-AC-3")]
    #[test]
    fn certificate_query_wire_keeps_every_rule_and_query_part() {
        use crate::QueryPart;

        // The rules FR-331 lists at a query part (`CertificateRule::listed_at`);
        // any other rule there is refused as `certificate-rejection-pair`.
        for (rule, expected_rule) in [
            (CertificateRule::QueryMismatch, "query-mismatch"),
            (CertificateRule::ShapeMismatch, "shape-mismatch"),
            (CertificateRule::Malformed, "malformed"),
            (CertificateRule::NotRefutation, "not-refutation"),
        ] {
            for (part, expected_part) in [
                (QueryPart::Unrolling, "unrolling"),
                (QueryPart::Base, "base"),
                (QueryPart::Step { row: None }, "step"),
                (QueryPart::Step { row: Some(3) }, "step/3"),
            ] {
                let item = record(
                    2,
                    TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                        rule,
                        at: retained_locus(CertificateLocus::Query { part }),
                    }),
                );
                let document = OutcomeDocument::settled(
                    Operation::Analyze,
                    Some(OutcomeStage::S6c),
                    vec![
                        record(
                            0,
                            TerminalValue::Proved {
                                basis: ProofBasis::Exhaustive,
                                certification: Certification::Trusted,
                            },
                        ),
                        record(
                            1,
                            TerminalValue::Inconclusive(InconclusiveCause::BoundReached {
                                depth: 9,
                            }),
                        ),
                        item,
                    ],
                );
                let bytes = document
                    .to_bytes()
                    .expect("query rejection document encodes");
                assert_eq!(document.to_bytes().unwrap(), bytes);
                let written: Value = serde_json::from_slice(&bytes).unwrap();
                assert_eq!(
                    written,
                    json!({
                        "format": "filament-outcome/1",
                        "operation": "analyze",
                        "last_stage": "S6c",
                        "category": "inconclusive",
                        "items": [{
                            "request_index": 0,
                            "record": {"settled_by": "result"},
                            "accounting": {"request_index": 0, "settled_by": "result"},
                            "result": "proved",
                            "cause": null,
                            "basis": {"type": "exhaustive"},
                            "certification": "trusted",
                            "category": "success",
                        }, {
                            "request_index": 1,
                            "record": {"settled_by": "result"},
                            "accounting": {"request_index": 1, "settled_by": "result"},
                            "result": "inconclusive",
                            "cause": {"kind": "bound-reached", "depth": 9},
                            "category": "inconclusive",
                        }, {
                            "request_index": 2,
                            "record": {"settled_by": "result"},
                            "accounting": {"request_index": 2, "settled_by": "result"},
                            "result": "inconclusive",
                            "cause": {"kind": "certificate-rejected", "rule": expected_rule, "at": expected_part},
                            "category": "inconclusive",
                        }],
                        "diagnostics": [],
                        "artifacts": [],
                        "result": null,
                    })
                );
            }
        }
    }

    #[trace("TC-522", "FR-127-AC-9")]
    #[trace("TC-770", "FR-286-AC-3")]
    #[test]
    fn proof_step_wire_preserves_each_part_and_canonical_index() {
        use crate::QueryPart;

        for (part, expected_part) in [
            (QueryPart::Unrolling, "unrolling"),
            (QueryPart::Base, "base"),
            (QueryPart::Step { row: None }, "step"),
            (QueryPart::Step { row: Some(4) }, "step/4"),
        ] {
            for (index, expected_index) in [
                (0, "0"),
                (7, "7"),
                (41, "41"),
                (9_007_199_254_740_992, "9007199254740992"),
                (9_223_372_036_854_775_808, "9223372036854775808"),
                (u64::MAX, "18446744073709551615"),
            ] {
                let at = retained_locus(CertificateLocus::ProofStep { part, index });
                let item = record(
                    2,
                    TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                        rule: CertificateRule::ProofStepInvalid,
                        at: at.clone(),
                    }),
                );
                assert_eq!(item.category(), Category::Inconclusive);
                let ItemCauseMember::Present { cause: Some(cause) } = &item.cause else {
                    panic!("certificate rejection carries its cause");
                };
                assert!(std::ptr::eq(
                    cause.certificate_at.as_ref().unwrap().as_locus(),
                    at.as_locus(),
                ));
                let document = OutcomeDocument::settled(
                    Operation::Analyze,
                    Some(OutcomeStage::S6c),
                    vec![
                        record(
                            0,
                            TerminalValue::Proved {
                                basis: ProofBasis::Exhaustive,
                                certification: Certification::Trusted,
                            },
                        ),
                        record(
                            1,
                            TerminalValue::Inconclusive(InconclusiveCause::BoundReached {
                                depth: 9,
                            }),
                        ),
                        item,
                    ],
                );
                let bytes = document
                    .to_bytes()
                    .expect("proof-step rejection document encodes");
                assert_eq!(document.to_bytes().unwrap(), bytes);
                let written: Value = serde_json::from_slice(&bytes).unwrap();
                assert_eq!(
                    written,
                    json!({
                        "format": "filament-outcome/1",
                        "operation": "analyze",
                        "last_stage": "S6c",
                        "category": "inconclusive",
                        "items": [{
                            "request_index": 0,
                            "record": {"settled_by": "result"},
                            "accounting": {"request_index": 0, "settled_by": "result"},
                            "result": "proved",
                            "cause": null,
                            "basis": {"type": "exhaustive"},
                            "certification": "trusted",
                            "category": "success",
                        }, {
                            "request_index": 1,
                            "record": {"settled_by": "result"},
                            "accounting": {"request_index": 1, "settled_by": "result"},
                            "result": "inconclusive",
                            "cause": {"kind": "bound-reached", "depth": 9},
                            "category": "inconclusive",
                        }, {
                            "request_index": 2,
                            "record": {"settled_by": "result"},
                            "accounting": {"request_index": 2, "settled_by": "result"},
                            "result": "inconclusive",
                            "cause": {
                                "kind": "certificate-rejected",
                                "rule": "proof-step-invalid",
                                "at": {"part": expected_part, "index": expected_index},
                            },
                            "category": "inconclusive",
                        }],
                        "diagnostics": [],
                        "artifacts": [],
                        "result": null,
                    })
                );
                let ItemCauseMember::Present { cause: Some(cause) } = &document.items()[2].cause
                else {
                    panic!("the document retains the certificate rejection cause");
                };
                assert!(std::ptr::eq(
                    cause.certificate_at.as_ref().unwrap().as_locus(),
                    at.as_locus(),
                ));
            }
        }
    }

    #[trace("TC-522", "FR-127-AC-10", "FR-072-AC-2")]
    #[test]
    fn replay_verdict_disagreement_writes_exact_replay_parity() {
        let proved = Verdict::from_category(Category::Violation);
        let replayed = Verdict::from_category(Category::Success);
        let replay = crate::WitnessArmResult::settle(
            proved,
            replayed,
            Category::Success,
            Some(EvaluatedValue::Boolean(true)),
            WitnessCheck::Agrees(None),
            Vec::new(),
            default_accounting(0),
        );
        assert!(matches!(
            replay.disagreement(),
            Some(DisagreementCause::Verdicts { proved: actual_proved, replayed: actual_replayed })
                if *actual_proved == proved && *actual_replayed == replayed
        ));
        let written = serde_json::to_value(record(
            0,
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                replay
                    .into_disagreement()
                    .expect("the original disagreement moves"),
            )),
        ))
        .unwrap();
        assert_eq!(
            written,
            json!({
                "request_index": 0,
                "record": {"settled_by": "result"},
                "accounting": {"request_index": 0, "settled_by": "result"},
                "result": "inconclusive",
                "cause": {"kind": "replay-parity", "parity": {
                    "reason": "verdicts", "proved": "violation", "replayed": "success",
                }},
                "category": "inconclusive",
            })
        );
    }

    /// Each terminal cause is written in its FR-331 spelling, with its
    /// payload.
    #[trace("TC-770", "FR-286-AC-3", "FR-357-AC-12", "FR-127-AC-18", "FR-149-AC-4")]
    #[trace("FSpec-FR-331-AC-74")]
    #[test]
    fn terminal_causes_use_their_own_spellings() {
        let parity = DisagreementCause::Verdicts {
            proved: Verdict::from_category(Category::Success),
            replayed: Verdict::from_category(Category::Violation),
        };
        let cases = [
            (
                TerminalValue::Declined {
                    cause: ProofRefusalCause::InvalidInput,
                    code: DeclineCode::Fsl(Code::IllTyped),
                },
                json!({"result": "declined", "cause": {"kind": "invalid-input", "code": "ill_typed"}, "category": "refusal"}),
            ),
            (
                TerminalValue::Incomplete(IncompleteCause::Cancelled {
                    source: CancelCause::Requested,
                }),
                json!({"result": "incomplete", "cause": {"kind": "cancelled", "source": "requested"}, "category": "incomplete"}),
            ),
            (
                TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
                json!({"result": "incomplete", "cause": {"kind": "limit-reached"}, "category": "incomplete"}),
            ),
            (
                TerminalValue::Incomplete(IncompleteCause::RouteUnavailableRegionMdp),
                json!({"result": "incomplete", "cause": {"kind": "route-unavailable", "reason": "region-mdp"}, "category": "incomplete"}),
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
                    Code::StaleDependency,
                )),
                json!({"result": "inconclusive", "cause": {"kind": "replay-refused", "code": "stale_dependency"}, "category": "inconclusive"}),
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::HypothesesNotEstablished {
                    hypothesis: filament_exact::NodeKey::new(
                        "fixture",
                        vec![filament_exact::PathSegment::Text("node".into())],
                        0xdc,
                    )
                    .expect("a fixture key"),
                    result: ItemLabel::Refuted,
                }),
                json!({
                    "result": "inconclusive",
                    "cause": {
                        "kind": "hypotheses-not-established",
                        "hypothesis": {"package": "fixture", "path": ["node"], "ordinal": 0xdc},
                        "result": "refuted",
                    },
                    "category": "inconclusive",
                }),
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::StaleDependency {
                    requested: StaleIdentity::Refinement("OtherRefinement".to_owned()),
                    recompiled: StaleIdentity::Refinement("CasRefinesCounter".to_owned()),
                }),
                json!({
                    "result": "inconclusive",
                    "cause": {
                        "kind": "stale-dependency",
                        "requested": {"kind": "refinement", "name": "OtherRefinement"},
                        "recompiled": {"kind": "refinement", "name": "CasRefinesCounter"},
                    },
                    "category": "inconclusive",
                }),
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::StateGraphReductionNotPreserving {
                    reduction: fsl_foundation::ReductionKind::Symmetry,
                    form: crate::StateGraphPropertyForm::UniquePath,
                }),
                json!({
                    "result": "inconclusive",
                    "cause": {
                        "kind": "reduction-not-preserving",
                        "reduction": "symmetry",
                        "form": "unique-path",
                    },
                    "category": "inconclusive",
                }),
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(
                    crate::scalar::ScalarAgreement::new(
                        crate::scalar::ScalarClaim::Function(Box::new(crate::ValueIdentity {
                            obligation: fsl_package::ObligationIdentity::new(
                                crate::fixture_node(1),
                                None,
                                0,
                            ),
                            package: crate::request::raw_package_descriptor("fixture", &[]),
                            function: Some(
                                QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap(),
                            ),
                            source: crate::ReplaySource::Input(Vec::new()),
                            limits: filament_exact::ScalarLimits {
                                integer_bits: 1,
                                decimal_digits: 1,
                                scale_expansion: 1,
                                text_input_bytes: 1,
                                text_scalars: 1,
                                normalized_scalars: 1,
                                unit_edges: 1,
                                value_occurrences: 1,
                                work_units: 1,
                                result_units: 1,
                                projection_bytes: 1,
                            },
                            occurrence_key: None,
                            supplied:
                                filament_semantic_value::supplied_stop::SuppliedLimits::default(),
                            generated: crate::scalar::ScalarOutcome::OutOfRange,
                        })),
                        crate::scalar::ScalarOutcome::OutOfRange,
                    ),
                )),
                json!({"result": "inconclusive", "cause": {"kind": "scalar-agrees"}, "category": "inconclusive"}),
            ),
            (
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(parity)),
                json!({"result": "inconclusive", "cause": {"kind": "replay-parity", "parity": {"reason": "verdicts", "proved": "success", "replayed": "violation"}}, "category": "inconclusive"}),
            ),
            (
                TerminalValue::Failed,
                json!({"result": "failed", "cause": null, "category": "internal-failure"}),
            ),
        ];
        for (value, mut expected) in cases {
            expected["request_index"] = json!(1);
            expected["record"] = json!({"settled_by": "result"});
            expected["accounting"] = json!({"request_index": 1, "settled_by": "result"});
            assert_eq!(
                serde_json::to_value(record(1, value)).expect("serializes"),
                expected,
            );
        }
    }

    #[trace("TC-709", "FR-254-AC-8")]
    #[test]
    fn the_idle_tail_not_stochastic_cause_names_no_identity_on_the_wire() {
        let state = fsl_eval::simulation::StateKey::from_canonical_bytes(b"[0,[]]".to_vec());
        let cause = |value: TerminalValue| {
            serde_json::to_value(record(1, value)).expect("serializes")["cause"].clone()
        };
        let not_stochastic = cause(TerminalValue::Unsupported(
            UnavailabilityCause::NotStochasticIdleTail {
                state: state.clone(),
            },
        ));
        assert_eq!(not_stochastic["kind"], "not-stochastic");
        assert_eq!(not_stochastic["state"]["key"], "WzAsW11d");
        assert_eq!(not_stochastic["idle_tail"], true);
        assert_eq!(not_stochastic.get("identity"), None);
    }

    #[test]
    fn the_idle_tail_undecided_cause_keeps_its_detail_on_the_wire() {
        let state = fsl_eval::simulation::StateKey::from_canonical_bytes(b"[0,[]]".to_vec());
        let cause = |value: TerminalValue| {
            serde_json::to_value(record(1, value)).expect("serializes")["cause"].clone()
        };
        for (reason, name) in [
            (
                crate::statistical::IdleTailReason::TimedFormula,
                "timed-formula",
            ),
            (
                crate::statistical::IdleTailReason::ClockPredicate,
                "clock-predicate",
            ),
        ] {
            let undecided = cause(TerminalValue::Incomplete(
                IncompleteCause::IdleTailUndecided(crate::statistical::IdleTailUndecided {
                    state: state.clone(),
                    reason,
                }),
            ));
            assert_eq!(undecided["kind"], "idle-tail-undecided");
            assert_eq!(undecided["state"]["key"], "WzAsW11d");
            assert_eq!(undecided["reason"], name);
        }
    }

    #[trace("TC-638", "FR-203-AC-2")]
    #[test]
    fn precision_budget_cause_serializes_its_exact_interval() {
        let lower = crate::proof_result::ExactRational::new(
            filament_exact::Rational::new(1_i64.into(), 3_i64.into()).expect("nonzero divisor"),
        );
        let upper = crate::proof_result::ExactRational::new(
            filament_exact::Rational::new(2_i64.into(), 3_i64.into()).expect("nonzero divisor"),
        );
        let document = OutcomeDocument::settled(
            Operation::Analyze,
            None,
            vec![record(
                0,
                TerminalValue::Incomplete(IncompleteCause::PrecisionBudget {
                    lower: Box::new(lower),
                    upper: Box::new(upper),
                }),
            )],
        );
        assert_eq!(
            wire_value_of(&document)["items"][0],
            json!({
                "request_index": 0,
                "record": {"settled_by": "result"},
                "accounting": {"request_index": 0, "settled_by": "result"},
                "result": "incomplete",
                "cause": {
                    "kind": "precision-budget",
                    "lower": {"numerator": "1", "denominator": "3"},
                    "upper": {"numerator": "2", "denominator": "3"},
                },
                "category": "incomplete",
            })
        );
    }

    /// FR-286-AC-4: an undefined claim evaluation in an `analyze` or
    /// `monitor` item is a violation with cause `undefined-evaluation` and no
    /// `undefined` label; an `execute` outcome that is undefined keeps it.
    #[trace("TC-770", "FR-286-AC-4")]
    #[test]
    fn undefined_label_appears_only_on_a_non_proof_outcome() {
        for (operation, name) in [
            (Operation::Analyze, "analyze"),
            (Operation::Monitor, "monitor"),
        ] {
            let document = OutcomeDocument::settled(
                operation,
                Some(OutcomeStage::S6c),
                vec![OutcomeItem::undefined_evaluation(
                    RequestIndex::new(0),
                    "position 1",
                    "division-by-zero",
                )],
            );
            assert!(!text_of(&document).contains("\"undefined\""));
            let wire = if operation == Operation::Analyze {
                wire_value_of(&document)
            } else {
                json_of(&document)
            };
            assert_eq!(
                wire,
                json!({
                    "format": "filament-outcome/1",
                    "operation": name,
                    "last_stage": "S6c",
                    "category": "violation",
                    "items": [{
                        "request_index": 0,
                        "record": {"settled_by": "result"},
                        "accounting": {"request_index": 0, "settled_by": "result"},
                        "result": "refuted",
                        "cause": {
                            "kind": "undefined-evaluation",
                            "where": "position 1",
                            "cause": "division-by-zero",
                        },
                        "category": "violation",
                    }],
                    "diagnostics": [],
                    "artifacts": [],
                    "result": null,
                })
            );
        }
        let execute = OutcomeDocument::from_call(
            &mut CallOutcome::Undefined {
                reason: "sum-out-of-domain",
                location: None,
            },
            None,
        )
        .expect("non-semantic call outcome serializes");
        assert_eq!(
            json_of(&execute),
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": "S6a",
                "category": "undefined",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "undefined", "reason": "sum-out-of-domain"},
            })
        );
    }

    #[trace("FR-100-AC-24", "FR-1045-AC-5")]
    #[test]
    fn relationship_incomplete_call_preserves_reasons_without_a_stage() {
        let reasons = vec![json!({
            "code": "missing-relationship",
            "fields": {"required": "{\"declarationIdentity\":\"ix://test/R\"}"}
        })];
        let document = OutcomeDocument::from_call(
            &mut CallOutcome::RelationshipIncomplete(reasons.clone()),
            None,
        )
        .expect("non-semantic call outcome serializes");
        let value = json_of(&document);
        assert_eq!(value["last_stage"], Value::Null);
        assert_eq!(value["category"], "incomplete");
        assert_eq!(
            value["result"],
            json!({"kind": "incomplete", "reasons": reasons})
        );

        let limited =
            OutcomeDocument::from_call(&mut CallOutcome::RelationshipLimit("max_records"), None)
                .expect("non-semantic call outcome serializes");
        let limited = json_of(&limited);
        assert_eq!(limited["category"], "incomplete");
        assert_eq!(
            limited["result"],
            json!({"kind": "incomplete", "limit": "max_records"})
        );
    }

    /// FR-255-AC-7: `seven` under the accounting limits the settings
    /// operation returns for `accounting.work_units=0` settles `Incomplete` naming the
    /// counter, bound, count and setting; under `accounting.work_units=1000000` it
    /// completes with 7.
    #[trace("TC-921", "FR-255-AC-7")]
    #[test]
    fn a_reached_budget_set_by_operand_names_its_setting() {
        let run_under = |operand: &str| {
            let accounting = crate::CallerLimits::from_operands([operand])
                .expect("a settings operand")
                .accounting
                .0;
            let call = Call {
                clocks: Default::default(),
                wire_arguments: Vec::new(),
                canonical_values: false,
                snapshot: None,
                function: "seven".to_owned(),
                arguments: Vec::new(),
                accounting,
                supplied: Default::default(),
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
                live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
            };
            let mut outcome = run(crate::RunRequest::new(
                crate::CompileUnit {
                    source: SourceIdentity::new("agent-ix", "test:outcome"),
                    package_name: "fixture".to_owned(),
                    path: "unit.native",
                    bytes: FIXTURE.as_bytes(),
                },
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
                &call,
                &ObjectEnvironment::default(),
                &Cancel::new(),
            ))
            .expect("seven runs");
            json_of(
                &OutcomeDocument::from_call(&mut outcome, None)
                    .expect("non-semantic call outcome serializes"),
            )["result"]
                .clone()
        };
        assert_eq!(
            run_under("accounting.work_units=0"),
            json!({"kind": "incomplete", "limit": {
                "kind": "work_units", "bound": "0", "counter": "1",
                "field": "work_units", "setting": "accounting.work_units"}})
        );
        assert_eq!(
            run_under("accounting.work_units=1000000"),
            json!({"kind": "completed", "value": {"integer": "7"}})
        );
    }

    /// FR-286-AC-5: `seven` completes with integer 7 in the `result`
    /// member, and a `check` under an already cancelled handle is incomplete
    /// with no last stage and a null `result`.
    #[trace("TC-770", "FR-286-AC-5")]
    #[test]
    fn execute_result_and_cancelled_check_documents() {
        let call = Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: "seven".to_owned(),
            arguments: Vec::new(),
            accounting: default_accounting(1_000_000),
            supplied: Default::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
        };
        let mut outcome = run(crate::RunRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("agent-ix", "test:outcome"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: FIXTURE.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .expect("seven runs");
        assert_eq!(
            json_of(
                &OutcomeDocument::from_call(&mut outcome, None)
                    .expect("non-semantic call outcome serializes")
            ),
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": "S6a",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "completed", "value": {"integer": "7"}},
            })
        );

        let starved = Call {
            accounting: default_accounting(0),
            supplied: Default::default(),
            ..call
        };
        let mut outcome = run(crate::RunRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("agent-ix", "test:outcome"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: FIXTURE.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &starved,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .expect("seven runs");
        assert_eq!(
            json_of(
                &OutcomeDocument::from_call(&mut outcome, None)
                    .expect("non-semantic call outcome serializes")
            ),
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": "S6a",
                "category": "incomplete",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "incomplete", "limit": {
                    "kind": "work_units", "bound": "0", "counter": "1", "field": "work_units",
                    "setting": "accounting.work_units"}},
            })
        );

        let source = SourceIdentity::new("agent-ix", "test:outcome");
        let limits = SpineLimits::default();
        let live = Cancel::new();
        let request = ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: FIXTURE.as_bytes(),
        };
        let parsed = parse(&request, limits.source, &live)
            .expect("parses")
            .into_value();
        let models = select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            limits.model,
            &live,
        )
        .expect("selects")
        .into_value();
        let cancelled = Cancel::new();
        cancelled.cancel(CancelCause::Requested);
        let result = check(
            &parsed,
            crate::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                &cancelled,
            ),
        );
        let document = json_of(&OutcomeDocument::from_check(&result));
        assert_eq!(document["category"], "incomplete");
        assert_eq!(document["last_stage"], Value::Null);
        assert_eq!(document["items"], json!([]));
        assert_eq!(document["result"], Value::Null);
    }

    /// The whole-outcome category is the most severe item's under FR-285's
    /// order. A monitor document whose only item is a `Category::Pending`
    /// item is `Pending` with exit 0 (FR-285-AC-9); a pending item next to a
    /// violation is a `Violation`; an indeterminate item ranks above pending
    /// and below a violation. An `Inconclusive` proof item (exit 22) is a
    /// different category and is not a pending clause.
    #[trace("TC-770", "FR-286-AC-3")]
    #[trace("TC-769", "FR-285-AC-9")]
    #[test]
    fn the_document_category_is_the_most_severe_items() {
        let declined = TerminalValue::Declined {
            cause: ProofRefusalCause::Refused,
            code: DeclineCode::Fsl(Code::IllTyped),
        };
        let mixed = OutcomeDocument::settled(
            Operation::Prove,
            Some(OutcomeStage::S8),
            vec![
                record(
                    0,
                    TerminalValue::Proved {
                        basis: ProofBasis::Checks { success_checks: 1 },
                        certification: Certification::Certified,
                    },
                ),
                record(1, TerminalValue::Refuted),
                record(2, declined),
                record(3, TerminalValue::Incomplete(IncompleteCause::TimedOut)),
            ],
        );
        assert_eq!(mixed.category(), Category::Refusal);
        // A clause pending at the end of the trace is the catalog's `pending`
        // (exit 0), a category of its own and not `inconclusive` (FR-285-AC-9).
        let pending = || {
            let mut item = record(0, TerminalValue::Refuted);
            item.category = Category::Pending;
            vec![item]
        };
        let monitored = OutcomeDocument::settled(Operation::Monitor, None, pending());
        assert_eq!(monitored.category(), Category::Pending);
        assert_eq!(monitored.category().exit_code(), 0);
        let violated = OutcomeDocument::settled(
            Operation::Monitor,
            None,
            pending()
                .into_iter()
                .chain([record(1, TerminalValue::Refuted)])
                .collect(),
        );
        assert_eq!(violated.category(), Category::Violation);
        let inconclusive = vec![record(
            0,
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency)),
        )];
        assert_eq!(
            OutcomeDocument::settled(Operation::Prove, None, inconclusive).category(),
            Category::Inconclusive
        );
        // An indeterminate item exits 11: above a pending one, below a violation.
        let indeterminate = || {
            let mut item = record(2, TerminalValue::Refuted);
            item.category = Category::Indeterminate;
            item
        };
        let ranked = |items: Vec<OutcomeItem>| {
            OutcomeDocument::settled(Operation::Monitor, None, items).category()
        };
        assert_eq!(
            ranked(vec![pending().remove(0), indeterminate()]),
            Category::Indeterminate
        );
        assert_eq!(
            ranked(vec![indeterminate(), record(1, TerminalValue::Refuted)]),
            Category::Violation
        );
        assert_eq!(
            OutcomeDocument::settled(Operation::Prove, None, Vec::new()).category(),
            Category::Success
        );
    }

    /// A refused call's diagnostic keeps the refusal's locus.
    #[trace("TC-770", "FR-286-AC-2")]
    #[test]
    fn a_refused_call_keeps_its_locus() {
        let span = fsl_foundation::LocatedSpan {
            start: Position {
                byte: 4,
                line: 1,
                column: 5,
            },
            end: Position {
                byte: 9,
                line: 1,
                column: 10,
            },
        };
        let refusal = CallRefusal::Record {
            code: CatalogCode::new("ill_typed", "type-mismatch"),
            fields: BTreeMap::new(),
            locus: Some(CallLocus {
                file: "fixture.native".to_owned(),
                span,
            }),
            location: None,
        };
        let document = json_of(
            &OutcomeDocument::from_call(&mut CallOutcome::Refused(refusal), None)
                .expect("non-semantic call outcome serializes"),
        );
        assert_eq!(document["category"], "refusal");
        assert_eq!(document["diagnostics"][0]["code"], "ill_typed");
        assert_eq!(document["diagnostics"][0]["cause"], "type-mismatch");
        assert_eq!(
            document["diagnostics"][0]["locus"],
            json!({
                "kind": "located",
                "file": "fixture.native",
                "span": serde_json::to_value(span).expect("a span"),
            })
        );
    }

    /// FR-095-AC-7 (TC-422): caller-named input loci preserve operand text
    /// and always write nullable `member` and `pointer` members.
    #[trace("TC-422", "FR-095-AC-7")]
    #[test]
    fn input_loci_preserve_operand_and_nullable_members_on_the_wire() {
        let first = OutcomeLocus::from(&Locus::Input {
            operand: "./out/handoff".to_owned(),
            member: Some("selection.json".to_owned()),
            pointer: None,
        });
        assert_eq!(
            serde_json::to_value(first).expect("input locus serializes"),
            json!({
                "kind": "input",
                "member": "selection.json",
                "operand": "./out/handoff",
                "pointer": null
            })
        );

        let second = OutcomeLocus::from(&Locus::Input {
            operand: "pkg.json".to_owned(),
            member: None,
            pointer: Some("/lock".parse().expect("valid pointer")),
        });
        assert_eq!(
            serde_json::to_value(second).expect("input locus serializes"),
            json!({
                "kind": "input",
                "member": null,
                "operand": "pkg.json",
                "pointer": "/lock"
            })
        );
    }

    /// A replay outcome is its arm's category at S8, or its refusal's.
    #[trace("TC-770", "FR-286-AC-3")]
    #[test]
    fn replay_documents_follow_the_arm_and_the_refusal() {
        let charges = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 34,
            scale_expansion: 8,
            text_input_bytes: 1024,
            text_scalars: 1024,
            normalized_scalars: 1024,
            unit_edges: 4,
            value_occurrences: 16,
            work_units: 100,
            result_units: 10,
            projection_bytes: 1024,
        };
        let success = Verdict::from_category(Category::Success);
        let arm = InputArmResult::settle(
            success,
            success,
            Category::Success,
            Some(EvaluatedValue::Boolean(true)),
            WitnessCheck::Agrees(None),
            Vec::new(),
            charges,
        );
        let replay = ReplayResult::Input(arm);
        let row: Value = serde_json::from_str(&replay.to_function_json(None).expect("a row"))
            .expect("the row is JSON");
        assert_eq!(
            json_of(&OutcomeDocument::from_replay(&Ok(replay))),
            json!({
                "format": "filament-outcome/1",
                "operation": "replay",
                "last_stage": "S8",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "replayed", "results": [row]},
            })
        );
        let unknown = ReplayRefusal::UnknownFunction {
            selection: QualifiedName::new(vec![Identifier::new("seven").expect("an identifier")])
                .expect("a qualified name"),
            package: fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        };
        let unknown = json_of(&OutcomeDocument::from_replay(&Err(unknown)));
        assert_eq!(unknown["last_stage"], "S8");
        assert_eq!(unknown["diagnostics"][0]["code"], "missing_declaration");
        assert_eq!(unknown["diagnostics"][0]["cause"], "missing-name");
        let fault = ReplayRefusal::Fault(InternalFault::new("replay", "broken"));
        let document = json_of(&OutcomeDocument::from_replay(&Err(fault)));
        assert_eq!(document["category"], "internal-failure");
        assert_eq!(document["last_stage"], Value::Null);
        assert_eq!(document["diagnostics"][0]["code"], "runtime_invariant");
    }

    /// FR-286-AC-21: owner-denied replay has no result row. QSL-3899 also
    /// requires the unchanged native denial counters in its diagnostic.
    #[trace("FR-286-AC-21", "FR-286-AC-43")]
    #[test]
    fn replay_output_admission_preserves_native_denial_details() {
        use fsl_foundation::budget::OutputAdmissionFailure;
        use fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure;
        let schema_document: Value = serde_json::from_str(OUTCOME_SCHEMA_1).unwrap();
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema_document)
            .unwrap();

        for (failure, kind) in [
            (
                OutputAdmissionFailure::Work {
                    limit: 13,
                    consumed: 11,
                    requested: 3,
                },
                "work",
            ),
            (
                OutputAdmissionFailure::OutputBytes {
                    limit: u64::MAX,
                    consumed: u64::MAX - 1,
                    requested: 2,
                },
                "output_bytes",
            ),
        ] {
            for refusal in [
                ReplayRefusal::OutputAdmission(failure),
                ReplayRefusal::ValueMaterialization(filament_exact::ValueFundingError::Policy(
                    failure,
                )),
                ReplayRefusal::RuntimeValuePathComparison(
                    RuntimeValuePathCompareFailure::Admission(failure),
                ),
                ReplayRefusal::RuntimeValuePathComparison(
                    RuntimeValuePathCompareFailure::ValueFunding(
                        filament_exact::ValueFundingError::Policy(failure),
                    ),
                ),
            ] {
                assert_eq!(refusal.native_allocation_requested(), None);
                let original = refusal.output_admission_failure().expect("original denial");
                let original_pointer = std::ptr::from_ref(original);
                let (limit, consumed, requested) = match original {
                    OutputAdmissionFailure::Work {
                        limit,
                        consumed,
                        requested,
                    }
                    | OutputAdmissionFailure::OutputBytes {
                        limit,
                        consumed,
                        requested,
                    } => (*limit, *consumed, *requested),
                };
                let (code, cause) = crate::execute::output_admission_catalog(original);
                let outcome = OutcomeDocument::from_replay_refusal(&refusal);
                // Arch's QSL-3899 ruling retains only this legacy three-member
                // owner form; it is not an AC-19 schema-conformance assertion.
                let document = serde_json::to_value(&outcome).unwrap();
                assert!(!schema.is_valid(&document));
                if consumed > 9_007_199_254_740_991 {
                    assert!(matches!(outcome.to_bytes(), Err(OutcomeWriteError(
                    fsl_foundation::canonical_json::CanonicalJsonError::UnsafeInteger { pointer, value }
                )) if pointer == "/diagnostics/0/details/consumed" && value == consumed.to_string()));
                } else {
                    let (bytes, actual) = encoded_wire(&outcome);
                    assert_eq!(actual, document);
                    assert!(matches!(
                        read_outcome_document(&bytes),
                        Err(OutcomeReadError::Schema { .. })
                    ));
                }
                assert_eq!(document["category"], code.category().as_str());
                assert_eq!(document["last_stage"], "S8");
                assert_eq!(document["result"], Value::Null);
                assert_eq!(document["diagnostics"][0]["code"], code.as_str());
                assert_eq!(document["diagnostics"][0]["cause"], cause);
                assert_eq!(
                    document["diagnostics"][0]["details"],
                    json!({
                        "limit_kind": kind, "limit": limit,
                        "consumed": consumed,
                    })
                );
                assert_eq!(
                    document["diagnostics"][0]["details"]
                        .as_object()
                        .unwrap()
                        .keys()
                        .map(String::as_str)
                        .collect::<Vec<_>>(),
                    ["consumed", "limit", "limit_kind"],
                );
                let after = refusal
                    .output_admission_failure()
                    .expect("same native denial");
                assert_eq!(std::ptr::from_ref(after), original_pointer);
                assert_eq!(after, &failure);
                assert!(matches!(after,
                    OutputAdmissionFailure::Work { requested: actual, .. }
                    | OutputAdmissionFailure::OutputBytes { requested: actual, .. }
                    if *actual == requested
                ));
            }
        }
        // Physical allocation remains on the positive canonical/schema/reader
        // path; the owner-form exception never weakens the shared validator.
        let physical = json_of(&OutcomeDocument::from_replay_refusal(
            &ReplayRefusal::WitnessCodec(crate::CauseCodecError::ProofBasisAllocation {
                requested: 4096,
            }),
        ));
        assert_eq!(physical["diagnostics"][0]["code"], "resource_exhausted");
        assert_eq!(physical["diagnostics"][0]["cause"], "allocation-failed");
        assert_eq!(
            physical["diagnostics"][0]["details"],
            json!({"requested": "4096"})
        );
    }

    /// Physical native allocation requests survive each replay carrier; capacity is distinct.
    #[trace("FR-286-AC-21", "FR-286-AC-43")]
    #[test]
    fn replay_native_allocation_details_follow_only_physical_carriers() {
        use filament_exact::ValueFundingError;
        use fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure;
        for refusal in [
            ReplayRefusal::ValueMaterialization(ValueFundingError::Allocation { requested: 4096 }),
            ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: 4096 },
            ReplayRefusal::RuntimeValuePathComparison(
                RuntimeValuePathCompareFailure::ValueFunding(ValueFundingError::Allocation {
                    requested: 4096,
                }),
            ),
        ] {
            assert_eq!(refusal.native_allocation_requested(), Some(4096));
            assert!(refusal.output_admission_failure().is_none());
            let document = json_of(&OutcomeDocument::from_replay_refusal(&refusal));
            assert_eq!(document["operation"], "replay");
            assert_eq!(document["last_stage"], "S8");
            assert_eq!(document["category"], "incomplete");
            assert_eq!(document["result"], Value::Null);
            assert_eq!(document["diagnostics"].as_array().unwrap().len(), 1);
            assert_eq!(document["diagnostics"][0]["code"], "resource_exhausted");
            assert_eq!(document["diagnostics"][0]["cause"], "allocation-failed");
            assert_eq!(document["diagnostics"][0]["locus"], Value::Null);
            assert_eq!(
                document["diagnostics"][0]["details"],
                json!({"requested": "4096"})
            );
            assert_eq!(refusal.native_allocation_requested(), Some(4096));
        }
        for refusal in [
            ReplayRefusal::ValueMaterialization(ValueFundingError::Capacity { requested: 4096 }),
            ReplayRefusal::RuntimeValuePathComparison(
                RuntimeValuePathCompareFailure::ValueFunding(ValueFundingError::Capacity {
                    requested: 4096,
                }),
            ),
        ] {
            assert_eq!(refusal.native_allocation_requested(), None);
            assert!(refusal.output_admission_failure().is_none());
            let document = json_of(&OutcomeDocument::from_replay_refusal(&refusal));
            assert_eq!(document["last_stage"], "S8");
            assert_eq!(document["category"], "incomplete");
            assert_eq!(document["result"], Value::Null);
            assert_eq!(document["diagnostics"][0]["code"], "resource_exhausted");
            assert_eq!(
                document["diagnostics"][0]["cause"],
                "reservation-size-overflow"
            );
            assert_eq!(document["diagnostics"][0]["details"], Value::Null);
            match &refusal {
                ReplayRefusal::ValueMaterialization(ValueFundingError::Capacity { requested })
                | ReplayRefusal::RuntimeValuePathComparison(
                    RuntimeValuePathCompareFailure::ValueFunding(ValueFundingError::Capacity {
                        requested,
                    }),
                ) => assert_eq!(*requested, 4096),
                _ => panic!("the original native capacity refusal remains unchanged"),
            }
        }
    }

    /// FSpec FR-286-AC-21: a refused replay outcome has no result row.
    #[trace("TC-2963", "FR-286-AC-21")]
    #[test]
    fn a_refused_replay_outcome_has_null_result() {
        let refusal = ReplayRefusal::Request(crate::ReplayRequestRefusal::MissingReplayTarget);
        let document = json_of(&OutcomeDocument::from_replay(&Err(refusal)));
        assert_eq!(document["operation"], "replay");
        assert_eq!(document["result"], Value::Null);
    }

    /// An unwriteable replay row is an internal failure with no reached stage; its one
    /// output-failure diagnostic names the failed row, and the result is null.
    #[test]
    fn replay_row_encoding_failure_is_an_unstaged_output_failure_without_partial_result() {
        let result =
            ReplayResult::ProtocolAnalysis(crate::protocol_analysis::ProtocolReplayResult {
                settlement: crate::protocol_analysis::ProtocolReplaySettlement::Reproduced,
            });
        let document = json_of(&OutcomeDocument::from_replay_row(
            &result,
            2,
            Err(crate::result::CauseCodecError::Empty("result row")),
        ));
        assert_eq!(document["category"], "internal-failure");
        assert_eq!(document["last_stage"], Value::Null);
        assert_eq!(document["result"], Value::Null);
        assert_eq!(document["diagnostics"][0]["code"], "output-failure");
        assert_eq!(document["diagnostics"][0]["cause"], "output-failure");
        assert!(
            document["diagnostics"][0]["message"]
                .as_str()
                .expect("diagnostic message")
                .contains("row at position 2"),
            "{document}"
        );
    }

    fn run_source(
        text: &str,
        function: &str,
        cancel: &Cancel,
    ) -> Result<CallOutcome, Box<RunRefusal>> {
        run(crate::RunRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("agent-ix", "test:outcome"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: text.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &Call {
                clocks: Default::default(),
                wire_arguments: Vec::new(),
                canonical_values: false,
                snapshot: None,
                function: function.to_owned(),
                arguments: Vec::new(),
                accounting: default_accounting(1_000_000),
                supplied: Default::default(),
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
                live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
            },
            &ObjectEnvironment::default(),
            cancel,
        ))
    }

    /// FR-286-AC-6: `from_run` over each arm of `spine::run`'s result.
    #[trace("TC-770", "FR-286-AC-6")]
    #[test]
    fn from_run_documents_every_arm() {
        // Completed: the call's document.
        let mut completed = run_source(FIXTURE, "seven", &Cancel::new());
        let document = json_of(
            &OutcomeDocument::from_run(&mut completed, None).expect("completed outcome serializes"),
        );
        assert_eq!(
            document,
            json!({
                "format": "filament-outcome/1",
                "operation": "execute",
                "last_stage": "S6a",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": {"kind": "completed", "value": {"integer": "7"}},
            })
        );
        // Undefined: the call's undefined result.
        let mut undefined = Ok(CallOutcome::Undefined {
            reason: "division-by-zero",
            location: None,
        });
        let document = json_of(
            &OutcomeDocument::from_run(&mut undefined, None).expect("undefined outcome serializes"),
        );
        assert_eq!(document["category"], "undefined");
        assert_eq!(
            document["result"],
            json!({"kind": "undefined", "reason": "division-by-zero"})
        );

        // Refused call: its catalog code and cause as one diagnostic.
        let mut refused = Ok(CallOutcome::Refused(CallRefusal::Family {
            code: CatalogCode::new("ill_typed", "type-mismatch"),
            location: None,
        }));
        let document = json_of(
            &OutcomeDocument::from_run(&mut refused, None).expect("refused outcome serializes"),
        );
        assert_eq!(document["category"], "refusal");
        assert_eq!(document["diagnostics"][0]["code"], "ill_typed");
        assert_eq!(document["diagnostics"][0]["cause"], "type-mismatch");

        // Compile refusal: the stage it reached and its own diagnostic.
        let mut refusal = run_source(ILL_TYPED, "inv", &Cancel::new());
        let Err(boxed) = &refusal else {
            panic!("the source does not type");
        };
        let RunRefusal::Compile(compile) = boxed.as_ref() else {
            panic!("a compile refusal");
        };
        let compile_message = compile.to_string();
        let document =
            json_of(&OutcomeDocument::from_run(&mut refusal, None).expect("refusal serializes"));
        assert_eq!(document["operation"], "execute");
        assert_eq!(document["last_stage"], "S3");
        assert_eq!(document["category"], "refusal");
        assert_eq!(document["artifacts"], json!([]));
        assert_eq!(document["diagnostics"].as_array().map(Vec::len), Some(1));
        assert_eq!(document["diagnostics"][0]["code"], "ill_typed");
        assert_eq!(document["diagnostics"][0]["message"], compile_message);

        // A call-stage refusal: S6a, its code.
        let mut missing = run_source(FIXTURE, "nope", &Cancel::new());
        let document = json_of(
            &OutcomeDocument::from_run(&mut missing, None).expect("missing outcome serializes"),
        );
        assert_eq!(document["last_stage"], "S6a");
        assert_eq!(document["category"], "refusal");
        assert_eq!(document["diagnostics"][0]["code"], "missing_declaration");

        // Fault: internal failure with its catalog code, at no stage.
        let fault = InternalFault::new("call", "broken");
        let code = fault.catalog_code();
        let mut faulted = Err(Box::new(RunRefusal::Fault(fault)));
        let document = json_of(
            &OutcomeDocument::from_run(&mut faulted, None).expect("faulted outcome serializes"),
        );
        assert_eq!(document["category"], "internal-failure");
        assert_eq!(document["last_stage"], Value::Null);
        assert_eq!(document["diagnostics"][0]["code"], code.code());
        assert_eq!(document["diagnostics"][0]["cause"], code.cause());

        // Cancelled: incomplete at no stage, naming the cause.
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let mut cancelled = run_source(FIXTURE, "seven", &cancel);
        assert!(matches!(
            cancelled.as_ref().err().map(AsRef::as_ref),
            Some(RunRefusal::Cancelled(CancelCause::Requested))
        ));
        let document = json_of(
            &OutcomeDocument::from_run(&mut cancelled, None).expect("cancelled outcome serializes"),
        );
        assert_eq!(document["category"], "incomplete");
        assert_eq!(document["last_stage"], Value::Null);
        assert_eq!(document["diagnostics"][0]["code"], "cancelled");
        assert_eq!(document["diagnostics"][0]["cause"], "requested");

        // A driver's unbuilt engine: `unimplemented_capability`, not
        // `unsupported_construct`, unsupported, no stage, exit 21.
        let driver = OutcomeDocument::new(Operation::Execute, None, Category::Unsupported)
            .with_diagnostics(vec![OutcomeDiagnostic::new(
                None,
                Code::UnimplementedCapability.as_str(),
                None,
                "the AOT engine is not built",
            )]);
        assert_eq!(
            Code::UnimplementedCapability.category(),
            Category::Unsupported
        );
        assert_eq!(Code::UnimplementedCapability.category().exit_code(), 21);
        assert_eq!(driver.category().exit_code(), 21);
        let document = json_of(&driver);
        assert_eq!(document["category"], "unsupported");
        assert_eq!(document["last_stage"], Value::Null);
        assert_eq!(
            document["diagnostics"][0]["code"],
            "unimplemented_capability"
        );
    }

    /// FR-663 (TC-1746): the pointer of a snapshot refusal is its
    /// document-spelled `path` member, which resolves in the document.
    #[trace("FR-663-AC-3")]
    #[test]
    fn a_snapshot_locus_pointer_resolves_in_the_document() {
        use filament_semantic_value::admission::{AdmissionRecord, PathStep};
        let document = json!({"populations": [{"objects": [{"fields": {
            "reach": {"set": [{"n": 1}, {"n": 1}]},
            "total": {"record": {"type": "T", "fields": {"a": 1}}},
        }}]}]});
        let reference = fsl_semantics::model::observation::DocumentRef {
            authority: "test".to_owned(),
            identity: "current".to_owned(),
        };
        let field = |name: &str| PathStep::Field(name.to_owned());
        let prefix = || {
            vec![
                field("populations"),
                PathStep::Index(0),
                field("objects"),
                PathStep::Index(0),
                field("fields"),
            ]
        };
        let pointer_of = |below: Vec<PathStep>, spelled: Option<&str>| {
            let mut path = prefix();
            path.extend(below);
            let record = AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", "duplicate-member"),
                fields: spelled
                    .map(|spelled| BTreeMap::from([("path", spelled.to_owned())]))
                    .unwrap_or_default(),
                path,
                kernel: None,
            };
            match snapshot_admission_locus(&record, &reference, None) {
                Some(OutcomeLocus::Document { pointer, .. }) => pointer,
                other => panic!("a document locus, not {other:?}"),
            }
        };
        // The typed steps of a duplicate at element 1 of a set are `[1]`; the
        // pointer is the document-spelled `path` member.
        let duplicate = pointer_of(
            vec![field("reach"), PathStep::Index(1)],
            Some("/populations/0/objects/0/fields/reach/set/1"),
        );
        assert_eq!(duplicate, "/populations/0/objects/0/fields/reach/set/1");
        assert_eq!(document.pointer(&duplicate), Some(&json!({"n": 1})));
        // A refusal with no `path` member is located by its typed steps.
        let typed = pointer_of(vec![field("total")], None);
        assert_eq!(typed, "/populations/0/objects/0/fields/total");
        assert!(document.pointer(&typed).is_some());
    }

    /// FR-286-AC-40: each of the nine `selection` kinds has its table row
    /// and no other, and the row of no `selection` stays for the one defensive
    /// producer.
    #[trace("TC-3203", "FR-286-AC-40")]
    #[test]
    fn each_selection_kind_has_its_own_hint_row() {
        let table = [
            (
                hint::MissingSelection::Model,
                "model",
                "Supply the model in the request's models member, or with --model <identity>=<file> on fsl check.",
            ),
            (
                hint::MissingSelection::Library,
                "library",
                "Supply the library in the request's libraries member, or with --library <identity>=<file> on fsl check.",
            ),
            (
                hint::MissingSelection::SiblingUnit,
                "sibling-unit",
                "Supply the imported unit as a library, not as a sibling unit.",
            ),
            (
                hint::MissingSelection::UnimportedLibrary,
                "unimported-library",
                "Call a function of a library that the unit imports directly, or add the import.",
            ),
            (
                hint::MissingSelection::FunctionOwner,
                "function-owner",
                "Name a function_owner that the program imports directly, or add the import.",
            ),
            (
                hint::MissingSelection::ByteProvision,
                "byte-provision",
                "Add a byte_provision entry for the named source to the replay request.",
            ),
            (
                hint::MissingSelection::ExtensionDefinition,
                "extension-definition",
                "Add the selected extension's definition to the request's extensions member, or remove the selection.",
            ),
            (
                hint::MissingSelection::Source,
                "source",
                "Add the named source to the source provision the analyze call supplies.",
            ),
            (
                hint::MissingSelection::PackageReference,
                "package-reference",
                "Supply the domain package or library that the package names, in the request's models or libraries member.",
            ),
        ];
        assert_eq!(table.map(|(kind, _, _)| kind), hint::MissingSelection::ALL);
        for (kind, name, text) in table {
            assert_eq!(kind.as_str(), name);
            assert_eq!(
                hint::hint_for(Code::MissingImport, Some("missing-selection"), Some(name)),
                Some(text)
            );
            let diagnostic = OutcomeDiagnostic::new(
                Some("missing-selection"),
                Code::MissingImport.as_str(),
                None,
                "missing",
            )
            .with_selection(Some(kind));
            let wire = assert_diagnostic_valid(&diagnostic);
            assert_eq!(wire["selection"], name, "{wire}");
            assert_eq!(wire["hint"], text, "{wire}");
        }
        assert_eq!(
            hint::hint_for(Code::MissingImport, Some("missing-selection"), None),
            Some("Import the package that supplies the selected name.")
        );
        assert_eq!(
            hint::hint_for(
                Code::MissingImport,
                Some("missing-selection"),
                Some("other")
            ),
            None
        );
    }

    /// FR-286-AC-40: the extension-definition producer writes its kind and
    /// hint, and plugin replay's defensive `UnresolvedDependency` writes no
    /// `selection` and the pair's catalog hint.
    #[trace("TC-3199", "TC-3203", "FR-286-AC-40")]
    #[test]
    fn extension_producer_carries_its_kind_and_the_defensive_producer_none() {
        use filament_semantic_value::selection::DefinitionRef;
        use fsl_semantics::library::extension::ExtensionRefusal;

        let refusal = CompileRefusal::Extension(ExtensionRefusal::MissingDependency {
            dependent: DefinitionRef::new("agent-ix", "ext.a").unwrap(),
            dependency: DefinitionRef::new("agent-ix", "ext.gone").unwrap(),
        });
        let wire = assert_diagnostic_valid(&OutcomeDiagnostic::from_compile_refusal(&refusal));
        assert_eq!(wire["code"], "missing_import", "{wire}");
        assert_eq!(wire["cause"], "missing-selection", "{wire}");
        assert_eq!(wire["selection"], "extension-definition", "{wire}");
        assert_eq!(
            wire["hint"],
            "Add the selected extension's definition to the request's extensions member, or remove the selection.",
            "{wire}"
        );

        let defensive = crate::PluginReplayRefusal::UnresolvedDependency {
            identity: "test/lib".to_owned(),
        }
        .diagnostic(0);
        let wire = assert_diagnostic_valid(&defensive);
        assert_eq!(wire["code"], "missing_import", "{wire}");
        assert_eq!(wire["cause"], "missing-selection", "{wire}");
        assert_eq!(wire.get("selection"), None, "{wire}");
        assert_eq!(
            wire["hint"], "Import the package that supplies the selected name.",
            "{wire}"
        );
    }

    /// FR-286-AC-40: only the `missing_import`/`missing-selection` pair carries
    /// a `selection`; any other diagnostic is left as built.
    #[trace("TC-3203", "FR-286-AC-40")]
    #[test]
    fn a_selection_is_written_only_on_the_missing_selection_pair() {
        for (cause, code) in [
            (Some("invalid-value"), "missing_import"),
            (None, "missing_import"),
            (Some("missing-selection"), "ill_typed"),
        ] {
            let built = OutcomeDiagnostic::new(cause, code, None, "m");
            let marked = built
                .clone()
                .with_selection(Some(hint::MissingSelection::Model));
            assert_eq!(marked, built, "{code}/{cause:?}");
            assert_eq!(marked.selection, None);
        }
        let pair = OutcomeDiagnostic::new(Some("missing-selection"), "missing_import", None, "m");
        assert_eq!(pair.clone().with_selection(None), pair);
    }
}

/// FR-286's physical native allocation payload, using the original expression
/// location codec without inventing source regions or configured limits.
#[implements("FR-286-AC-43")]
pub fn native_allocation_details(
    requested: usize,
    location: Option<&ExpressionLocation>,
) -> serde_json::Map<String, serde_json::Value> {
    let mut details = serde_json::Map::from_iter([(
        "requested".to_owned(),
        serde_json::Value::String(requested.to_string()),
    )]);
    if let Some(location) = location {
        details.insert(
            "location".to_owned(),
            crate::result::expression_location_json(location),
        );
    }
    details
}

#[cfg(test)]
mod shared_recording_publication_tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::sync::Arc;

    // These are existing wire-owner values for representation checks. They
    // establish no native coverage, provenance or summary eligibility.
    fn raw() -> Arc<ProtocolConformanceOutput> {
        Arc::new(ProtocolConformanceOutput {
            obligations: vec![ConformanceObligationOutput {
                obligation: json!({"kind":"compensation","node":"Pay::Refund"}),
                verdict: "satisfied".into(),
                cause: None,
                basis: "observed".into(),
                witness: Some(json!([1, 4, 5])),
                attempt_outcomes: Some(vec![ConformanceAttemptOutcomeOutput {
                    observation: 4,
                    outcome: "successful".into(),
                }]),
                violations: vec![],
                awaiting: vec![],
            }],
            closure: ConformanceClosureOutput {
                state: "open".into(),
                premises: vec![],
                producer: "recording".into(),
            },
            global: None,
            instance_recovery: None,
            max_messages: None,
            projections: None,
            recording: Some(ConformanceRecordingIdentity {
                authority: "test".into(),
                identity: "recording".into(),
            }),
            replay: None,
            prefixes: None,
        })
    }

    fn summaries() -> Arc<Vec<ConformanceInstanceRecoveryOutput>> {
        Arc::new(vec![ConformanceInstanceRecoveryOutput {
            instance: fsl_foundation::WorkflowInstanceKey::try_new(
                "test/runtime".into(),
                vec![0, 255, 128],
            )
            .unwrap(),
            outcome: ConformanceRecoveryOutcome::Recovered,
        }])
    }

    #[test]
    #[trace("FR-990-AC-19", "FR-1052-AC-9")]
    fn shared_prefix_publication_borrows_original_rows_and_matches_ordinary_proof_policy() {
        let raw_output = raw();
        let summaries = summaries();
        let terminal = TerminalRecord::proved(
            RequestIndex::new(0),
            fsl_foundation::BackendId::new("test"),
            1,
        );
        let prefix = SharedConformancePrefixOutput::from_terminal(
            6,
            Arc::clone(&raw_output),
            &terminal,
            None,
            None,
            Some(Arc::clone(&summaries)),
        )
        .unwrap();
        assert!(Arc::ptr_eq(&prefix.raw, &raw_output));
        assert!(Arc::ptr_eq(prefix.summaries.as_ref().unwrap(), &summaries));
        let ordinary_prefix = ConformancePrefixOutput {
            observations: 6,
            label: "proved".into(),
            obligations: raw_output.obligations.clone(),
            cause: None,
            diagnostic: None,
            instance_recovery: Some(summaries.as_ref().clone()),
        };
        assert_eq!(
            serde_json::to_value(&prefix).unwrap(),
            serde_json::to_value(&ordinary_prefix).unwrap()
        );
        let global = ConformanceGlobalOutput {
            label: "proved".into(),
            basis: "closed-scope".into(),
            complete: true,
            cause: None,
        };
        let mut shared = SharedRecordingOutput::try_new(Arc::clone(&raw_output))
            .unwrap()
            .with_complete_metadata(Arc::new(global.clone()), Arc::clone(&summaries))
            .with_prefixes(Arc::new(vec![prefix]));
        assert!(std::ptr::eq(
            shared.prefixes().unwrap()[0].output(),
            raw_output.as_ref()
        ));
        let mut ordinary = Arc::try_unwrap(raw()).expect("the ordinary fixture owns its rows");
        ordinary.global = Some(global);
        ordinary.instance_recovery = Some(summaries.as_ref().clone());
        ordinary.prefixes = Some(vec![ordinary_prefix]);
        assert_eq!(
            serde_json::to_value(&shared).unwrap(),
            serde_json::to_value(&ordinary).unwrap()
        );
        shared.withhold_proofs();
        ordinary.withhold_proofs();
        assert_eq!(
            serde_json::to_value(&shared).unwrap(),
            serde_json::to_value(&ordinary).unwrap()
        );
        assert_eq!(shared.global_label(), Some("inconclusive"));
        assert_eq!(shared.global_basis(), Some("unsettled"));
        assert_eq!(shared.global_complete(), Some(false));
        assert_eq!(shared.global_cause(), Some(PROOF_NOT_CERTIFIED_KIND));
        assert_eq!(
            serde_json::to_value(shared.raw_only()).unwrap(),
            serde_json::to_value(raw_output.as_ref()).unwrap()
        );
    }

    #[test]
    #[trace("FR-990-AC-19")]
    fn shared_prefix_uses_original_disposition_and_rejects_contradictory_summary_metadata() {
        let raw = raw();
        let catalog = filament_semantic_value::catalog::CatalogCode::new(
            "invalid_runtime_input",
            "invalid-value",
        );
        let detail = json!({"member":"recording.lifecycle"})
            .as_object()
            .unwrap()
            .clone();
        let terminal = TerminalRecord::disposition_invalid_request(
            RequestIndex::new(0),
            catalog,
            detail.clone(),
        );
        let diagnostic = ItemDiagnostic {
            code: catalog.code(),
            cause: catalog.cause(),
            detail: ItemDiagnosticDetail::Ordinary(detail),
        };
        let prefix = SharedConformancePrefixOutput::from_terminal(
            3,
            Arc::clone(&raw),
            &terminal,
            Some(Box::new(ItemCause::kind(
                crate::proof_result::ProofRefusalCause::InvalidInput.as_str(),
            ))),
            Some(diagnostic.clone()),
            None,
        )
        .unwrap();
        let wire = serde_json::to_value(&prefix).unwrap();
        assert!(wire.get("label").is_none());
        assert!(wire.get("cause").is_none());
        assert!(wire.get("instance_recovery").is_none());
        assert_eq!(
            wire["diagnostic"],
            serde_json::to_value(&diagnostic).unwrap()
        );
        assert_eq!(
            wire["obligations"],
            serde_json::to_value(&raw.obligations).unwrap()
        );
        assert!(SharedConformancePrefixOutput::from_terminal(
            3,
            raw,
            &terminal,
            None,
            Some(diagnostic),
            Some(summaries())
        )
        .is_none());

        let catalog = filament_semantic_value::catalog::CatalogCode::new(
            "invalid_runtime_input",
            "missing-member",
        );
        let terminal = TerminalRecord::declined_with(
            RequestIndex::new(0),
            fsl_foundation::BackendId::new("test"),
            crate::proof_result::ProofRefusalCause::IncompleteInput,
            crate::proof_result::DeclineCode::Fsl(Code::InvalidRuntimeInput),
            catalog,
        );
        let cause = Box::new(ItemCause {
            code: Some(Code::InvalidRuntimeInput.as_str().to_owned()),
            ..ItemCause::kind(crate::proof_result::ProofRefusalCause::IncompleteInput.as_str())
        });
        let diagnostic = ItemDiagnostic {
            code: catalog.code(),
            cause: catalog.cause(),
            detail: ItemDiagnosticDetail::Ordinary(serde_json::Map::new()),
        };
        let expected_cause = serde_json::to_value(&cause).unwrap();
        let expected_diagnostic = serde_json::to_value(&diagnostic).unwrap();
        let prefix = SharedConformancePrefixOutput::from_terminal(
            2,
            self::raw(),
            &terminal,
            Some(cause),
            Some(diagnostic),
            None,
        )
        .unwrap();
        let wire = serde_json::to_value(prefix).unwrap();
        assert_eq!(wire["label"], "declined");
        assert_eq!(wire["cause"], expected_cause);
        assert_eq!(wire["diagnostic"], expected_diagnostic);
        assert!(wire.get("instance_recovery").is_none());
        assert!(SharedConformancePrefixOutput::from_terminal(
            2,
            self::raw(),
            &terminal,
            None,
            None,
            Some(summaries()),
        )
        .is_none());
    }
}
