// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286 (ADR-029 CB-4): the typed outcome data for every FSL lifecycle
//! operation. The command edge owns its `filament-outcome/1` encoding.
//!
//! A driver writes a document with a constructor over the operation's own
//! outcome ([`OutcomeDocument::from_parse`], [`OutcomeDocument::from_format`],
//! [`OutcomeDocument::from_check`],
//! [`OutcomeDocument::from_package`],
//! [`OutcomeDocument::from_replay`]), or, for the operations whose outcome
//! types live above this crate (`prove`, `analyze`, `monitor`), with
//! [`OutcomeDocument::settled`] over their items. The command edge writes the
//! same document bytes for one request (FSpec FR-300-AC-3).
//!
//! The document is a typed value, so its members are the types below, not keys
//! inserted by hand. Every
//! cause spelling is its typed cause's own. A proof item's label type has no
//! `undefined` member, so an undefined claim evaluation can only be written as
//! a `refuted` item with the `undefined-evaluation` cause and category
//! violation; the label `undefined` appears only as the category of a
//! non-proof evaluation outcome such as `execute`.

use self::diagnostic::{
    native_allocation_details, ItemDiagnostic, OutcomeDiagnostic, RecordingDiagnostic,
    RecordingDocumentDiagnostics,
};
use self::label::{undefined_reason, ItemLabel, Operation, ResultLimit};
#[cfg(test)]
use self::label::{OUTCOME_FORMAT, OUTCOME_SCHEMA_1};
use self::locus::{OutcomeLocus, WireLocus, WireNode};
use self::statistical_wire::statistical_verdict_wire;
use self::wire_values::StateGraphInstance;
use fsl_foundation::budget::{DiagnosticReadContext, OutputAdmission};
use fsl_foundation::expression_location_wire::ExpressionLocationWire;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::node_wire::OwnedJson;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::model_check::bound::verdict::UndecidedCauseExt as _;
use fsl_replay_base::outcome::accounting;
use fsl_replay_base::outcome::accounting::ItemAccountingExt as _;
pub(crate) use fsl_replay_base::outcome::diagnostic;
use fsl_replay_base::outcome::diagnostic::ItemDiagnosticDetail;
use fsl_replay_base::outcome::diagnostic::OutcomeDiagnosticExt as _;
use fsl_replay_base::outcome::diagnostic::RecordingDiagnosticExt as _;
use fsl_replay_base::outcome::diagnostic::RecordingDocumentDiagnosticsExt as _;
pub(crate) use fsl_replay_base::outcome::label;
pub(crate) use fsl_replay_base::outcome::locus;
use fsl_replay_base::outcome::locus::hex_bytes;
use fsl_replay_base::outcome::locus::WireLocusExt as _;
use fsl_replay_base::outcome::locus::WireNodeExt as _;
pub(crate) use fsl_replay_base::outcome::wire_values;
use fsl_replay_base::proof_result::axes::OutcomeAxes;
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;
use fsl_replay_base::proof_result::IncompleteCauseExt as _;
use fsl_replay_base::proof_result::RetainedUncertifiedProofExt as _;
use fsl_replay_base::proof_result::SharedOutput;
use fsl_replay_base::reference_codec::ReferenceOutput;
use fsl_replay_base::refinement::vocabulary::ProtocolSystemsRefusal;
use fsl_replay_base::request::ReplayRequestRefusal;
use fsl_replay_base::result::incomplete_fields_json;
use fsl_replay_base::result::runtime_value_path_json;
use fsl_replay_base::result::terminal_data::{ExactRational, IncompleteCause, ModelCheckLimit};
use fsl_replay_base::result::CauseCodecError;
use fsl_replay_base::shared_wire::diagnostic::DiagnosticReadError;
use fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail;
use fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream;
pub(crate) use fsl_replay_base::statistical::wire as statistical_wire;
use fsl_replay_certificate_check::execute::refusal::ReplayAllocation;
use fsl_replay_certificate_check::model_check::replay::native_wire::clone_recording_read_json;
use fsl_replay_certificate_check::model_check::replay::native_wire::project_native_protocol_output;
use fsl_replay_settle::recording_accounting;
use fsl_replay_spine::spine::call::RunRefusalExt as _;
use fsl_replay_spine::spine::temporal_verdict::SharedWindowEvaluationExt as _;
pub(crate) use locus::snapshot_admission_locus;

use filament_semantic_value::catalog::CatalogCoded;
#[cfg(test)]
use fsl_replay_base::outcome::attempt_outcome::ConformanceAttemptOutcomeOutput;
pub(crate) use fsl_replay_base::outcome::counterexample;
#[cfg(test)]
use fsl_replay_base::outcome::recording::read_recording_result_entry;
use fsl_replay_base::outcome::recording_header;
use fsl_replay_base::outcome::recording_header::{
    RecordingHeaderDetail, RecordingHeaderScalar, RecordingHeaderValue,
};
pub(crate) use fsl_replay_base::outcome::recording_vocabulary;
use fsl_replay_base::outcome::schema::outcome_schema;
#[cfg(test)]
use recording_vocabulary::{
    ConformanceClosureOutput, ConformanceMessageBoundOutput, ConformanceProjectionOutput,
    ConformanceRecordingIdentity, ConformanceRecoveryOutcome, ConformanceReplayOutput,
    RecordingResultCause,
};
use recording_vocabulary::{
    ConformanceGlobalOutput, ConformanceInstanceRecoveryOutput, ConformanceObligationOutput,
    OutcomeReadError, ProtocolConformanceFrame, PublishedGlobal, PublishedPrefix,
    PublishedRecording, RecordingConformanceOutput,
};
mod proof_basis_funding;
mod refinement_replay;
#[cfg(test)]
use counterexample::task_source_transition_wire;
use counterexample::CounterexampleWireError;
#[cfg(test)]
use fsl_replay_base::outcome::hint;
pub use refinement_replay::{RefinementReplayOutput, RefinementReplayTarget};

use filament_exact::{CancelCause, Needed, Stop, StorageLease};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::location::ExpressionLocation;
use fsl_cst::format::FormatRefusal;
use fsl_foundation::diagnostic::{Code, StageFailure, Staged, Stopped};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_foundation::RequestIndex;
use fsl_replay_base::proof_result::solver_basis::BoundDimension;
use fsl_replay_spine::spine::native_result::wire::stop_limit_name;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use serde::ser::SerializeStruct;
use serde::{Deserialize, Serialize, Serializer};
use std::collections::{BTreeMap, BTreeSet};

use filament_semantic_value::fairness::PropertyForm;
use fsl_replay_base::model_check::bound::verdict::Decision;
use fsl_replay_base::model_check::state_graph::WitnessSource;
use fsl_replay_base::outcome::spine_stage::SpineStage;
use fsl_replay_base::proof_result::certificate_rule::CertificateRule;
use fsl_replay_base::proof_result::settling::{proof_source, take_load_buffering_diagnostics};
use fsl_replay_base::proof_result::verdict_label::ResultLabel;
use fsl_replay_base::proof_result::{
    Certification, CrossCheck, CrossCheckVerdict, DeclineCode, InconclusiveCause, InstanceBound,
    ProofBasis, ReportedInconclusiveCause, SettlementBasis, StaleIdentity, SymmetryBrokenCause,
    TerminalValue, UnavailabilityCause, WeakAccessFailure, PROOF_NOT_CERTIFIED_KIND,
};
use fsl_replay_base::result::wire::temporal::ReasonWire;
use fsl_replay_base::result::{DisagreementCause, ReplayResult};
use fsl_replay_base::shared_wire::{LocatedReason, StateLocus, TransitionIdentity};
use fsl_replay_base::statistical::verdict::StatisticalVerdict;
use fsl_replay_clause::spine::clause::{ClauseDisposition, ClauseRunReport};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_replay_settle::TerminalRecord;
use fsl_replay_spine::spine::front_end_report::{
    cancelled_diagnostic, fault_diagnostic, front_end_failure_report, FrontEndReport,
};
use fsl_replay_spine::spine::native_result::item_record;
use fsl_replay_spine::spine::{
    classify_clause_run, CallOutcome, CallRefusal, CheckedUnit, CompileRefusal, EmittedUnit,
    FrontEndFailure, ParsedUnitSource, RunRefusal, TemporalUndefinedCause, TemporalVerdict,
};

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

/// Why a clause run is not an outcome item.
#[derive(Debug, thiserror::Error)]
pub enum ClauseRunNotAnItem {
    /// The run's category has no item: an evaluator fault fails the whole
    /// request (FR-283), and no clause run settles inconclusive.
    #[error("a clause run of category {} is not an outcome item", .0.as_str())]
    Category(Category),
    /// The run's clause-run record could not be written.
    #[error("the clause-run record could not be written: {0}")]
    Record(#[source] Box<fsl_replay_spine::spine::NativeRunResultError>),
}

impl From<fsl_replay_spine::spine::NativeRunResultError> for ClauseRunNotAnItem {
    fn from(error: fsl_replay_spine::spine::NativeRunResultError) -> Self {
        Self::Record(Box::new(error))
    }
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
    CauseProjection(#[from] CauseCodecError),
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
    ObligationIdentity(fsl_package_base::ObligationIdentityError),
    /// The wire value could not be serialized.
    Json(serde_json::Error),
}

impl From<fsl_package_base::ObligationIdentityError> for CertificateIdentityWireError {
    fn from(error: fsl_package_base::ObligationIdentityError) -> Self {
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
    let identity = fsl_package::ObligationIdentity::from_claim_occurrence(claim)?;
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

fn undefined_detail_matches(reason: &str, has_detail: bool) -> bool {
    (reason == "malformed-number") == has_detail
}

/// The typed cause an item's terminal record carries: its FR-331 spelling in
/// `kind`, and the members that spelling names.
#[derive(Debug, Serialize)]
pub struct ItemCause {
    #[serde(skip_serializing_if = "Option::is_none")]
    kind: Option<&'static str>,
    /// The native clause writer's portable stop, with typed occurrences.
    #[serde(skip_serializing_if = "Option::is_none")]
    stop: Option<Box<serde_json::Value>>,
    /// The first unpaid source-use producer position for a settled limit stop.
    #[serde(skip_serializing_if = "Option::is_none")]
    producer_locus: Option<fsl_replay_base::result::terminal_data::ProducerLocusWire>,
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
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<MalformedNumberDetail>,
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
    /// The horizon's `{numerator, denominator}` wire, written from its
    /// already spelled parts.
    horizon: Option<serde_json::Value>,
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
    certificate_at: Option<fsl_replay_base::proof_result::SharedCertificateLocus>,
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
    lower: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    upper: Option<serde_json::Value>,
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
    failures: Option<Vec<WeakAccessFailure>>,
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
    Backend(ReferenceOutput),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
enum VerdictOutput {
    Native(serde_json::Value),
    Instance(StateGraphInstance),
    Backend(ReferenceOutput),
}

#[derive(Clone, Debug, Serialize)]
#[serde(untagged)]
enum ProofBasisOutput {
    Funded(
        #[serde(serialize_with = "serialize_funded_proof_basis")]
        SharedOutput<proof_basis_funding::FundedBasis>,
    ),
    SharedSource(
        #[serde(serialize_with = "serialize_shared_proof_basis")] SharedOutput<TerminalValue>,
    ),
    Backend(ReferenceOutput),
    /// A context-free projection whose copy the fixed serde context stopped.
    /// The stop is carried to the writer, which fails with it.
    Stopped(
        #[serde(serialize_with = "serialize_stopped_proof_basis")] std::sync::Arc<CauseCodecError>,
    ),
}

enum BasisPreparation {
    Legacy,
    Funded(Option<ProofBasisOutput>),
}

impl BasisPreparation {
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn for_record<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        wire: &WireLimits<'_>,
    ) -> Result<Self, CauseCodecError> {
        let owned = match record.value() {
            TerminalValue::Proved { basis, .. }
                if ItemLabel::of(record.value()) == ItemLabel::Proved
                    && record.backend_basis().is_none()
                    && proof_source(record).is_none() =>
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
                .map(|basis| proof_basis_funding::project(basis, wire))
                .transpose()?,
        ))
    }

    fn take_or_legacy(&mut self, basis: &ProofBasis) -> ProofBasisOutput {
        match self {
            Self::Legacy => proof_basis_funding::project_native(basis)
                .unwrap_or_else(|stop| ProofBasisOutput::Stopped(std::sync::Arc::new(stop))),
            Self::Funded(prepared) => prepared
                .take()
                .expect("the funded canonical builder prepared this owned proof basis"),
        }
    }
}

fn serialize_funded_proof_basis<S: serde::Serializer>(
    basis: &SharedOutput<proof_basis_funding::FundedBasis>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    basis.as_ref().as_ref().serialize(serializer)
}

/// Fail the writer with the stop that ended a context-free basis copy.
fn serialize_stopped_proof_basis<S: serde::Serializer>(
    stop: &std::sync::Arc<CauseCodecError>,
    _serializer: S,
) -> Result<S::Ok, S::Error> {
    Err(serde::ser::Error::custom(stop))
}

/// Reuse the native basis serializer while borrowing its admitted source.
#[implements("FSpec-FR-331-AC-87", "FR-1052-AC-5")]
fn serialize_shared_proof_basis<S: serde::Serializer>(
    source: &SharedOutput<TerminalValue>,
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
            stop: None,
            producer_locus: None,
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
            detail: None,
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
                fsl_replay_base::result::expression_location_json(location),
            )),
            cause: Some(cause.into()),
            ..Self::kind("undefined-evaluation")
        }
    }

    fn with_malformed_number_detail(mut self, detail: Option<MalformedNumberDetail>) -> Self {
        self.detail = detail;
        self
    }

    #[cfg(test)]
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
                // Two decimal strings: writing them into a JSON value cannot fail.
                item.horizon = serde_json::to_value(horizon).ok();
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
    /// The original lower endpoint's `{numerator, denominator}` object.
    pub fn lower(&self) -> Option<&serde_json::Value> {
        self.lower.as_ref()
    }
    /// The original upper endpoint's `{numerator, denominator}` object.
    pub fn upper(&self) -> Option<&serde_json::Value> {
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

/// The storage leases a prepared owner holds from the original native
/// operation while the bytes they reserved stay live.
#[derive(Debug, Default)]
struct HeldStorage(Option<filament_exact::StorageLease>);

impl HeldStorage {
    /// Keep `lease` with the leases already held.
    fn hold(
        &mut self,
        lease: filament_exact::StorageLease,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        match &mut self.0 {
            None => {
                self.0 = Some(lease);
                Ok(())
            }
            Some(held) => held.merge(lease).map_err(|_| {
                NativeProtocolPrefixRefusal::Fault("one native owner's storage leases merge")
            }),
        }
    }
}

/// An allocation refusal of `requested` bytes, as the producer prefix reports it.
fn allocation_refusal(requested: usize) -> NativeProtocolPrefixRefusal {
    NativeProtocolPrefixRefusal::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
        fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
    ))
}

/// The producer-owned native protocol owner a prepared value reserves from:
/// the original operation's system and budget under the route's bounds.
struct NativeOwner<'o, 's, M: fsl_eval::simulation::protocol::MemoryModel> {
    system: &'o fsl_eval::simulation::protocol::ProtocolSystem<'s, M>,
    original: &'o fsl_eval::simulation::model::ReferenceBudget,
    bounds: &'o filament_exact::Bounds,
    locus: filament_contract_model::NativeJoinLocus,
}

impl<M: fsl_eval::simulation::protocol::MemoryModel> NativeOwner<'_, '_, M> {
    /// Observe the owner's visit denial, cancellation and deadline.
    fn work(&self) -> Result<(), NativeProtocolPrefixRefusal> {
        fsl_replay_engine::protocol_analysis::admit_native_protocol_work(
            self.system,
            self.original,
            self.bounds,
            self.locus,
        )
    }

    /// Reserve `bytes` before the allocation they pay for, and hold the lease.
    fn reserve(
        &self,
        held: &mut HeldStorage,
        bytes: usize,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        let lease = fsl_replay_engine::protocol_analysis::reserve_native_protocol_storage(
            self.system,
            self.original,
            self.bounds,
            bytes,
            self.locus,
        )?;
        held.hold(lease)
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
    /// The leases of the buffers above, held until the preparation is used.
    _storage: HeldStorage,
}

/// The document identity and source paths for one recording diagnostic.
#[derive(Clone, Copy, Debug)]
pub struct RecordingDocumentDiagnosticLocation<'a> {
    /// The authority label used to form the document's [`RawSourceRef`].
    pub authority: &'a str,
    /// The identity label used to form the document's [`RawSourceRef`].
    pub identity: &'a str,
    /// The document-relative recording path, when one is available.
    pub recording_path: Option<&'a str>,
    /// The invocation-relative selection path, when one is available.
    pub invocation_path: Option<&'a str>,
}

impl RecordingDocumentDiagnosticStorage {
    /// Reserve bounded storage for a document diagnostic before native work begins.
    #[implements("FR-895-AC-58", "FR-990-AC-20")]
    pub fn prepare<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        bounds: &filament_exact::Bounds,
        location: RecordingDocumentDiagnosticLocation<'_>,
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, NativeProtocolPrefixRefusal> {
        let owner = NativeOwner {
            system,
            original,
            bounds,
            locus,
        };
        let mut storage = HeldStorage::default();
        let mut own = |text: &str| -> Result<String, NativeProtocolPrefixRefusal> {
            owner.work()?;
            owner.reserve(&mut storage, text.len())?;
            let mut owned = String::new();
            owned
                .try_reserve_exact(text.len())
                .map_err(|_| allocation_refusal(text.len()))?;
            owned.push_str(text);
            Ok(owned)
        };
        let document = RawSourceRef::new(own(location.authority)?, own(location.identity)?)
            .map_err(|_| {
                NativeProtocolPrefixRefusal::Fault("original recording reference was not admitted")
            })?;
        let recording_path = location.recording_path.map(&mut own).transpose()?;
        let invocation_path = location.invocation_path.map(&mut own).transpose()?;
        let message = own("recording lifecycle evidence")?;
        owner.reserve(&mut storage, pointer_capacity)?;
        let mut pointer = String::new();
        pointer
            .try_reserve_exact(pointer_capacity)
            .map_err(|_| allocation_refusal(pointer_capacity))?;
        owner.reserve(&mut storage, std::mem::size_of::<OutcomeDiagnostic>())?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(1)
            .map_err(|_| allocation_refusal(std::mem::size_of::<OutcomeDiagnostic>()))?;
        owner.reserve(
            &mut storage,
            std::mem::size_of::<std::sync::OnceLock<Vec<OutcomeDiagnostic>>>()
                + 2 * std::mem::size_of::<usize>(),
        )?;
        Ok(Self {
            document,
            recording_path,
            invocation_path,
            pointer,
            message,
            values,
            cell: std::sync::Arc::new(std::sync::OnceLock::new()),
            _storage: storage,
        })
    }
    /// Finalize the diagnostic against its document or selection path.
    /// Returns `None` when the diagnostic lacks a usable pointer or exceeds the reserved capacity.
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
        Some(diagnostic::prepared_document(self.cell))
    }
}

/// One requested item of a `prove`, `analyze` or `monitor` outcome: its
/// terminal record and its category.
#[derive(Debug, Serialize)]
#[serde(bound(serialize = "D: ProjectedDiagnosticEncoding"))]
pub struct OutcomeItem<D = RecordedDiagnosticStream> {
    request_index: usize,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    selection: Option<Box<UnsupportedSelection>>,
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
    #[serde(skip_serializing_if = "recording_accounting::OutcomeAccounting::is_empty")]
    accounting: recording_accounting::OutcomeAccounting,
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

    /// The bound stop of a state-graph run, written as FR-286's
    /// `limit_reached`.
    #[serde(
        rename = "limit_reached",
        serialize_with = "serialize_optional_reached_limit",
        skip_serializing_if = "Option::is_none"
    )]
    stop: Option<StopRecord>,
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
    /// The members a refuted state clause read, each with its observed value,
    /// when the report holds no separating witness: `[{member, value}]`.
    #[serde(skip_serializing_if = "Option::is_none")]
    member_reads: Option<serde_json::Value>,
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
    axes: Option<OutcomeAxes>,
    /// The same settled native owner, shared without copying its ledger.
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    correction: Option<ClauseCorrectionOutput>,
    /// The FR-990 per-obligation, closure and global conformance result.
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    protocol_conformance: Option<ProtocolConformanceOutput>,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    shared_recording_output: Option<SharedRecordingOutput>,
    #[serde(serialize_with = "category_str")]
    category: Category,
    #[serde(skip)]
    cause_storage: Option<StorageLease>,
}

#[derive(Debug)]
struct ClauseCorrectionOutput(std::sync::Arc<fsl_replay_clause::spine::clause::CorrectionRecord>);

impl Serialize for ClauseCorrectionOutput {
    #[implements("FR-286-AC-46")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let record = &self.0;
        let mut item = serializer.serialize_struct("ClauseCorrection", 5)?;
        item.serialize_field("result_identity", &record.result_identity)?;
        item.serialize_field("input_identity", &record.input_identity)?;
        item.serialize_field("relation", &ClauseRelationOutput(&record.relation))?;
        item.serialize_field("lineage", &record.lineage)?;
        item.serialize_field("evidence_ledger", &record.ledger)?;
        item.end()
    }
}

struct ClauseRelationOutput<'a>(&'a fsl_replay_spine::spine::evidence_ledger::RunRelation);

impl Serialize for ClauseRelationOutput<'_> {
    #[implements("FR-286-AC-46")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        match self.0.predecessor() {
            None => serializer.serialize_str(self.0.kind()),
            Some(previous) => {
                let mut relation = serializer.serialize_map(Some(1))?;
                relation.serialize_entry(self.0.kind(), previous)?;
                relation.end()
            }
        }
    }
}

/// The settlement member of a terminal outcome item's `record` envelope.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct OutcomeItemRecord {
    /// An analyze item carries the result inside its terminal record.
    #[serde(skip_serializing_if = "Option::is_none")]
    result: Option<ItemLabel>,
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
    /// Typed identity for an emission stop whose cause is carried beside the
    /// record. It lets cold readers reject a missing or edited stop without
    /// classifying the producer from diagnostic prose.
    #[serde(skip_serializing_if = "Option::is_none")]
    producer_stop: Option<ProducerStopKind>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
enum ProducerStopKind {
    SourceUse,
}

/// Producer ownership on the wire. Historical records omit the discriminator;
/// absence remains a distinct legacy case and is validated by its older shape.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ProducerStopOwner {
    Legacy,
    Tagged(ProducerStopKind),
}

/// FR-621 selection before negotiation. There is no request echo yet.
#[derive(Debug, Serialize)]
struct UnsupportedSelection {
    claim_name: Option<String>,
    request: (),
}

impl OutcomeItemRecord {
    #[implements("FR-286-AC-3", "FR-990-AC-20", "FR-621-AC-42")]
    fn from_terminal<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        diagnostic: Option<ItemDiagnostic>,
    ) -> Self {
        let settled_by = if record.settled_by_disposition() {
            accounting::AccountingSettlement::Disposition
        } else {
            accounting::AccountingSettlement::Result
        };
        Self {
            settled_by,
            result: None,
            backend: None,
            seed: None,
            witness_samples: None,
            diagnostic: if record.settled_by_disposition() {
                diagnostic
            } else {
                None
            },
            producer_stop: matches!(
                record.value(),
                TerminalValue::Incomplete(IncompleteCause::StoppedAtProducer { .. })
            )
            .then_some(ProducerStopKind::SourceUse),
        }
    }
}

mod diagnostic_encoding {
    use fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream;
    pub trait Sealed {}
    impl Sealed for RecordedDiagnosticStream {}
    impl<D: Sealed + ?Sized> Sealed for &D {}
}

/// Diagnostic data whose original shared owner supplies the admitted outcome
/// encoding. Native operational fields remain movable without acquiring this
/// capability. Implementations are sealed to the owning result format.
pub trait ProjectedDiagnosticEncoding: Serialize + diagnostic_encoding::Sealed {}

impl ProjectedDiagnosticEncoding for RecordedDiagnosticStream {}
impl<D: ProjectedDiagnosticEncoding + ?Sized> ProjectedDiagnosticEncoding for &D {}

impl<D> OutcomeItem<D> {
    /// The actual written result, absent for an invalid-request disposition.
    #[implements("FR-940-AC-83")]
    pub fn written_result(&self) -> Option<ItemLabel> {
        self.result.or_else(|| self.record.as_ref()?.result)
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
            ProofBasisOutput::Funded(basis) => match basis.as_ref().as_ref() {
                proof_basis_funding::FundedBasis::Native(basis) => Some(basis),
                proof_basis_funding::FundedBasis::BoundedSolver { .. } => None,
            },
            ProofBasisOutput::SharedSource(source) => source.proof_basis(),
            ProofBasisOutput::Backend(_) | ProofBasisOutput::Stopped(_) => None,
        }
    }
    /// The existing backend proof basis, when this storage carries one.
    pub fn backend_basis(&self) -> Option<&ReferenceOutput> {
        match self.basis.as_ref()? {
            ProofBasisOutput::Backend(basis) => Some(basis),
            ProofBasisOutput::Funded(_)
            | ProofBasisOutput::SharedSource(_)
            | ProofBasisOutput::Stopped(_) => None,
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
    pub fn axes(&self) -> Option<OutcomeAxes> {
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
    /// The typed common stop record, when this item stopped.
    pub fn stop(&self) -> Option<&StopRecord> {
        self.stop.as_ref()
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
    /// The converter returns the original diagnostic field and failure in a boxed tuple.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original native holder by move without allocating after a diagnostic denial"
    )]
    pub fn try_map_load_buffering_diagnostics<E, F>(
        self,
        convert: impl FnOnce(Option<D>) -> Result<Option<E>, Box<(Option<D>, F)>>,
    ) -> Result<OutcomeItem<E>, (Self, F)> {
        let Self {
            request_index,
            selection,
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
            stop,
            position,
            counterexample,
            decisive,
            witness,
            member_reads,
            evidence,
            certificate_document,
            instance,
            count,
            min_count,
            clause,
            axes,
            correction,
            protocol_conformance,
            shared_recording_output,
            category,
            cause_storage,
        } = self;
        match convert(load_buffering_diagnostics) {
            Ok(load_buffering_diagnostics) => Ok(OutcomeItem {
                request_index,
                selection,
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
                stop,
                position,
                counterexample,
                decisive,
                witness,
                member_reads,
                evidence,
                certificate_document,
                instance,
                count,
                min_count,
                clause,
                axes,
                correction,
                protocol_conformance,
                shared_recording_output,
                category,
                cause_storage,
            }),
            Err(original) => {
                let (load_buffering_diagnostics, original) = *original;
                Err((
                    Self {
                        request_index,
                        selection,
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
                        stop,
                        position,
                        counterexample,
                        decisive,
                        witness,
                        member_reads,
                        evidence,
                        certificate_document,
                        instance,
                        count,
                        min_count,
                        clause,
                        axes,
                        correction,
                        protocol_conformance,
                        shared_recording_output,
                        category,
                        cause_storage,
                    },
                    original,
                ))
            }
        }
    }

    /// Borrow this item's original diagnostic field without projecting it.
    #[implements("FR-226-AC-6")]
    pub fn load_buffering_diagnostics(&self) -> Option<&D> {
        self.load_buffering_diagnostics.as_ref()
    }
}

/// The ordinary conformance members of an outcome item.
pub type ProtocolConformanceOutput = ProtocolConformanceFrame<ConformancePrefixOutput>;

/// FR-1052's proof-withholding policy over the ordinary conformance members.
pub trait WithholdConformanceProofs {
    /// For a request that requires certified proofs, and an item whose record
    /// is not a certified proof, every label that would read `proved` reads
    /// `inconclusive`. Obligation verdicts and the closure record are
    /// the evidence the engine computed and stay.
    fn withhold_proofs(&mut self);
}

impl WithholdConformanceProofs for ProtocolConformanceOutput {
    /// For a request that requires certified proofs, and an item whose record
    /// is not a certified proof, every label that would read `proved` reads
    /// `inconclusive`. Obligation verdicts and the closure record are
    /// the evidence the engine computed and stay.
    #[implements("FR-1052-AC-9")]
    fn withhold_proofs(&mut self) {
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
    storage: HeldStorage,
}

#[derive(Debug)]
/// Pre-funded fields used to build one recording result header.
pub struct RecordingHeaderStorage {
    backend: String,
    detail: RecordingHeaderDetail,
    cause: Box<ItemCause>,
    code: String,
}

impl RecordingHeaderStorage {
    const FIELDS: &'static [&'static str] = recording_header::FIELDS;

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

    /// Set a known header field to text that fits its reserved buffer.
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

    /// Set a known header field to the decimal spelling of a `u128` value.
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
    #[implements("FR-621-AC-42", "FR-990-AC-19", "FR-895-AC-58", "FR-277-AC-4")]
    fn into_terminal_metadata<A>(
        mut self,
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
    ) -> Option<(String, ItemCauseMember, Option<ItemDiagnostic>)> {
        let value = record.value();
        let mut cause_present = true;
        let (kind, code, source) = match value {
            TerminalValue::Incomplete(IncompleteCause::StoppedAtProducer { .. }) => return None,
            TerminalValue::Declined {
                cause,
                code: DeclineCode::Fsl(code),
            } => (Some(cause.as_str()), Some(code.as_str()), None),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if required_count(stop).is_some() =>
            {
                return None
            }
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) => {
                match stop_source(stop) {
                    Some(source) => (Some("cancelled"), None, Some(source)),
                    None => (Some("limit-reached"), None, None),
                }
            }
            TerminalValue::Incomplete(IncompleteCause::KernelStopped(stop)) => {
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                (Some(cause), Some(code.as_str()), None)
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
        // The prepared header copies only static and scalar members of a
        // bound stop: no allocation happens after the record exists.
        if let TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) = value {
            if stop_source(stop).is_none() {
                // The members a reached limit writes: the prepared prefix
                // admits exactly this closed family.
                self.cause.limit = Some(CauseLimit::Name(stop_limit_name(stop)));
                self.cause.value = stop.bound;
                self.cause.setting = stop.setting;
            }
        }
        let diagnostic = if let Some(shared) = record.recording_diagnostic() {
            Some(shared.shared_item())
        } else {
            record.diagnostic().map(|catalog| {
                diagnostic::item_diagnostic(
                    catalog.code(),
                    catalog.cause(),
                    ItemDiagnosticDetail::Recording(self.detail),
                )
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
    fn into_original_partial<A>(
        self,
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        original: recording_accounting::RecordedRecordingAccounting,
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
            result: None,
            settled_by: if record.settled_by_disposition() {
                accounting::AccountingSettlement::Disposition
            } else {
                accounting::AccountingSettlement::Result
            },
            backend,
            seed: None,
            witness_samples: None,
            diagnostic,
            producer_stop: None,
        });
        item.label = ItemLabel::of(value);
        item.result = (!invalid_request).then_some(item.label);
        item.cause = cause;
        item.diagnostics =
            ItemDiagnostics::from_recording(record.recording_document_diagnostics().cloned());
        item.accounting =
            recording_accounting::OutcomeAccounting::from_partial_recording_failure(original);
        Some(item)
    }

    /// Set a known header field to an unsigned numeric value.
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
        bounds: &filament_exact::Bounds,
        indices: &[RequestIndex],
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, NativeProtocolPrefixRefusal> {
        let owner = NativeOwner {
            system,
            original,
            bounds,
            locus,
        };
        Self::prepare_using(
            indices,
            pointer_capacity,
            |_| None,
            &mut || owner.work(),
            &mut |held, bytes| owner.reserve(held, bytes),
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
    ) -> Result<Self, NativeProtocolPrefixRefusal> {
        // One read failure has at most one attributed entry. Other retained
        // entries use root locus; their headers need no candidate-sized buffers.
        let mut storage = Self::prepare_using(
            indices,
            0,
            backend,
            &mut || {
                fsl_replay_engine::protocol_analysis::admit_recording_read_work(
                    original, cancel, locus,
                )
            },
            &mut |held, bytes| {
                held.hold(
                    fsl_replay_engine::protocol_analysis::reserve_recording_read(
                        original, cancel, bytes, locus,
                    )?,
                )
            },
        )?;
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
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        use fsl_replay_engine::protocol_analysis::{
            admit_recording_read_work, reserve_recording_read,
        };
        admit_recording_read_work(original, cancel, locus)?;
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
            admit_recording_read_work(original, cancel, locus)?;
            self.storage.hold(reserve_recording_read(
                original,
                cancel,
                pointer_capacity,
                locus,
            )?)?;
            buffer
                .try_reserve_exact(pointer_capacity)
                .map_err(|_| allocation_refusal(pointer_capacity))?;
        }
        self.entry_detail = Some((pointer, outer, value));
        Ok(())
    }

    /// Prepare rows and headers for `indices`: `work` observes the owner's
    /// visit denial and stops, and `reserve` leases bytes before each
    /// allocation and holds the lease in the given storage.
    fn prepare_using<'a>(
        indices: &[RequestIndex],
        pointer_capacity: usize,
        backend: impl Fn(RequestIndex) -> Option<&'a str>,
        work: &mut dyn FnMut() -> Result<(), NativeProtocolPrefixRefusal>,
        reserve: &mut dyn FnMut(&mut HeldStorage, usize) -> Result<(), NativeProtocolPrefixRefusal>,
    ) -> Result<Self, NativeProtocolPrefixRefusal> {
        let overflow = || {
            NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            )
        };
        let mut storage = HeldStorage::default();
        work()?;
        let item_bytes = indices
            .len()
            .checked_mul(std::mem::size_of::<OutcomeItem>())
            .ok_or_else(overflow)?;
        reserve(&mut storage, item_bytes)?;
        let mut items = Vec::new();
        items
            .try_reserve_exact(indices.len())
            .map_err(|_| allocation_refusal(item_bytes))?;
        reserve(
            &mut storage,
            std::mem::size_of::<std::sync::Arc<Vec<OutcomeItem>>>()
                + std::mem::size_of::<Vec<OutcomeItem>>()
                + 2 * std::mem::size_of::<usize>(),
        )?;
        let items = std::sync::Arc::new(items);
        let pending_bytes = indices
            .len()
            .checked_mul(std::mem::size_of::<(
                RequestIndex,
                Option<SharedRecordingOutput>,
                RecordingHeaderStorage,
            )>())
            .ok_or_else(overflow)?;
        reserve(&mut storage, pending_bytes)?;
        let mut pending = Vec::new();
        pending
            .try_reserve_exact(indices.len())
            .map_err(|_| allocation_refusal(pending_bytes))?;
        for &index in indices {
            let fields = RecordingHeaderStorage::FIELDS.len();
            let header_bytes = fields * std::mem::size_of::<RecordingHeaderValue>();
            reserve(&mut storage, header_bytes)?;
            let mut values = Vec::new();
            values
                .try_reserve_exact(fields)
                .map_err(|_| allocation_refusal(header_bytes))?;
            for field in RecordingHeaderStorage::FIELDS {
                let capacity =
                    if matches!(*field, "pointer" | "locus" | "detail" | "member" | "path") {
                        pointer_capacity
                    } else if matches!(*field, "stage" | "invariant" | "resource" | "setting") {
                        pointer_capacity.max(39)
                    } else {
                        39
                    };
                // One actual owned member, key bytes and reserved value bytes.
                work()?;
                reserve(&mut storage, capacity)?;
                let mut text = String::new();
                text.try_reserve_exact(capacity)
                    .map_err(|_| allocation_refusal(capacity))?;
                let scalar = RecordingHeaderScalar::Text;
                values.push(RecordingHeaderValue { text, scalar });
            }
            let detail = RecordingHeaderDetail { values, used: 0 };
            let code_capacity = Code::all()
                .iter()
                .map(|code| code.as_str().len())
                .max()
                .unwrap_or(0);
            reserve(
                &mut storage,
                std::mem::size_of::<ItemCause>() + code_capacity,
            )?;
            let cause = Box::new(ItemCause::kind(""));
            let mut code = String::new();
            code.try_reserve_exact(code_capacity)
                .map_err(|_| allocation_refusal(code_capacity))?;
            let actual_backend = backend(index).unwrap_or("");
            work()?;
            reserve(&mut storage, actual_backend.len())?;
            let mut backend = String::new();
            backend
                .try_reserve_exact(actual_backend.len())
                .map_err(|_| allocation_refusal(actual_backend.len()))?;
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
            storage,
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
        row: std::sync::Arc<RecordingConformanceOutput>,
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

    /// Borrow each pending item's header with its original request index.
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

    /// Retain a matching original partial terminal and its accounting result.
    /// Returns `false` if the prepared item cannot accept the record.
    #[implements("FR-621-AC-42")]
    pub fn retain_original_partial_record<A>(
        &mut self,
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        original: recording_accounting::RecordedRecordingAccounting,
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

/// Private-to-operation mutable preparation; callers can fill only the bounded
/// existing header. No terminal, error or authority is guessed during preparation.
#[derive(Debug)]
pub struct RecordingDiagnosticStorage {
    header: RecordingHeaderStorage,
    cell: std::sync::Arc<std::sync::OnceLock<ItemDiagnostic>>,
    /// The leases of the header and cell, held until the preparation is used.
    _storage: HeldStorage,
}
impl RecordingDiagnosticStorage {
    /// Reserve storage for one item's recording diagnostic before native work begins.
    #[implements("FR-895-AC-58", "FR-990-AC-20")]
    pub fn prepare<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        bounds: &filament_exact::Bounds,
        index: RequestIndex,
        backend: &str,
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, NativeProtocolPrefixRefusal> {
        let owner = NativeOwner {
            system,
            original,
            bounds,
            locus,
        };
        let mut prepared = RecordingFailureStorage::prepare_using(
            &[index],
            pointer_capacity,
            |_| Some(backend),
            &mut || owner.work(),
            &mut |held, bytes| owner.reserve(held, bytes),
        )?;
        let Some((_, _, header)) = prepared.pending.pop() else {
            return Err(NativeProtocolPrefixRefusal::Fault(
                "the original single index was prepared",
            ));
        };
        let mut storage = prepared.storage;
        owner.reserve(
            &mut storage,
            std::mem::size_of::<std::sync::OnceLock<ItemDiagnostic>>()
                + 2 * std::mem::size_of::<usize>(),
        )?;
        Ok(Self {
            header,
            cell: std::sync::Arc::new(std::sync::OnceLock::new()),
            _storage: storage,
        })
    }
    /// Borrow the pre-funded header fields before finalizing the diagnostic.
    pub fn header_mut(&mut self) -> &mut RecordingHeaderStorage {
        &mut self.header
    }
    /// Take the backend identifier recorded in the header, if one was set.
    pub fn take_backend(&mut self) -> Option<fsl_foundation::BackendId> {
        if self.header.backend.is_empty() {
            return None;
        }
        Some(fsl_foundation::BackendId::new(std::mem::take(
            &mut self.header.backend,
        )))
    }
    /// Finalize the recording diagnostic with its catalog classification.
    #[implements("FR-990-AC-20")]
    pub fn finish(
        self,
        catalog: filament_semantic_value::catalog::CatalogCode,
    ) -> RecordingDiagnostic {
        let diagnostic =
            diagnostic::item_diagnostic(catalog.code(), catalog.cause(), self.header.into_detail());
        self.cell
            .set(diagnostic)
            .expect("private diagnostic preparation is consumed once");
        diagnostic::prepared_item(self.cell)
    }
}

impl RecordingDiagnosticStorage {
    /// Move prepared metadata into the existing prefix representation. The
    /// actual producer retains all native applicability and funding decisions.
    #[implements("FR-990-AC-19", "FR-895-AC-58")]
    pub fn finish_prefix<A>(
        self,
        observations: usize,
        raw: std::sync::Arc<RecordingConformanceOutput>,
        terminal: &fsl_replay_base::proof_result::TerminalStorage<A>,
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

/// A handle over the original funded recording rows and optional native-owned
/// publication supplements. This representation grants no assessment authority.
#[derive(Clone, Debug)]
pub struct SharedRecordingOutput {
    raw: std::sync::Arc<RecordingConformanceOutput>,
    global: Option<std::sync::Arc<ConformanceGlobalOutput>>,
    summaries: Option<std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>>,
    prefixes: Option<std::sync::Arc<Vec<SharedConformancePrefixOutput>>>,
    withheld: bool,
}
impl SharedRecordingOutput {
    /// Create a shared view when `output` contains only raw recording rows.
    /// Returns `None` when the recording rows are absent or supplemental output is already present.
    #[implements("FR-621-AC-42")]
    pub fn try_new(output: std::sync::Arc<RecordingConformanceOutput>) -> Option<Self> {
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
    /// What this publication shows, as base data for the engine's
    /// original-entry reader. It borrows the rows and metadata.
    #[implements("FR-990-AC-19", "FR-1052-AC-9")]
    pub fn published(
        &self,
    ) -> PublishedRecording<'_, impl ExactSizeIterator<Item = PublishedPrefix<'_>>> {
        let global = match (
            self.global_label(),
            self.global_basis(),
            self.global_complete(),
        ) {
            (Some(label), Some(basis), Some(complete)) => Some(PublishedGlobal {
                label,
                basis,
                complete,
                cause: self.global_cause(),
            }),
            _ => None,
        };
        PublishedRecording {
            rows: self.output(),
            summaries: self.summaries(),
            global,
            prefixes: self.prefixes().map(|prefixes| {
                prefixes
                    .iter()
                    .enumerate()
                    .map(|(index, prefix)| PublishedPrefix {
                        rows: prefix.output(),
                        label: self.published_prefix_label(index),
                    })
            }),
        }
    }
    /// The unchanged raw rows, suitable for an acquisition-failure view.
    #[implements("FR-621-AC-42")]
    pub fn output(&self) -> &RecordingConformanceOutput {
        &self.raw
    }
    /// Borrow the shared handle to the unchanged raw conformance output.
    #[implements("FR-621-AC-42")]
    pub fn raw_handle(&self) -> &std::sync::Arc<RecordingConformanceOutput> {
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
    /// Return a view containing the raw output without supplemental metadata.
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
    /// Mark this view as withholding proof claims.
    #[implements("FR-1052-AC-9")]
    pub fn withhold_proofs(&mut self) {
        self.withheld = true;
    }
    /// Borrow the optional global conformance summary.
    #[implements("FR-990-AC-19")]
    pub fn global(&self) -> Option<&ConformanceGlobalOutput> {
        self.global.as_deref()
    }
    /// Borrow the optional per-instance recovery summaries.
    #[implements("FR-990-AC-19")]
    pub fn summaries(&self) -> Option<&[ConformanceInstanceRecoveryOutput]> {
        self.summaries.as_deref().map(Vec::as_slice)
    }
    /// Return whether proof claims are withheld from this view.
    #[implements("FR-1052-AC-9")]
    pub fn proofs_withheld(&self) -> bool {
        self.withheld
    }
    /// Return the global label after applying the proof-withholding policy.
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
    /// Return the global basis, using `unsettled` when a proved result is withheld.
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
    /// Return global completion status after applying the proof-withholding policy.
    #[implements("FR-1052-AC-9")]
    pub fn global_complete(&self) -> Option<bool> {
        self.global
            .as_deref()
            .map(|global| global.complete && !(self.withheld && global.label == "proved"))
    }
    /// Return the global cause, substituting the withheld-proof cause when needed.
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
        let global = self
            .global
            .as_deref()
            .map(|global| ConformanceGlobalPublication(global, self.withheld));
        let prefixes = self
            .prefixes
            .as_deref()
            .map(|prefixes| SharedPrefixPublications(prefixes, self.withheld));
        self.raw.serialize_members(
            serializer,
            global.as_ref(),
            self.summaries.as_deref().map(Vec::as_slice),
            prefixes.as_ref(),
        )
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
    raw: std::sync::Arc<RecordingConformanceOutput>,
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
    pub fn from_terminal<A>(
        observations: usize,
        raw: std::sync::Arc<RecordingConformanceOutput>,
        terminal: &fsl_replay_base::proof_result::TerminalStorage<A>,
        cause: Option<Box<ItemCause>>,
        diagnostic: Option<ItemDiagnostic>,
        summaries: Option<std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>>,
    ) -> Option<Self> {
        let invalid_request = matches!(terminal.value(), TerminalValue::Declined { .. })
            && (terminal.disposition_detail().is_some()
                || (terminal.settled_by_disposition()
                    && terminal.diagnostic().zip(diagnostic.as_ref()).is_some_and(
                        |(original, supplied)| {
                            let (code, cause, _) = diagnostic::item_parts(supplied);
                            original.code() == code && original.cause() == cause
                        },
                    )));
        let incomplete_input = matches!(
            terminal.value(),
            TerminalValue::Declined {
                cause: fsl_replay_base::proof_result::ProofRefusalCause::IncompleteInput,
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
    pub fn output(&self) -> &RecordingConformanceOutput {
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
        ctx: &fsl_eval::context::EvalContext<'_>,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<serde_json::Value, NativeProtocolPrefixRefusal> {
        let mut owner = PrefixProjection {
            owner: NativeOwner {
                system,
                original,
                bounds: ctx.bounds(),
                locus,
            },
            ctx,
            held: HeldStorage::default(),
        };
        // Verify the actual original owner and observe its latched first denial
        // before touching or copying any metadata.
        owner.owner.work()?;
        let raw = raw_payload
            .as_object_mut()
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "prepared recording prefix raw payload is an object",
            ))?;
        let obligations = raw
            .remove("obligations")
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "prepared recording prefix owns its original obligations",
            ))?;
        if !obligations.is_array() {
            return Err(NativeProtocolPrefixRefusal::Fault(
                "prepared prefix obligations are an array",
            ));
        }
        let mut output = serde_json::Map::new();
        if let Some(cause) = self.cause.as_deref() {
            let value = shared_prefix_cause_payload(cause, &mut owner)?;
            shared_prefix_payload_member(&mut output, "cause", value, &mut owner)?;
        }
        if let Some(diagnostic) = &self.diagnostic {
            let value = shared_prefix_diagnostic_payload(diagnostic, &mut owner)?;
            shared_prefix_payload_member(&mut output, "diagnostic", value, &mut owner)?;
        }
        if let Some(summaries) = &self.summaries {
            let value = owner.project(summaries.as_slice())?;
            shared_prefix_payload_member(&mut output, "instance_recovery", value, &mut owner)?;
        }
        let count = shared_prefix_unsigned_payload(self.observations as u128, &mut owner)?;
        shared_prefix_payload_member(&mut output, "observations", count, &mut owner)?;
        if let Some(label) = self.label {
            let label = owner.project(&label)?;
            shared_prefix_payload_member(&mut output, "label", label, &mut owner)?;
        }
        shared_prefix_payload_member(&mut output, "obligations", obligations, &mut owner)?;
        Ok(serde_json::Value::Object(output))
    }
}

/// A prefix payload projected under the original native owner: the route
/// context its projections run under, and the leases of the members it
/// builds, held until the payload is returned.
struct PrefixProjection<'o, 's, 'c, M: fsl_eval::simulation::protocol::MemoryModel> {
    owner: NativeOwner<'o, 's, M>,
    ctx: &'o fsl_eval::context::EvalContext<'c>,
    held: HeldStorage,
}

impl<M: fsl_eval::simulation::protocol::MemoryModel> PrefixProjection<'_, '_, '_, M> {
    /// Reserve `bytes` before the allocation they pay for.
    fn reserve(&mut self, bytes: usize) -> Result<(), NativeProtocolPrefixRefusal> {
        self.owner.reserve(&mut self.held, bytes)
    }

    /// Project a fixed-shape value through the original writer.
    fn project<T: filament_canonical::FixedShape + ?Sized>(
        &self,
        value: &T,
    ) -> Result<serde_json::Value, NativeProtocolPrefixRefusal> {
        project_native_protocol_output(
            self.owner.system,
            self.owner.original,
            self.ctx,
            value,
            self.owner.locus,
        )
    }
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_payload_member<M: fsl_eval::simulation::protocol::MemoryModel>(
    object: &mut serde_json::Map<String, serde_json::Value>,
    name: &str,
    value: serde_json::Value,
    owner: &mut PrefixProjection<'_, '_, '_, M>,
) -> Result<(), NativeProtocolPrefixRefusal> {
    owner.owner.work()?;
    // The original Admission JSON builder's object-node metadata tariff.
    owner.reserve(4 * std::mem::size_of::<(String, serde_json::Value)>() + name.len())?;
    let mut key = String::new();
    key.try_reserve_exact(name.len())
        .map_err(|_| allocation_refusal(name.len()))?;
    key.push_str(name);
    object.insert(key, value);
    Ok(())
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_cause_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    cause: &ItemCause,
    owner: &mut PrefixProjection<'_, '_, '_, M>,
) -> Result<serde_json::Value, NativeProtocolPrefixRefusal> {
    owner.owner.work()?;
    // Exhaustive typed admission of the original native header's closed cause.
    // No unrelated protocol-identity serializer is run to inspect its shape.
    let ItemCause {
        kind,
        code,
        source,
        limit,
        value,
        setting,
        stop,
        producer_locus,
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
        detail: None,
    } = cause
    else {
        return Err(NativeProtocolPrefixRefusal::Fault(
            "prepared prefix cause is in the original closed native family",
        ));
    };
    let mut output = serde_json::Map::new();
    macro_rules! member {
        ($name:literal,$value:expr) => {{
            let value = owner.project($value)?;
            shared_prefix_payload_member(&mut output, $name, value, owner)?;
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
    match (stop.as_deref(), producer_locus) {
        (None, None) => {}
        _ => {
            return Err(NativeProtocolPrefixRefusal::Fault(
                "prepared prefix cause has no producer stop or locus",
            ))
        }
    }
    if let Some(limit) = limit {
        let CauseLimit::Name(name) = limit else {
            return Err(NativeProtocolPrefixRefusal::Fault(
                "prepared native prefix limit is its original name",
            ));
        };
        member!("limit", name);
    }
    if let Some(value) = value {
        let projected = shared_prefix_unsigned_payload(u128::from(*value), owner)?;
        shared_prefix_payload_member(&mut output, "value", projected, owner)?;
    }
    if let Some(setting) = setting {
        member!("setting", setting);
    }
    Ok(serde_json::Value::Object(output))
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_diagnostic_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    diagnostic: &ItemDiagnostic,
    owner: &mut PrefixProjection<'_, '_, '_, M>,
) -> Result<serde_json::Value, NativeProtocolPrefixRefusal> {
    let mut output = serde_json::Map::new();
    let (item_code, item_cause, item_detail) = diagnostic::item_parts(diagnostic);
    let code = owner.project(item_code)?;
    shared_prefix_payload_member(&mut output, "code", code, owner)?;
    if !item_cause.is_empty() {
        let cause = owner.project(item_cause)?;
        shared_prefix_payload_member(&mut output, "cause", cause, owner)?;
    }
    let detail = shared_prefix_detail_payload(item_detail, owner)?;
    shared_prefix_payload_member(&mut output, "detail", detail, owner)?;
    Ok(serde_json::Value::Object(output))
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_detail_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    mut detail: &ItemDiagnosticDetail,
    owner: &mut PrefixProjection<'_, '_, '_, M>,
) -> Result<serde_json::Value, NativeProtocolPrefixRefusal> {
    loop {
        owner.owner.work()?;
        match detail {
            ItemDiagnosticDetail::Shared(shared) => {
                detail = diagnostic::item_parts(shared.item()).2
            }
            ItemDiagnosticDetail::Ordinary(fields) => {
                let mut output = serde_json::Map::new();
                for (name, value) in fields {
                    owner.owner.work()?;
                    let cloned = clone_recording_read_json(
                        owner.owner.original,
                        owner.ctx,
                        value,
                        owner.owner.locus,
                    )?;
                    shared_prefix_payload_member(&mut output, name, cloned, owner)?;
                }
                return Ok(serde_json::Value::Object(output));
            }
            ItemDiagnosticDetail::Recording(fields) => {
                let mut output = serde_json::Map::new();
                for (at, name) in RecordingHeaderStorage::FIELDS.iter().enumerate() {
                    owner.owner.work()?;
                    if fields.used & (1 << at) == 0 {
                        continue;
                    }
                    let value = &fields.values[at];
                    let projected = match value.scalar {
                        RecordingHeaderScalar::Text => owner.project(value.text.as_str())?,
                        RecordingHeaderScalar::Static(value) => owner.project(value)?,
                        RecordingHeaderScalar::Unsigned(value) => {
                            shared_prefix_unsigned_payload(value, owner)?
                        }
                        RecordingHeaderScalar::Signed(value) => {
                            shared_prefix_signed_payload(value, owner)?
                        }
                        RecordingHeaderScalar::Bool(value) => owner.project(&value)?,
                        RecordingHeaderScalar::Null => serde_json::Value::Null,
                    };
                    shared_prefix_payload_member(&mut output, name, projected, owner)?;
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
fn shared_prefix_integer_buffer<M: fsl_eval::simulation::protocol::MemoryModel>(
    mut magnitude: u128,
    negative: bool,
    owner: &mut PrefixProjection<'_, '_, '_, M>,
) -> Result<(), NativeProtocolPrefixRefusal> {
    owner.owner.work()?;
    let mut digits = 1usize;
    while magnitude >= 10 {
        magnitude /= 10;
        digits += 1;
    }
    owner.reserve(digits + usize::from(negative))
}
#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_unsigned_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: u128,
    owner: &mut PrefixProjection<'_, '_, '_, M>,
) -> Result<serde_json::Value, NativeProtocolPrefixRefusal> {
    shared_prefix_integer_buffer(value, false, owner)?;
    // serde_json's public From<u128> uses its bounded itoa buffer then copies
    // the admitted digits. Its infallible copy has the existing owned-number
    // clone's allocator limitation; no parser or hidden TOKEN is involved.
    Ok(serde_json::Value::Number(serde_json::Number::from(value)))
}
#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn shared_prefix_signed_payload<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: i128,
    owner: &mut PrefixProjection<'_, '_, '_, M>,
) -> Result<serde_json::Value, NativeProtocolPrefixRefusal> {
    shared_prefix_integer_buffer(value.unsigned_abs(), value < 0, owner)?;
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
                cause: fsl_replay_base::proof_result::ProofRefusalCause::IncompleteInput,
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

fn serialize_optional_reached_limit<S>(
    stop: &Option<StopRecord>,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    #[derive(Serialize)]
    struct ReachedLimitWire<'a> {
        limit: &'a str,
        value: Option<u64>,
        setting: Option<&'a str>,
    }
    stop.as_ref()
        .map(|stop| ReachedLimitWire {
            limit: stop_limit_name(stop),
            value: stop.bound,
            setting: stop.setting,
        })
        .serialize(serializer)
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
                    .with_malformed_number_detail(
                        MalformedNumberDetail::from_cause(&undefined.evaluation.cause),
                    )
                }),
        ),
        Decision::Undecided(cause) => ("undecided", Some(ItemCause::kind(cause.name()))),
    }
}

/// The FR-331 cause member of a terminal record, without copying its
/// native cause or consuming the record's diagnostic fields.
#[doc(hidden)]
#[implements("FR-226-AC-13", "FSpec-FR-331-AC-82")]
pub fn cause_value<A>(
    record: &fsl_replay_base::proof_result::TerminalStorage<A>,
) -> Option<serde_json::Value> {
    let item = OutcomeItem::terminal_item(record);
    let ItemCauseMember::Present { cause: Some(cause) } = item.cause else {
        return None;
    };
    serde_json::to_value(cause).ok()
}

impl OutcomeItem {
    /// A package family that cannot be projected settles by disposition
    /// before any backend runs. Preserve its selected claim and scope.
    #[implements("FR-940-AC-83", "FSpec-FR-521-AC-2", "FR-622-AC-3")]
    pub fn unsupported_package_item(
        index: RequestIndex,
        claim_name: Option<&str>,
        scoped: bool,
    ) -> Self {
        let mut record = TerminalRecord::disposition_unsupported(
            index,
            filament_semantic_value::catalog::CatalogCode::new(
                "unsupported_construct",
                "not-yet-implemented",
            ),
            serde_json::Map::new(),
        );
        let mut item = Self::from_terminal(&mut record);
        item.selection = Some(Box::new(UnsupportedSelection {
            claim_name: claim_name.map(str::to_owned),
            request: (),
        }));
        if let Some(terminal) = &mut item.record {
            terminal.result = item.result.take();
        }
        item.axes = scoped.then(|| OutcomeAxes::of_record(record.value(), true));
        item
    }

    /// Withhold conformance proof labels under RequireCertified while keeping
    /// the final item in sync with its settled terminal record.
    #[doc(hidden)]
    #[implements("FR-1052-AC-9")]
    pub fn withhold_conformance_proofs(&mut self) {
        if let Some(output) = &mut self.protocol_conformance {
            WithholdConformanceProofs::withhold_proofs(output);
        }
    }

    /// Refresh an already-admitted result after certification changes its
    /// terminal settlement. The original diagnostic stream and route-owned
    /// output move to the refreshed item; no second output admission runs.
    #[doc(hidden)]
    #[implements("FSpec-FR-331-AC-87", "FR-1052-AC-8")]
    pub fn refresh_after_certification(
        mut self,
        terminal: TerminalRecord,
    ) -> (Self, TerminalRecord) {
        if terminal.load_buffering_diagnostics().is_some() {
            return (self, terminal);
        }
        let diagnostic = self.load_buffering_diagnostics.take();
        let mut terminal = terminal.map_load_buffering_diagnostics(|_| diagnostic);
        let mut refreshed = Self::from_terminal(&mut terminal);
        refreshed.diagnostics = std::mem::replace(&mut self.diagnostics, ItemDiagnostics::empty());
        refreshed.notes = std::mem::take(&mut self.notes);
        refreshed.protocol_conformance = self.protocol_conformance.take();
        refreshed.shared_recording_output = self.shared_recording_output.take();
        (refreshed, terminal)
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
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-82")]
    pub fn from_terminal<A>(
        record: &mut fsl_replay_base::proof_result::TerminalStorage<A>,
    ) -> Self {
        let mut item = Self::terminal_item(record);
        item.load_buffering_diagnostics = take_load_buffering_diagnostics(record);
        item
    }

    #[implements("FR-290-AC-16", "FSpec-FR-331-AC-39", "FSpec-FR-331-AC-74")]
    #[implements("FR-226-AC-6", "FR-159-AC-3", "FR-621-AC-15")]
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-82")]
    fn terminal_item<A>(record: &fsl_replay_base::proof_result::TerminalStorage<A>) -> Self {
        Self::terminal_item_with_basis(record, BasisPreparation::Legacy, None)
            .expect("the context-free terminal writer settles a stopped verdict")
    }

    /// The cause member of a terminal item, built outside the caller's frame.
    #[inline(never)]
    fn terminal_cause<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        value: &TerminalValue,
        preparation: &mut BasisPreparation,
    ) -> Option<ItemCause> {
        match value {
            TerminalValue::Shared(_) => unreachable!("record.value resolves shared storage"),
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                ..
            }
            | TerminalValue::Inconclusive(_)
            | TerminalValue::ProofView(_) => value
                .inconclusive_cause()
                .map(|cause| ItemCause::inconclusive_with_basis(&cause, preparation)),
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
                        item.total = spelled_count(total);
                    }
                    UnavailabilityCause::WeakAccessShape { failures } => {
                        item.failures = Some(failures.clone());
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
                        item.at = fsl_replay_base::shared_wire::node_id_text::node_text(
                            &unsupported.node,
                        )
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
                            fsl_replay_base::proof_result::NotStochasticState::Model(state) => {
                                state.into()
                            }
                            fsl_replay_base::proof_result::NotStochasticState::Product(key) => {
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
            TerminalValue::Incomplete(cause) => Some(incomplete_item_cause(cause)),
            TerminalValue::IncompleteShared(cause) => Some(incomplete_item_cause(cause.as_ref())),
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
        }
    }

    #[implements("FSpec-FR-331-AC-87")]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn terminal_item_with_basis<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        mut preparation: BasisPreparation,
        wire: Option<&WireLimits<'_>>,
    ) -> Result<Self, CauseCodecError> {
        let value = record.value();
        let result = ItemLabel::of(value);
        let cause = Self::terminal_cause(record, value, &mut preparation);
        let (basis, certification) = match value.proof_view() {
            Some((basis, certification)) => {
                if result == ItemLabel::Proved {
                    (
                        Some(record.backend_basis().map_or_else(
                            || match proof_source(record) {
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
                (Some(detail), Some(code)) => Some(diagnostic::item_diagnostic(
                    code.code(),
                    code.cause(),
                    ItemDiagnosticDetail::Ordinary(detail.clone()),
                )),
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
                    .map(|wire| Ok(Ok(VerdictOutput::Backend(wire.clone()))))
                    .unwrap_or_else(|| {
                        let legacy = writer_wire_limits();
                        statistical_verdict_wire(measured_verdict, wire.unwrap_or(&legacy))
                            .map(|spelled| spelled.map(VerdictOutput::Native))
                    }) {
                    Ok(Ok(wire)) => (Some(wire), result, cause, value.category()),
                    Ok(Err(_)) => (
                        None,
                        ItemLabel::Failed,
                        Some(ItemCause::kind("internal-fault")),
                        TerminalValue::Failed.category(),
                    ),
                    Err(stop) if wire.is_some() => return Err(CauseCodecError::Stopped(stop)),
                    Err(stop) => (
                        None,
                        ItemLabel::Incomplete,
                        Some(ItemCause::kind(
                            fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(&stop).1,
                        )),
                        Category::Incomplete,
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
        Ok(Self {
            request_index: record.request_index().get(),
            selection: None,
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
            accounting: recording_accounting::OutcomeAccounting::from_terminal(record),
            load_buffering_diagnostics: None,
            measured,
            verdict,
            notes,
            stop: None,
            position: None,
            counterexample: None,
            decisive: None,
            witness: None,
            member_reads: None,
            evidence: None,
            certificate_document: None,
            instance: None,
            count: None,
            min_count: None,
            clause: None,
            axes: None,
            correction: None,
            protocol_conformance: None,
            shared_recording_output: None,
            category,
            cause_storage: None,
        })
    }

    /// Build and fund one terminal row's complete outcome wire value under
    /// the originating request's shared output owner.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn wire_from_terminal_using<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        owner: &mut OutputAdmission,
        wire: &WireLimits<'_>,
    ) -> Result<serde_json::Value, CauseCodecError> {
        let item =
            Self::terminal_item_using(record, owner, wire)?.borrow_terminal_diagnostics(record);
        Self::materialize_wire(item, wire)
    }

    /// Build one terminal item while retaining its typed incomplete cause
    /// until the originating request has funded its projection and wire form.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn from_terminal_using<A>(
        record: &mut fsl_replay_base::proof_result::TerminalStorage<A>,
        owner: &mut OutputAdmission,
        wire: &WireLimits<'_>,
    ) -> Result<Self, CauseCodecError> {
        let mut item = Self::terminal_item_using(record, owner, wire)?;
        item.load_buffering_diagnostics = take_load_buffering_diagnostics(record);
        Ok(item)
    }

    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn terminal_item_using<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        owner: &mut OutputAdmission,
        wire: &WireLimits<'_>,
    ) -> Result<Self, CauseCodecError> {
        wire.bounds.poll()?;
        let warning_storage = accounting::ItemAccounting::admit_warning_views(
            record,
            owner,
            wire.bounds,
            wire.storage,
        )
        .map_err(|failure| match failure {
            accounting::AccountingError::OutputAdmission(failure) => {
                CauseCodecError::OutputAdmission(failure)
            }
            accounting::AccountingError::Stopped(stop) => CauseCodecError::Stopped(stop),
            accounting::AccountingError::WarningStorageOverflow => {
                CauseCodecError::PathAdmissionSizeOverflow
            }
            _ => unreachable!("warning view admission returns only output or storage denial"),
        })?;
        let incomplete_cause = record.value().incomplete_cause();
        let family_cause = incomplete_cause.and_then(IncompleteCause::semantic_cause);
        let cause_storage = if let Some(cause) = incomplete_cause {
            let additional = std::mem::size_of::<ItemCause>()
                .checked_add(match family_cause {
                    Some(cause) => cause
                        .code
                        .len()
                        .checked_add(cause.cause.len())
                        .and_then(|bytes| bytes.checked_add(2 * std::mem::size_of::<String>()))
                        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?,
                    None => cause.measured_bytes(),
                })
                .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
            Some(
                wire.storage
                    .reserve(filament_exact::length_amount(additional))?,
            )
        } else {
            None
        };
        let preparation = BasisPreparation::for_record(record, wire)?;
        let mut item = Self::terminal_item_with_basis(record, preparation, Some(wire))?;
        item.cause_storage = cause_storage;
        item.accounting = recording_accounting::OutcomeAccounting::from_admitted_terminal(
            record,
            warning_storage,
        );
        if let Some(cause) = family_cause {
            let fields = incomplete_fields_json(cause, owner, wire.bounds, wire.storage)?;
            let value_path = cause
                .source_value_path()
                .map(|path| runtime_value_path_json(path, Some(owner), wire))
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
    fn materialize_wire(
        item: impl Serialize,
        wire: &WireLimits<'_>,
    ) -> Result<serde_json::Value, CauseCodecError> {
        struct Counter<'a> {
            bounds: &'a filament_exact::Bounds,
            bytes: usize,
            stopped: Option<Stop>,
        }
        impl std::io::Write for Counter<'_> {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                if let Err(stop) = self.bounds.poll() {
                    self.stopped = Some(stop);
                    return Err(std::io::Error::other("outcome wire sizing stopped"));
                }
                self.bytes = self
                    .bytes
                    .checked_add(bytes.len())
                    .ok_or_else(|| std::io::Error::other("outcome size overflow"))?;
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut counter = Counter {
            bounds: wire.bounds,
            bytes: 0,
            stopped: None,
        };
        let result = serde_json::to_writer(&mut counter, &item);
        if let Some(stop) = counter.stopped {
            return Err(CauseCodecError::Stopped(stop));
        }
        result?;
        let _storage = wire
            .storage
            .reserve(filament_exact::length_amount(counter.bytes))?;
        let value = serde_json::to_value(item)?;
        wire.bounds.poll()?;
        Ok(value)
    }

    fn borrow_terminal_diagnostics<A>(
        self,
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
    ) -> OutcomeItem<&RecordedDiagnosticStream> {
        match self.try_map_load_buffering_diagnostics(|_| {
            Ok::<_, Box<(Option<RecordedDiagnosticStream>, core::convert::Infallible)>>(
                record.load_buffering_diagnostics(),
            )
        }) {
            Ok(item) => item,
            Err((_, never)) => match never {},
        }
    }

    /// Build an analyze item under the originating request's bounds.
    #[implements("FR-286-AC-14", "FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn from_analyze_using<A>(
        record: &mut fsl_replay_base::proof_result::TerminalStorage<A>,
        counterexample: Option<serde_json::Value>,
        undefined: Option<(String, String, Option<MalformedNumberDetail>)>,
        owner: &mut OutputAdmission,
        wire: &WireLimits<'_>,
    ) -> Result<Self, OutcomeItemError> {
        let mut item = Self::analyze_item_using(record, counterexample, undefined, owner, wire)?;
        item.load_buffering_diagnostics = take_load_buffering_diagnostics(record);
        Ok(item)
    }

    /// Fund an analyze item's complete wire form while borrowing its original
    /// terminal evidence and diagnostic stream from the same request.
    #[implements("FR-286-AC-14", "FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn wire_from_analyze_using<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        counterexample: Option<serde_json::Value>,
        undefined: Option<(String, String, Option<MalformedNumberDetail>)>,
        owner: &mut OutputAdmission,
        wire: &WireLimits<'_>,
    ) -> Result<serde_json::Value, OutcomeItemError> {
        let item = Self::analyze_item_using(record, counterexample, undefined, owner, wire)?
            .borrow_terminal_diagnostics(record);
        Ok(Self::materialize_wire(item, wire)?)
    }

    #[implements("FR-286-AC-4", "FR-286-AC-14", "FSpec-FR-331-AC-87")]
    fn analyze_item_using<A>(
        record: &fsl_replay_base::proof_result::TerminalStorage<A>,
        counterexample: Option<serde_json::Value>,
        undefined: Option<(String, String, Option<MalformedNumberDetail>)>,
        owner: &mut OutputAdmission,
        wire: &WireLimits<'_>,
    ) -> Result<Self, OutcomeItemError> {
        wire.bounds.poll().map_err(CauseCodecError::from)?;
        let mut item = match undefined {
            Some((at, cause, detail)) if matches!(record.value(), TerminalValue::Refuted) => {
                Self::analyze_undefined_evaluation(record.request_index(), at, cause, detail)?
            }
            _ => Self::terminal_item_using(record, owner, wire)?,
        };
        if item.label == ItemLabel::Refuted {
            let counterexample = counterexample.ok_or(OutcomeItemError::MissingCounterexample)?;
            item.counterexample = Some(VerdictOutput::Native(counterexample));
        }
        Ok(item)
    }

    /// The item an `analyze` or `prove` terminal record settles, with the
    /// wire spelling of the record's one counterexample (FR-286 "Analyze
    /// items and their counterexamples"). Only a `refuted` item carries it. A
    /// refutation by a claim evaluation undefined at a state, given as
    /// `undefined` (where, why, optional typed detail), is `refuted` with
    /// cause `undefined-evaluation` (FR-281).
    ///
    /// # Errors
    ///
    /// [`OutcomeItemError::MissingCounterexample`] for a `refuted` record
    /// given no counterexample; no item is built.
    pub fn from_analyze(
        record: &mut TerminalRecord,
        counterexample: Option<serde_json::Value>,
        undefined: Option<(String, String, Option<MalformedNumberDetail>)>,
    ) -> Result<Self, OutcomeItemError> {
        let mut item = match undefined {
            Some((at, cause, detail)) if matches!(record.value(), TerminalValue::Refuted) => {
                Self::analyze_undefined_evaluation(record.request_index(), at, cause, detail)?
            }
            _ => Self::terminal_item(record),
        };
        if item.label == ItemLabel::Refuted {
            item.counterexample = Some(VerdictOutput::Native(
                counterexample.ok_or(OutcomeItemError::MissingCounterexample)?,
            ));
        }
        item.load_buffering_diagnostics = take_load_buffering_diagnostics(record);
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
            Some(diagnostic::item_diagnostic(
                diagnostic.code(),
                diagnostic.cause(),
                detail,
            )),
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
            selection: None,
            record: Some(OutcomeItemRecord {
                result: None,
                settled_by: accounting::AccountingSettlement::Disposition,
                backend: None,
                seed: None,
                witness_samples: None,
                diagnostic: diagnostic.clone(),
                producer_stop: None,
            }),
            result: None,
            label: ItemLabel::Declined,
            cause: ItemCauseMember::Omitted {},
            diagnostic,
            diagnostics: ItemDiagnostics::empty(),
            basis: None,
            certification: None,
            cross_check: None,
            accounting: recording_accounting::OutcomeAccounting::from_identity(
                index,
                accounting::AccountingSettlement::Disposition,
            ),
            load_buffering_diagnostics: None,
            measured: None,
            verdict: None,
            notes: Vec::new(),
            stop: None,
            position: None,
            counterexample: None,
            decisive: None,
            witness: None,
            member_reads: None,
            evidence: None,
            certificate_document: None,
            instance: None,
            count: None,
            min_count: None,
            clause: None,
            axes: None,
            correction: None,
            protocol_conformance: None,
            shared_recording_output: Some(row),
            category,
            cause_storage: None,
        }
    }

    /// Share the protected original accounting without a second copy or allocation.
    #[must_use]
    #[implements("FR-621-AC-42")]
    pub fn with_recording_accounting_owner(
        mut self,
        original: recording_accounting::RecordedRecordingAccounting,
    ) -> Self {
        self.accounting = recording_accounting::OutcomeAccounting::from_recording_owner(original);
        self
    }

    /// Preserve original recording accounting, including its actual refusal.
    #[must_use]
    #[implements("FR-621-AC-42")]
    pub fn with_recording_accounting(
        mut self,
        original: Result<accounting::ItemAccounting, accounting::AccountingError>,
    ) -> Self {
        self.accounting =
            recording_accounting::OutcomeAccounting::from_original_recording(original);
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
    pub fn from_state_graph_using<A>(
        record: &mut fsl_replay_base::proof_result::TerminalStorage<A>,
        graph: &fsl_replay_settle::model_check::graph_settle::StateGraphRecord,
        owner: &mut OutputAdmission,
        wire: &WireLimits<'_>,
    ) -> Result<Self, OutcomeItemError> {
        let mut item = Self::from_terminal_using(record, owner, wire)?;
        item.accounting =
            recording_accounting::OutcomeAccounting::from_graph(record.request_index(), graph);
        let output_record = item
            .record
            .as_mut()
            .expect("a state-graph item has its terminal record");
        output_record.seed = Some(graph.seed().to_string());
        output_record.witness_samples = Some(graph.witness_samples());
        item.stop = graph
            .stop()
            .filter(|stop| stop.setting.is_some() && stop.bound.is_some())
            .cloned();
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
        instance: Option<ReferenceOutput>,
        counterexample: Option<ReferenceOutput>,
        evidence: Option<ReferenceOutput>,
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
        Self::undefined_evaluation_item(request_index, ItemCause::undefined_evaluation(at, cause))
    }

    fn analyze_undefined_evaluation(
        index: RequestIndex,
        at: String,
        cause: String,
        detail: Option<MalformedNumberDetail>,
    ) -> Result<Self, OutcomeItemError> {
        if !undefined_detail_matches(&cause, detail.is_some()) {
            return Err(CauseCodecError::Value("undefined evaluation detail").into());
        }
        let cause = ItemCause::undefined_evaluation(at, cause).with_malformed_number_detail(detail);
        Ok(Self::undefined_evaluation_item(index, cause))
    }

    fn undefined_evaluation_item(request_index: RequestIndex, cause: ItemCause) -> Self {
        Self {
            request_index: request_index.get(),
            selection: None,
            record: Some(OutcomeItemRecord {
                result: None,
                settled_by: accounting::AccountingSettlement::Result,
                backend: None,
                seed: None,
                witness_samples: None,
                diagnostic: None,
                producer_stop: None,
            }),
            result: Some(ItemLabel::Refuted),
            label: ItemLabel::Refuted,
            cause: ItemCauseMember::Present {
                cause: Some(Box::new(cause)),
            },
            diagnostic: None,
            diagnostics: ItemDiagnostics::empty(),
            basis: None,
            certification: None,
            cross_check: None,
            accounting: recording_accounting::OutcomeAccounting::from_identity(
                request_index,
                accounting::AccountingSettlement::Result,
            ),
            load_buffering_diagnostics: None,
            measured: None,
            verdict: None,
            notes: Vec::new(),
            stop: None,
            position: None,
            counterexample: None,
            decisive: None,
            witness: None,
            member_reads: None,
            evidence: None,
            certificate_document: None,
            instance: None,
            count: None,
            min_count: None,
            clause: None,
            axes: None,
            correction: None,
            protocol_conformance: None,
            shared_recording_output: None,
            category: Category::Violation,
            cause_storage: None,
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
    #[implements("FR-286-AC-46")]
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
            selection: None,
            record: None,
            result: Some(result),
            label: result,
            diagnostic: clause_run_diagnostic(report),
            diagnostics: ItemDiagnostics::empty(),
            cause: ItemCauseMember::Present {
                cause: record
                    .stop
                    .map_or_else(
                        || clause_run_cause(report, clause),
                        |stop| {
                            Some(ItemCause {
                                stop: Some(stop),
                                ..ItemCause::kind("stopped")
                            })
                        },
                    )
                    .map(Box::new),
            },
            position: record.position,
            counterexample: record.counterexample.map(VerdictOutput::Native),
            decisive: record.decisive,
            witness: record.witness,
            member_reads: record.member_reads,
            evidence: None,
            certificate_document: None,
            instance: None,
            count: record.count,
            min_count: record.min_count,
            basis: None,
            certification: None,
            cross_check: None,
            accounting: recording_accounting::OutcomeAccounting::empty(),
            load_buffering_diagnostics: None,
            measured: None,
            verdict: None,
            notes: Vec::new(),
            stop: None,
            clause: Some(clause.to_owned()),
            axes: Some(report.axes()),
            correction: report.finite_window.as_ref().and_then(|window| {
                use fsl_replay_clause::spine::clause::FiniteWindowReportView;
                let record = match window {
                    FiniteWindowReportView::Owned(window) => window.correction.as_ref(),
                    FiniteWindowReportView::Shared(window) => window.correction.as_ref(),
                };
                record.map(|record| ClauseCorrectionOutput(std::sync::Arc::clone(record)))
            }),
            protocol_conformance: None,
            shared_recording_output: None,
            category,
            cause_storage: None,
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
    /// [`fsl_replay_base::outcome::unspelled::UnspelledMember::at`].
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
        .filter(|witness| {
            !matches!(
                &witness.value,
                fsl_replay_base::statistical::verdict::WitnessValue::Undefined(_)
            )
        })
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
    Some(diagnostic::item_diagnostic(
        code,
        cause,
        ItemDiagnosticDetail::Ordinary(detail),
    ))
}

#[implements("FR-286-AC-11", "FR-286-AC-12")]
#[implements("FR-276-AC-7")]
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
            TemporalVerdict::Undefined { at, cause } => Some(
                ItemCause::undefined_evaluation(format!("position {at}"), cause.reason())
                    .with_malformed_number_detail(cause.malformed_number_detail()),
            ),
            TemporalVerdict::SharedWindowUndefined(evaluation) => {
                let fsl_eval::temporal::WindowVerdict::Undefined(undefined) =
                    &evaluation.as_inner().verdict
                else {
                    // The item-record reader rejects this source shape before cause projection.
                    return None;
                };
                Some(
                    ItemCause::undefined_evaluation(
                        format!("position {}", undefined.at.index()),
                        undefined_reason(&undefined.cause),
                    )
                    .with_malformed_number_detail(
                        MalformedNumberDetail::from_cause(&undefined.cause),
                    ),
                )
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
            TemporalVerdict::Incomplete(_) | TemporalVerdict::ExpansionLimitReached(_) => None,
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
            fields: admission_cause_fields(record),
            locus: snapshot_admission_locus(record, document, path.as_deref())
                .map(ItemLocus::Outcome),
            ..ItemCause::kind("")
        }),
        ClauseDisposition::ArgumentRefusal(refusal) if refusal.cancel_cause().is_some() => {
            Some(ItemCause {
                source: refusal.cancel_cause(),
                ..ItemCause::kind("cancelled")
            })
        }
        ClauseDisposition::Evaluate(CallOutcome::Undefined {
            reason,
            detail,
            location,
            ..
        }) => Some(
            location
                .as_ref()
                .map_or_else(
                    || ItemCause::undefined_evaluation(clause, *reason),
                    |location| ItemCause::undefined_evaluation_at(location, *reason),
                )
                .with_malformed_number_detail(*detail),
        ),
        ClauseDisposition::Compile(refusal) => {
            if let Some(cause) = checker_stop_cause(refusal) {
                return Some(cause);
            }
            if has_timed_trace_subject_refusal(refusal) {
                classify_clause_run(report)
                    .classification
                    .causes
                    .first()
                    .map(|cause| ItemCause {
                        code: Some(cause.code.as_str().to_owned()),
                        message: Some(refusal.to_string()),
                        ..ItemCause::kind(cause.cause.unwrap_or_else(|| cause.code.as_str()))
                    })
            } else {
                classified_cause(report)
            }
        }
        ClauseDisposition::Evaluate(CallOutcome::Incomplete(_)) => None,
        ClauseDisposition::ArgumentRefusal(refusal) => match refusal.as_ref() {
            RunRefusal::Stopped(_) => None,
            RunRefusal::KernelStop(stop) => {
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                Some(ItemCause {
                    code: Some(code.as_str().to_owned()),
                    ..ItemCause::kind(cause)
                })
            }
            _ => classified_cause(report),
        },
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
        _ => classified_cause(report),
    }
}

/// The members of a refused snapshot that name where the refusal is (the
/// population, object key and member), as the item cause's `fields`.
fn admission_cause_fields(
    record: &filament_semantic_value::admission::AdmissionRecord,
) -> Option<serde_json::Value> {
    let fields: serde_json::Map<String, serde_json::Value> = record
        .fields
        .iter()
        .map(|(name, value)| (name.to_string(), serde_json::Value::String(value.clone())))
        .collect();
    (!fields.is_empty()).then_some(serde_json::Value::Object(fields))
}

/// Project the checker refusal's retained kernel stop before its catalog
/// classification loses the bound and needed size.
fn checker_stop_cause(refusal: &CompileRefusal) -> Option<ItemCause> {
    use filament_exact::{PhysicalStop, Stop};
    let CompileRefusal::Check { refusals } = refusal else {
        return None;
    };
    let fsl_semantics::check::CheckCause::Stopped(stop) = refusals.head().cause.unwrapped() else {
        return None;
    };
    let mut item = ItemCause {
        code: Some(refusal.code().as_str().to_owned()),
        ..ItemCause::kind("limit-reached")
    };
    match stop {
        Stop::ValueLimit {
            limit,
            bound,
            needed,
        } => {
            let setting = fsl_foundation::stop_record::limit_setting(*limit);
            fill_bound_stop(
                &mut item,
                setting.rsplit('.').next().unwrap_or(setting),
                Some(setting),
                Some(*bound),
                Some(*needed),
            );
        }
        Stop::Physical(PhysicalStop::WorkspaceLimit {
            bound, requested, ..
        }) => {
            // A kernel storage stop retains the byte bound. The checker
            // refusal does not name the particular route storage setting.
            fill_bound_stop(
                &mut item,
                StopCause::StorageLimit.as_str(),
                None,
                Some(*bound),
                Some(*requested),
            );
        }
        Stop::Cancelled { cause } => {
            item.kind = Some("cancelled");
            item.source = Some(*cause);
        }
        // Keep the established allocation, capacity and semantic diagnostics.
        Stop::Physical(PhysicalStop::Allocation { .. } | PhysicalStop::Capacity { .. })
        | Stop::Semantic(_) => return None,
    }
    Some(item)
}

/// The first cause the clause-run classification names.
fn classified_cause(report: &ClauseRunReport) -> Option<ItemCause> {
    classify_clause_run(report)
        .classification
        .causes
        .first()
        .map(|cause| ItemCause {
            code: Some(cause.code.as_str().to_owned()),
            ..ItemCause::kind(cause.cause.unwrap_or_else(|| cause.code.as_str()))
        })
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

/// The fixed bounds and storage of an outcome writer or reader that takes no
/// route context: the context the shared serde impls use.
fn writer_context() -> (
    &'static filament_exact::Bounds,
    &'static filament_exact::StorageBudget,
) {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    (bounds, storage)
}

/// The identity-text limits of [`writer_context`].
fn writer_wire_limits() -> fsl_foundation::identity_text::WireLimits<'static> {
    let (bounds, storage) = writer_context();
    fsl_foundation::identity_text::WireLimits::new(bounds, storage)
}

/// The cancellation source of a deadline or cancel stop; `None` for a bound.
fn stop_source(stop: &StopRecord) -> Option<CancelCause> {
    match stop.cause {
        StopCause::Cancelled => Some(CancelCause::Requested),
        StopCause::Deadline => Some(CancelCause::Deadline),
        StopCause::ValueLimit
        | StopCause::StorageLimit
        | StopCause::SearchLimit
        | StopCause::LiveFrames
        | StopCause::InputLimit => None,
    }
}

fn interrupted_incomplete(source: CancelCause) -> IncompleteCause {
    let stop =
        StopRecord::from_kernel(Stop::Cancelled { cause: source }, "storage.workspace_bytes")
            .expect("deadline and cancellation are common stop records");
    IncompleteCause::Stopped {
        stop: Box::new(stop),
    }
}

/// Fill `item` from a stop record (FR-286): a bound names its limit, the
/// configured bound, the setting that raises it and what was needed; a
/// deadline or cancellation names its source. A stop is never a verdict.
fn fill_stop(item: &mut ItemCause, stop: &StopRecord) {
    if let Some(source) = stop_source(stop) {
        item.source = Some(source);
        return;
    }
    fill_bound_stop(
        item,
        stop_limit_name(stop),
        stop.setting,
        stop.bound,
        stop.needed.map(|needed| needed.amount),
    );
}

/// The sample count a fixed-N statistical preflight stop needed (FR-191), the
/// one named-limit stop FR-331 writes a `required` member for.
fn required_count(stop: &StopRecord) -> Option<u64> {
    let (ModelCheckLimit::Statistical(_), _) = ModelCheckLimit::reached(stop)? else {
        return None;
    };
    if stop.cause != fsl_foundation::stop_record::StopCause::SearchLimit {
        return None;
    }
    match stop.needed?.amount {
        Needed::Exact(count) => Some(count),
        Needed::AtLeast(_) | Needed::Unrepresentable => None,
    }
}

fn fill_bound_stop(
    item: &mut ItemCause,
    limit: &'static str,
    setting: Option<&'static str>,
    bound: Option<u64>,
    needed: Option<Needed>,
) {
    item.limit = Some(CauseLimit::Name(limit));
    item.value = bound;
    item.counter = needed.map(|needed| match needed {
        Needed::Exact(amount) | Needed::AtLeast(amount) => amount.to_string(),
        Needed::Unrepresentable => "unrepresentable".to_owned(),
    });
    item.bound = bound.map(|bound| bound.to_string());
    item.field = Some(limit);
    item.setting = setting;
}

/// The item cause of an FR-331 incomplete cause.
#[implements("FSpec-FR-331-AC-74", "FR-277-AC-4", "FR-621-AC-52")]
fn incomplete_item_cause(cause: &IncompleteCause) -> ItemCause {
    use fsl_foundation::native_execution_limits::NativeExecutionLimit;

    let kind = match cause {
        IncompleteCause::Stopped { stop } if stop_source(stop).is_some() => "cancelled",
        IncompleteCause::StoppedAtProducer { .. } => "stopped",
        IncompleteCause::Stopped { .. } => "limit-reached",
        _ => cause.as_str(),
    };
    let mut item = ItemCause::kind(kind);
    match cause {
        // A reached search bound writes FR-331's `limit-reached` members
        // only: the result-entry reader admits no other.
        IncompleteCause::Stopped { stop } if NativeExecutionLimit::from_stop(stop).is_some() => {
            item = ItemCause::kind("stopped");
            item.stop = Some(Box::new(
                serde_json::to_value(stop.wire(|_| serde_json::Value::Null))
                    .expect("native resident admission stops have a portable JSON wire"),
            ));
        }
        IncompleteCause::Stopped { stop } => match ModelCheckLimit::reached(stop) {
            Some((limit, value)) if stop_source(stop).is_none() => {
                item.limit = Some(CauseLimit::Name(limit.as_str()));
                item.value = Some(value);
                item.setting = Some(limit.setting());
                item.required = required_count(stop).map(|count| count.to_string());
            }
            _ => item = stop_cause(stop, "limit-reached", None),
        },
        IncompleteCause::StoppedAtProducer {
            stop,
            producer_locus,
        } => {
            item = ItemCause::kind("stopped");
            item.stop = Some(Box::new(
                serde_json::to_value(stop.wire(|_| serde_json::Value::Null))
                    .expect("FR-286 stop record has a portable JSON wire"),
            ));
            item.producer_locus = Some(
                fsl_replay_base::result::terminal_data::ProducerLocusWire::from_source_use(
                    *producer_locus,
                ),
            );
        }
        IncompleteCause::IdleTailUndecided(stop) => {
            item.state = Some((&stop.state).into());
            item.search_reason = Some(stop.reason.as_str());
        }
        IncompleteCause::PrecisionBudget { lower, upper } => {
            item.lower = exact_rational_wire(lower);
            item.upper = exact_rational_wire(upper);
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
        IncompleteCause::KernelStopped(stop) => {
            let (code, cause) = fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
            item.code = Some(code.as_str().to_owned());
            item.kind = Some(cause);
        }
        IncompleteCause::TimedOut | IncompleteCause::ResourceExhausted => {}
        IncompleteCause::FamilySemanticIncomplete(_)
        | IncompleteCause::RetainedFamilySemanticIncomplete(_)
        | IncompleteCause::SharedFamilySemanticIncomplete(_) => {}
    }
    item
}

/// The decimal spelling of a required sample count. This projection has no
/// route context, so a count past `u64` is spelled under the fixed serde
/// context; `None` when even that context cannot spell it.
fn spelled_count(count: &filament_exact::Integer) -> Option<String> {
    if let Some(count) = count.to_u64() {
        return Some(count.to_string());
    }
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    fsl_foundation::diagnostic::Spelling::new(bounds, storage)
        .integer(count)
        .ok()
}

/// An endpoint's `{numerator, denominator}` object. The record spelled its
/// parts under the run's bounds, so this only copies the two strings.
fn exact_rational_wire(value: &ExactRational) -> Option<serde_json::Value> {
    serde_json::to_value(value).ok()
}

/// The item cause of a stop: `kind` for a bound, `cancelled` with its source
/// for a deadline or cancellation.
fn stop_cause(stop: &StopRecord, kind: &'static str, code: Option<&'static str>) -> ItemCause {
    let kind = if stop_source(stop).is_some() {
        "cancelled"
    } else {
        kind
    };
    let mut item = ItemCause {
        code: code.map(str::to_owned),
        ..ItemCause::kind(kind)
    };
    fill_stop(&mut item, stop);
    item
}

fn pointer_member(pointer: &str) -> Option<String> {
    let token = pointer.rsplit('/').next()?;
    if token.is_empty() && pointer.is_empty() {
        return None;
    }
    Some(token.replace("~1", "/").replace("~0", "~"))
}

/// A completed call's value, in FR-650's run value form.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
pub struct ResultValue(OwnedJson);

impl ResultValue {
    /// The value's JSON form.
    pub fn form(&self) -> &serde_json::Value {
        self.0.as_json()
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
        /// Required malformed-number diagnostic detail.
        #[serde(skip_serializing_if = "Option::is_none")]
        detail: Option<MalformedNumberDetail>,
        /// The original reached conversion's catalog identity.
        #[serde(skip_serializing_if = "Option::is_none")]
        operation: Option<&'static str>,
        /// The original reached expression for an indexed malformed number.
        #[serde(skip_serializing_if = "Option::is_none")]
        location: Option<ExpressionLocationWire>,
    },
    /// An accounting limit stopped the call.
    Incomplete {
        /// The exhausted limit.
        limit: ResultLimit,
    },
    /// A semantic family incomplete cause, distinct from a bound stop.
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

impl From<&fsl_replay_base::outcome::front_end_values::ParseReport> for ParsedOutcome {
    #[implements("FR-663-AC-7")]
    fn from(report: &fsl_replay_base::outcome::front_end_values::ParseReport) -> Self {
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
            ],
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
    native_fences: Option<fsl_replay_spine::spine::NativeFenceReport>,
    #[cfg(feature = "filament-extraction")]
    filament_fences: Option<fsl_replay_spine::spine::FenceReport>,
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
        diagnostic: Box<OutcomeDiagnostic>,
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
    /// Attribute the complete artifact to its authenticated checked
    /// occurrence, spelling the identities under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop when an identity's spelling exceeds a bound.
    #[implements("FR-286-AC-44")]
    pub fn whole_artifact(
        occurrence: &filament_semantic_value::provenance::OccurrenceKey,
        byte_len: usize,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self::new(
            occurrence
                .node()
                .to_identity_text(bounds, storage)?
                .as_str()
                .to_owned(),
            occurrence.render(bounds, storage)?,
            0,
            u64::try_from(byte_len).expect("supported pointer widths fit in u64"),
        ))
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

    /// Resolve accounting references in the request's own or named dependency
    /// graph, under the reading route's bounds and live storage owner.
    ///
    /// # Errors
    /// The outer error is the route's stop. The inner error is the exact item
    /// scope or reference refusal; a node's package does not select a graph.
    #[implements("FR-621-AC-38")]
    pub fn validate_accounting_references(
        &self,
        own: &fsl_package_base::wire_id::WireGraph,
        dependencies: &BTreeMap<String, fsl_package_base::wire_id::WireGraph>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Result<(), OutcomeReadError>, filament_exact::Stop> {
        for (position, accounting) in self.accounting.iter().enumerate() {
            bounds.poll()?;
            let Some(accounting) = accounting else {
                continue;
            };
            let item = &self.items[position];
            let graph = match item.get("package") {
                Some(serde_json::Value::String(package)) => {
                    let Some(graph) = dependencies.get(package) else {
                        return Ok(Err(OutcomeReadError::Schema(LocatedReason::new(
                            format!("/items/{position}/package"),
                            "accounting names an unknown dependency graph".to_owned(),
                        ))));
                    };
                    graph
                }
                Some(_) => {
                    return Ok(Err(OutcomeReadError::Schema(LocatedReason::new(
                        format!("/items/{position}/package"),
                        "an item package names a dependency".to_owned(),
                    ))));
                }
                None => own,
            };
            match accounting.validate_references_in(graph, bounds, storage) {
                Ok(()) => {}
                Err(accounting::AccountingReadError::Stopped(stop)) => return Err(stop),
                Err(
                    error @ (accounting::AccountingReadError::Graph(_)
                    | accounting::AccountingReadError::Member(_)
                    | accounting::AccountingReadError::Contract(_)),
                ) => {
                    return Ok(Err(OutcomeReadError::Schema(LocatedReason::new(
                        format!("/items/{position}/accounting"),
                        error.to_string(),
                    ))))
                }
            }
        }
        Ok(Ok(()))
    }
    /// Build and validate a settled `prove` document through the published
    /// outcome schema. Source and package settlement share this constructor.
    #[implements("FSpec-FR-833-AC-20")]
    #[ix_trace_rs::string_edge]
    pub fn prove(value: serde_json::Value) -> Result<Self, OutcomeReadError> {
        if value.get("operation").and_then(serde_json::Value::as_str) != Some("prove") {
            return Err(OutcomeReadError::Schema(LocatedReason::new(
                "/operation".to_owned(),
                "the prove document builder requires operation `prove`".to_owned(),
            )));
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
    limits: ReplayLimits,
) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    read_outcome_document_in_context(bytes, Some(limits), None)
}

/// Read diagnostics against an explicit input bound and the actual caller route/grant.
///
/// # Errors
/// Preserves canonical/schema/member refusals and diagnostic context failures.
#[implements("FSpec-FR-331-AC-81")]
pub fn read_outcome_document_with_diagnostics(
    bytes: &[u8],
    limits: ReplayLimits,
    context: &DiagnosticReadContext<'_>,
) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    read_outcome_document_in_context(bytes, Some(limits), Some(context))
}

#[implements("FSpec-FR-331-AC-81")]
fn read_outcome_document_in_context(
    bytes: &[u8],
    limits: Option<ReplayLimits>,
    context: Option<&DiagnosticReadContext<'_>>,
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

/// Admit the FR-286 producer-stop form only on an incomplete disposition
/// record, with a typed source locus and catalog payload derived from its stop.
#[implements("FR-621-AC-52")]
fn validate_producer_stop_item(
    item: &serde_json::Value,
    index: usize,
) -> Result<(), OutcomeReadError> {
    use fsl_foundation::stop_record::{StopCause, StopUnit};
    use fsl_replay_base::result::terminal_data::ProducerLocusWire;

    let fail = |member: &str, message: &str| {
        OutcomeReadError::Schema(LocatedReason::new(
            format!("/items/{index}{member}"),
            message.to_owned(),
        ))
    };
    let Some(record) = item.get("record").and_then(serde_json::Value::as_object) else {
        return Ok(());
    };
    let producer_owner = match record.get("producer_stop") {
        None => ProducerStopOwner::Legacy,
        Some(value) => ProducerStopOwner::Tagged(
            serde_json::from_value::<ProducerStopKind>(value.clone()).map_err(|_| {
                fail(
                "/record/producer_stop",
                "producer stop owner is malformed",
                )
            })?,
        ),
    };
    let typed_source_use = matches!(
        producer_owner,
        ProducerStopOwner::Tagged(ProducerStopKind::SourceUse)
    );
    let Some(cause) = record
        .get("cause")
        .or_else(|| item.get("cause"))
        .and_then(serde_json::Value::as_object)
    else {
        let source_use_diagnostic = has_source_use_limit_diagnostic(record)
            || item
                .as_object()
                .is_some_and(has_source_use_limit_diagnostic);
        return if typed_source_use
            || record.get("settled_by").and_then(serde_json::Value::as_str) == Some("disposition")
                && record
                    .get("result")
                    .or_else(|| item.get("result"))
                    .and_then(serde_json::Value::as_str)
                    == Some("incomplete")
                && source_use_diagnostic
        {
            Err(fail(
                "/record/cause",
                "source-use disposition is missing its stopped cause",
            ))
        } else {
            Ok(())
        };
    };
    let has_locus = cause.contains_key("producer_locus");
    let source_setting = cause
        .get("stop")
        .and_then(|stop| stop.get("setting"))
        .and_then(serde_json::Value::as_str)
        .is_some_and(|setting| {
            matches!(
                setting,
                "emit.use_location_steps" | "emit.use_location_storage"
            )
        });
    let incomplete_disposition = record.get("settled_by").and_then(serde_json::Value::as_str)
        == Some("disposition")
        && record
            .get("result")
            .or_else(|| item.get("result"))
            .and_then(serde_json::Value::as_str)
            == Some("incomplete");
    let source_diagnostic = incomplete_disposition
        && (has_source_use_limit_diagnostic(record)
            || item
                .as_object()
                .is_some_and(has_source_use_limit_diagnostic));
    let producer_disposition = typed_source_use
        || has_locus
        || source_diagnostic
        || (incomplete_disposition
            && source_setting
            && cause.get("kind").and_then(serde_json::Value::as_str) == Some("stopped"));
    if !producer_disposition {
        return Ok(());
    }
    let Some(stop_value) = cause.get("stop") else {
        return Err(fail(
            "/record/cause/stop",
            "source-use disposition is missing its FR-286 stop",
        ));
    };
    let stop = fsl_replay_spine::spine::native_result::read_result_entry_stop(stop_value).map_err(
        |_| {
            fail(
                "/record/cause/stop",
                "producer stop has an invalid FR-286 stop",
            )
        },
    )?;
    let exceeds_bound = |needed: fsl_foundation::stop_record::StopNeeded| match needed.amount {
        filament_exact::Needed::Exact(actual) | filament_exact::Needed::AtLeast(actual) => {
            u128::from(actual) > u128::from(stop.bound.unwrap_or(0))
        }
        filament_exact::Needed::Unrepresentable => true,
    };
    let source_use_stop = match stop.setting {
        Some("emit.use_location_steps") => {
            stop.cause == StopCause::SearchLimit
                && stop
                    .needed
                    .is_some_and(|needed| needed.unit == StopUnit::Count && exceeds_bound(needed))
        }
        Some("emit.use_location_storage") => {
            stop.cause == StopCause::StorageLimit
                && stop
                    .needed
                    .is_some_and(|needed| needed.unit == StopUnit::Bytes && exceeds_bound(needed))
        }
        _ => false,
    };
    if !source_use_stop && has_locus {
        return Err(fail(
            "/record/cause/producer_locus",
            "producer locus requires a matching source-use stop",
        ));
    }
    if !source_use_stop {
        return if source_setting || source_diagnostic {
            Err(fail(
                "/record/cause/stop",
                "diagnostic source-use setting disagrees with stop",
            ))
        } else {
            Ok(())
        };
    }
    if !has_locus {
        return Err(fail(
            "/record/cause/producer_locus",
            "source-use stop is missing its producer locus",
        ));
    }
    let record_result = record
        .get("result")
        .or_else(|| item.get("result"))
        .and_then(serde_json::Value::as_str);
    let nested_cause = record.get("cause").is_some();
    if cause.len() != 3
        || (!typed_source_use
            && (record.len() != 4
                || !nested_cause
                || item.get("cause").is_some()
                || !record.contains_key("result")
                || !record.contains_key("diagnostic")))
        || cause.get("kind").and_then(serde_json::Value::as_str) != Some("stopped")
        || record.get("settled_by").and_then(serde_json::Value::as_str) != Some("disposition")
        || record_result != Some("incomplete")
        || (!typed_source_use && !item.get("request").is_some_and(serde_json::Value::is_null))
        || (typed_source_use && nested_cause && record.len() != 5)
    {
        return Err(fail(
            "/record/cause",
            "producer stop requires an incomplete disposition",
        ));
    }
    let locus_value = cause
        .get("producer_locus")
        .ok_or_else(|| fail("/record/cause/producer_locus", "producer locus is missing"))?;
    let locus: ProducerLocusWire = serde_json::from_value(locus_value.clone()).map_err(|_| {
        fail(
            "/record/cause/producer_locus",
            "producer locus is malformed",
        )
    })?;
    if locus.clone().into_source_use().is_none() {
        return Err(fail(
            "/record/cause/producer_locus/index",
            "producer locus index is not canonical",
        ));
    }
    let storage_locus = matches!(
        locus,
        ProducerLocusWire::SourceDeclaration { .. } | ProducerLocusWire::CompositeAlias { .. }
    );
    if (stop.setting == Some("emit.use_location_storage")) != storage_locus {
        return Err(fail(
            "/record/cause/producer_locus",
            "producer locus kind does not match the source-use stop setting",
        ));
    }
    let diagnostic = record
        .get("diagnostic")
        .or_else(|| item.get("diagnostic"))
        .and_then(serde_json::Value::as_object)
        .ok_or_else(|| fail("/record/diagnostic", "producer stop diagnostic is missing"))?;
    if diagnostic.len() != 3 {
        return Err(fail(
            "/record/diagnostic",
            "producer stop diagnostic has an invalid shape",
        ));
    }
    let code_text = diagnostic
        .get("code")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| fail("/record/diagnostic/code", "diagnostic code is missing"))?;
    let code = fsl_foundation::diagnostic::Code::from_code(code_text)
        .ok_or_else(|| fail("/record/diagnostic/code", "diagnostic code is unknown"))?;
    let catalog_cause = diagnostic
        .get("cause")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| fail("/record/diagnostic/cause", "diagnostic cause is missing"))?;
    let expected_catalog = fsl_foundation::stop_record::stage_limit_code(&stop);
    if code.as_str() != expected_catalog.code() || catalog_cause != expected_catalog.cause() {
        return Err(fail(
            "/record/diagnostic",
            "diagnostic catalog does not match the producer stop",
        ));
    }
    let setting = stop
        .setting
        .and_then(fsl_foundation::Setting::from_name)
        .ok_or_else(|| fail("/record/cause/stop/setting", "stop setting is unknown"))?;
    let bound = stop
        .bound
        .ok_or_else(|| fail("/record/cause/stop/bound", "stop bound is missing"))?;
    let actual = stop
        .needed
        .map(|needed| match needed.amount {
            filament_exact::Needed::Exact(value) | filament_exact::Needed::AtLeast(value) => {
                u128::from(value)
            }
            filament_exact::Needed::Unrepresentable => 1_u128 << 64,
        })
        .ok_or_else(|| fail("/record/cause/stop/needed", "stop needed amount is missing"))?;
    let limit = fsl_foundation::diagnostic::LimitExceeded::new(setting, bound, actual);
    let detail = diagnostic
        .get("detail")
        .and_then(serde_json::Value::as_object)
        .ok_or_else(|| fail("/record/diagnostic/detail", "diagnostic detail is missing"))?;
    let expected_detail = BTreeMap::from([
        ("reason".to_owned(), format!("{limit} was reached")),
        ("kind".to_owned(), setting.kind().catalog_cause().to_owned()),
        ("bound".to_owned(), bound.to_string()),
        ("actual".to_owned(), actual.to_string()),
        ("setting".to_owned(), setting.name().to_owned()),
    ]);
    let supplied_detail = detail
        .iter()
        .map(|(key, value)| {
            value
                .as_str()
                .map(|value| (key.clone(), value.to_owned()))
                .ok_or_else(|| fail("/record/diagnostic/detail", "detail fields are text"))
        })
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    if supplied_detail != expected_detail {
        return Err(fail(
            "/record/diagnostic/detail",
            "diagnostic detail does not match the producer stop",
        ));
    }
    Ok(())
}

fn has_source_use_limit_diagnostic(record: &serde_json::Map<String, serde_json::Value>) -> bool {
    let Some(diagnostic) = record
        .get("diagnostic")
        .and_then(serde_json::Value::as_object)
    else {
        return false;
    };
    let Some(detail) = diagnostic
        .get("detail")
        .and_then(serde_json::Value::as_object)
    else {
        return false;
    };
    if detail.len() != 5 {
        return false;
    }
    let Some(setting_name) = detail.get("setting").and_then(serde_json::Value::as_str) else {
        return false;
    };
    let Some(
        setting @ (fsl_foundation::Setting::EmitUseLocationSteps
        | fsl_foundation::Setting::EmitUseLocationStorage),
    ) = fsl_foundation::Setting::from_name(setting_name)
    else {
        return false;
    };
    let Some(bound) = detail
        .get("bound")
        .and_then(serde_json::Value::as_str)
        .and_then(|value| value.parse::<u64>().ok())
    else {
        return false;
    };
    let Some(actual) = detail
        .get("actual")
        .and_then(serde_json::Value::as_str)
        .and_then(|value| value.parse::<u128>().ok())
    else {
        return false;
    };
    if actual <= u128::from(bound)
        || detail.get("kind").and_then(serde_json::Value::as_str)
            != Some(setting.kind().catalog_cause())
    {
        return false;
    }
    diagnostic.get("code").and_then(serde_json::Value::as_str)
        == Some(fsl_foundation::Code::StageLimitExceeded.as_str())
        && diagnostic.get("cause").and_then(serde_json::Value::as_str)
            == Some(setting.kind().catalog_cause())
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

#[implements("FSpec-FR-331-AC-81")]
#[implements("FR-630-AC-15")]
fn read_outcome_document_owned_in_context(
    wire: serde_json::Value,
    context: Option<&DiagnosticReadContext<'_>>,
) -> Result<OutcomeDocumentRead, OutcomeReadError> {
    use fsl_replay_base::outcome::recording;

    let mut accounting_omissions = Vec::new();
    if let Some(items) = wire.get("items").and_then(serde_json::Value::as_array) {
        for (index, item) in items.iter().enumerate() {
            validate_producer_stop_item(item, index)?;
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
    let schema = outcome_schema().map_err(
        |error: fsl_replay_base::outcome::schema::OutcomeSchemaError| {
            OutcomeReadError::SchemaDefinition(error.to_string())
        },
    )?;
    if let Err(errors) = schema.validate(&wire) {
        let error = errors
            .into_iter()
            .next()
            .expect("a failed validation has at least one error");
        return Err(OutcomeReadError::Schema(LocatedReason::new(
            error.instance_path.to_string(),
            error.to_string(),
        )));
    }

    let items = wire
        .get("items")
        .and_then(serde_json::Value::as_array)
        .expect("the schema requires items");
    let check_undefined_detail = |record: &serde_json::Value, reason_member: &str, path: &str| {
        let reason = record
            .get(reason_member)
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                OutcomeReadError::Schema(LocatedReason::new(
                    format!("{path}/{reason_member}"),
                    "undefined outcome requires a textual reason",
                ))
            })?;
        let detail = record.get("detail");
        if !undefined_detail_matches(reason, detail.is_some()) {
            return Err(OutcomeReadError::Schema(LocatedReason::new(
                format!("{path}/detail"),
                "only malformed-number carries required scalar index detail",
            )));
        }
        if let Some(detail) = detail {
            serde_json::from_value::<MalformedNumberDetail>(detail.clone()).map_err(|source| {
                OutcomeReadError::Member {
                    path: format!("{path}/detail"),
                    source,
                }
            })?;
        }
        Ok(())
    };
    if let Some(result) = wire
        .get("result")
        .filter(|result| result["kind"] == "undefined")
    {
        check_undefined_detail(result, "reason", "/result")?;
        if wire["operation"] == "execute" && result["reason"] != "malformed-number" {
            if result.get("operation").is_some() {
                return Err(OutcomeReadError::Schema(LocatedReason::new(
                    "/result/operation",
                    "only malformed-number carries a conversion catalog operation",
                )));
            }
        } else if wire["operation"] == "execute" {
            if result.as_object().is_some_and(|members| {
                members.keys().any(|name| {
                    !matches!(
                        name.as_str(),
                        "kind" | "reason" | "detail" | "operation" | "location"
                    )
                })
            }) {
                return Err(OutcomeReadError::Schema(LocatedReason::new(
                    "/result",
                    "malformed-number carries only its reason, scalar index, and reached conversion",
                )));
            }
            if result["operation"]
                .as_str()
                .and_then(filament_checked::node::admitted_text_conversion_operation)
                .is_none()
            {
                return Err(OutcomeReadError::Schema(LocatedReason::new(
                    "/result/operation",
                    "malformed-number requires a text conversion catalog operation",
                )));
            }
            let path = "/result/location";
            let location = result.get("location").ok_or_else(|| {
                OutcomeReadError::Schema(LocatedReason::new(
                    path,
                    "malformed-number requires the reached expression location",
                ))
            })?;
            serde_json::from_value::<ExpressionLocationWire>(location.clone()).map_err(
                |source| OutcomeReadError::Member {
                    path: path.to_owned(),
                    source,
                },
            )?;
        }
    }
    for (position, item) in items.iter().enumerate() {
        if let Some(cause) = item
            .get("cause")
            .filter(|cause| cause["kind"] == "undefined-evaluation")
        {
            check_undefined_detail(cause, "cause", &format!("/items/{position}/cause"))?;
        }
    }
    // Current item writers put the diagnostic stream beside `record`. The
    // prefix also locates legacy streams nested inside `record`.
    fn member<'a>(
        item: &'a serde_json::Value,
        name: &str,
    ) -> Option<(&'static str, &'a serde_json::Value)> {
        let nested = item.get("record").and_then(|record| record.get(name));
        nested
            .map(|value| ("record/", value))
            .or_else(|| item.get(name).map(|value| ("", value)))
    }
    const STREAM: &str = "load_buffering_diagnostics";
    if let Some(position) = items.iter().position(|item| {
        item.get(STREAM).is_some() && item.get("record").and_then(|r| r.get(STREAM)).is_some()
    }) {
        return Err(OutcomeReadError::Schema(LocatedReason::new(
            format!("/items/{position}/{STREAM}"),
            "an item carries one diagnostic stream",
        )));
    }
    let has_stream = items.iter().any(|item| member(item, STREAM).is_some());
    if context.is_none() && has_stream {
        return Err(DiagnosticReadError::ContextRequired.into());
    }
    if let Some(context) = context {
        let mut streams = Vec::new();
        for (position, item) in items.iter().enumerate() {
            let index = item
                .get("request_index")
                .and_then(serde_json::Value::as_u64)
                .and_then(|index| usize::try_from(index).ok())
                .map(RequestIndex::new)
                .ok_or_else(|| {
                    OutcomeReadError::Schema(LocatedReason::new(
                        format!("/items/{position}/request_index"),
                        "request index is outside the native domain",
                    ))
                })?;
            if !context.items.iter().any(|item| item.request_index == index) {
                return Err(DiagnosticReadError::ItemContext(index).into());
            }
            if streams.iter().any(|(prior, _, _)| *prior == index) {
                return Err(DiagnosticReadError::ItemContext(index).into());
            }
            let stream = member(item, STREAM)
                .map(|(within, value)| {
                    serde_json::from_value::<RecordedDiagnosticStream>(value.clone()).map_err(
                        |source| OutcomeReadError::Member {
                            path: format!("/items/{position}/{within}{STREAM}"),
                            source,
                        },
                    )
                })
                .transpose()?;
            let legacy_pairs = member(item, "warnings")
                .and_then(|(_, warnings)| warnings.as_array())
                .is_some_and(|warnings| {
                    warnings.iter().any(|warning| {
                        warning.get("code").and_then(serde_json::Value::as_str)
                            == Some("memory.load-buffering-shape")
                    })
                });
            streams.push((index, stream, legacy_pairs));
        }
        fsl_replay_base::shared_wire::validate_diagnostic_context(context, |index| {
            streams
                .iter()
                .find(|(candidate, _, _)| *candidate == index)
                .map(|(_, stream, legacy)| (stream.as_ref(), *legacy))
        })?;
    }
    if let Some(rows) = wire
        .pointer("/result/results")
        .and_then(serde_json::Value::as_array)
    {
        for (index, row) in rows.iter().enumerate() {
            refinement_replay::validate_row(row).map_err(|error| {
                let pointer = match &error {
                    CauseCodecError::Shape(pointer) if pointer.starts_with('/') => *pointer,
                    _ => "/disagreement",
                };
                OutcomeReadError::Schema(LocatedReason::new(
                    format!("/result/results/{index}{pointer}"),
                    error.to_string(),
                ))
            })?;
        }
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
                replay.validate_shape().map_err(|error| {
                    OutcomeReadError::Schema(LocatedReason::new(
                        format!("/items/{index}/replay"),
                        error.to_string(),
                    ))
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
            let failure =
                |message| OutcomeReadError::Schema(LocatedReason::new(pointer.clone(), message));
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

/// The settled requirement items of an `execute` call (FR-963): one FR-621
/// item entry per item, written in place of `items`, and FR-635's `registry`.
#[derive(Clone, Debug, Eq, PartialEq)]
struct RequirementItems {
    entries: Vec<serde_json::Value>,
    registry: serde_json::Value,
}

impl OutcomeDocument {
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
    /// The completed call's value, when the result is one.
    #[must_use]
    pub fn completed_value(&self) -> Option<&serde_json::Value> {
        match &self.result {
            Some(OutcomeResult::Execute(ExecuteResult::Completed { value })) => Some(value.form()),
            _ => None,
        }
    }
    /// The document result's serializable data, when present.
    pub fn result_data(&self) -> Option<&impl Serialize> {
        self.result.as_ref()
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
    /// The generated outcome's serializable item data, when present.
    pub fn generate_items_data(&self) -> Option<&impl Serialize> {
        self.generate.as_ref().map(|generated| &generated.items)
    }
    /// The generated outcome's registry entries, when present.
    pub fn generate_registry_data(&self) -> Option<&[serde_json::Value]> {
        self.generate
            .as_ref()
            .map(|generated| generated.registry.as_slice())
    }
    /// The generated outcome's serializable aggregate data, when present.
    pub fn generate_aggregate_data(&self) -> Option<&impl Serialize> {
        self.generate.as_ref().map(|generated| &generated.aggregate)
    }
    /// Whether the original document writes the empty lifecycle members.
    pub fn empty_lifecycle_members(&self) -> bool {
        self.empty_lifecycle_members
    }
    /// The original Filament fence report.
    #[cfg(feature = "filament-extraction")]
    pub fn filament_fences(&self) -> Option<&fsl_replay_spine::spine::FenceReport> {
        self.filament_fences.as_ref()
    }
    /// The serializable Filament fence items, when this is a fence document.
    #[cfg(feature = "filament-extraction")]
    pub fn filament_fence_items_data(&self) -> Option<&impl Serialize> {
        self.filament_fences.as_ref().map(|report| &report.fences)
    }
    /// The serializable native fence items, when this is a native fence document.
    #[cfg(feature = "filament-extraction")]
    pub fn native_fence_items_data(&self) -> Option<&impl Serialize> {
        self.native_fences.as_ref().map(|report| &report.fences)
    }
    /// This document with `last_stage` (FR-286): the greatest stage it entered.
    #[must_use]
    pub fn with_last_stage(mut self, last_stage: Option<OutcomeStage>) -> Self {
        self.last_stage = last_stage;
        self
    }

    /// One check document carrying an independent result for every native fence.
    #[cfg(feature = "filament-extraction")]
    pub fn from_native_fences(report: &fsl_replay_spine::spine::NativeFenceReport) -> Self {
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
    pub fn from_filament_fences(report: &fsl_replay_spine::spine::FenceReport) -> Self {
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
        failure: &StageFailure<fsl_replay_spine::spine::FilamentFenceCheckCause>,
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
            StageFailure::Stopped(stop) => {
                Self::from_stopped(Operation::CheckFences, Stopped::Kernel(stop.clone()))
            }
            StageFailure::Fault(fault) => {
                Self::from_stopped(Operation::CheckFences, Stopped::Fault(fault.clone()))
            }
        }
    }

    /// The document of a native-fence check that failed as a whole, before or
    /// instead of reporting any fence: extraction refusal, a limit, cancellation
    /// or an internal fault. It carries no items. FR-030's original byte or
    /// line limit is reached by the extraction preflight over the source
    /// bytes, so it settles incomplete at S0 with its typed cause.
    #[cfg(feature = "filament-extraction")]
    #[implements("FR-662-AC-4", "FR-255-AC-1")]
    pub fn from_native_fence_failure(
        failure: &StageFailure<fsl_replay_base::outcome::front_end_values::FenceCheckCause>,
    ) -> Self {
        use fsl_replay_base::outcome::front_end_values::FenceCheckCause;
        let refused = |cause: &FenceCheckCause| {
            let last_stage = match cause {
                FenceCheckCause::Extraction(_) => None,
                FenceCheckCause::OriginalLimit(_) => Some(OutcomeStage::S0),
            };
            let details = match cause {
                FenceCheckCause::Extraction(_) => None,
                FenceCheckCause::OriginalLimit(limit) => limit.catalog_fields().map(|fields| {
                    fields
                        .into_iter()
                        .map(|(name, value)| (name.to_owned(), serde_json::Value::String(value)))
                        .collect()
                }),
            };
            Self::new(Operation::Check, last_stage, cause.code().category()).with_diagnostics(vec![
                OutcomeDiagnostic::new(
                    cause.cause(),
                    cause.code().as_str(),
                    None,
                    cause.to_string(),
                )
                .with_details(details),
            ])
        };
        match failure {
            StageFailure::Refused(cause) => refused(cause),
            StageFailure::RefusedWithPayload(cause, ()) => refused(cause),
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, ()) => {
                let refusal = fsl_replay_spine::spine::CompileRefusal::Limit(limit.clone());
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
            StageFailure::Stopped(stop) => {
                Self::from_stopped(Operation::Check, Stopped::Kernel(stop.clone()))
            }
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
    #[implements("FR-286-AC-46")]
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
    pub fn native_fences(&self) -> Option<&fsl_replay_spine::spine::NativeFenceReport> {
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
                let parsed = fsl_replay_base::outcome::front_end_values::ParseReport {
                    source: staged.value().source().reference().clone(),
                    path: staged.value().source().path().to_owned(),
                    bytes: staged.value().source().text().len(),
                    limits: staged.value().syntax().effective_limits(),
                    tokens: staged.value().syntax().cst().tokens().len(),
                    nodes: staged.value().syntax().cst().nodes().len(),
                    parser_work: staged.value().syntax().parser_work(),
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
        let report: FrontEndReport = front_end_failure_report(operation, failure);
        Self::new(operation, report.stage.map(Into::into), report.category)
            .with_diagnostics(report.diagnostics)
    }

    /// The document of an `operation` whose stage stopped without a result:
    /// a reached limit is incomplete at its stage (as `check` and `package`
    /// write it), a cancel or raw kernel stop is incomplete at no stage with
    /// its cause, and a fault is an internal failure at no stage (FR-286).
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
            Stopped::Kernel(stop) => {
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(&stop);
                Self::new(operation, None, Category::Incomplete).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(cause),
                        code.as_str(),
                        None,
                        "the kernel stopped the operation",
                    ),
                ])
            }
            Stopped::Fault(fault) => Self::faulted(operation, &fault),
        }
    }

    /// The document of a cancelled `operation`: incomplete, at no stage, with
    /// the cancel's cause as the diagnostic's.
    fn cancelled(operation: Operation, cause: CancelCause) -> Self {
        let diagnostic = cancelled_diagnostic(cause);
        Self::new(operation, None, Category::Incomplete).with_diagnostics(vec![diagnostic])
    }

    /// The document of an `operation` that hit a broken internal invariant:
    /// internal failure, at no stage, with the fault's catalog code.
    fn faulted(
        operation: Operation,
        fault: &filament_semantic_value::catalog::InternalFault,
    ) -> Self {
        let diagnostic = fault_diagnostic(fault);
        Self::new(operation, None, fault.category()).with_diagnostics(vec![diagnostic])
    }

    /// The document of a `replay` outcome: a settled arm's category at S8,
    /// except that an Input arm settled `ReproducedWithoutWitness` has outer
    /// category `success`; or the refusal's category and diagnostic.
    pub fn from_replay(result: &Result<ReplayResult, ReplayRefusal>) -> Self {
        match result {
            Ok(arm) => {
                let row = fsl_replay_settle::settle::replay_result_function_json(
                    arm,
                    None,
                    &writer_wire_limits(),
                )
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
    pub fn from_replay_output_failure(row_position: usize, error: &CauseCodecError) -> Self {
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
    #[implements("FR-255-AC-1")]
    #[implements("FR-255-AC-68")]
    #[implements("FR-255-AC-50")]
    #[implements("FSpec-FR-461-AC-1")]
    pub fn from_replay_refusal_with_context(
        refusal: &ReplayRefusal,
        request_path: Option<&str>,
        artifact_identity: Option<&fsl_foundation::source::provenance::RawSourceRef>,
    ) -> Self {
        if let ReplayRefusal::Recompile {
            refusal: compile,
            pointer,
        }
        | ReplayRefusal::RecompileWithProtocolResults {
            refusal: compile,
            pointer,
            ..
        } = refusal
        {
            if compile
                .limit()
                .is_some_and(|limit| limit.setting().is_emission_limit())
            {
                // Keep the compiler's original region unless the replay request
                // supplies an authoritative wire pointer in its place.
                let mut diagnostic = OutcomeDiagnostic::from_compile_refusal(compile);
                if let Some(pointer) = pointer {
                    diagnostic =
                        diagnostic.with_locus(Some(request_document_locus(pointer, request_path)));
                }
                diagnostic::set_message(&mut diagnostic, refusal.to_string());
                return Self::new(
                    Operation::Replay,
                    replay_stage(refusal),
                    refusal.code().category(),
                )
                .with_diagnostics(vec![diagnostic]);
            }
        }
        let locus = match refusal {
            ReplayRefusal::Request(ReplayRequestRefusal::PackageMember { .. })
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
            fsl_eval::temporal::TemporalRefusal::NativeConstruction(outcome),
        ) = refusal
        {
            if let fsl_eval::simulation::model::ClauseOutcome::Allocation {
                requested,
                location,
            } = outcome.as_ref()
            {
                return Self::native_allocation(Operation::Replay, *requested, location.as_ref())
                    .with_last_stage(replay_stage(refusal));
            }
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
            let (code, cause) =
                fsl_replay_base::shared_wire::diagnostic::output_admission_catalog(failure);
            return Self::new(Operation::Replay, replay_stage(refusal), code.category())
                .with_diagnostics(vec![OutcomeDiagnostic::new(
                    Some(cause),
                    code.as_str(),
                    locus,
                    "replay output admission",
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
            ReplayRefusal::ObservedTemporalRefusal(
                fsl_eval::temporal::TemporalRefusal::PopulationRefused { at, refusal },
            ) => {
                let (bounds, storage) = writer_context();
                let spelling = fsl_foundation::diagnostic::Spelling::new(bounds, storage);
                // A detail record that cannot be spelled is left off; the
                // refusal's code, cause and message are still written.
                fsl_foundation::diagnostic::kernel_refusal_record(refusal, None, &spelling)
                    .ok()
                    .flatten()
                    .map(|record| {
                        record
                            .fields()
                            .iter()
                            .map(|(name, value)| {
                                ((*name).to_owned(), serde_json::Value::String(value.clone()))
                            })
                            .chain(std::iter::once((
                                "position".to_owned(),
                                serde_json::Value::String(at.index().to_string()),
                            )))
                            .collect()
                    })
            }
            ReplayRefusal::ModelTrace(trace) => match trace.as_ref() {
                fsl_replay_certificate_check::model_check::replay::ModelTraceRefusal::Identity(
                    fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
                ) => limit.catalog_fields().map(|fields| {
                    fields
                        .into_iter()
                        .map(|(name, value)| (name.to_owned(), serde_json::Value::String(value)))
                        .collect()
                }),
                _ => refusal
                    .native_allocation_requested()
                    .map(|requested| native_allocation_details(requested, None)),
            },
            ReplayRefusal::ValueMaterialization(_)
            | ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
            | ReplayRefusal::RuntimeValuePathComparison(_) => refusal
                .native_allocation_requested()
                .map(|requested| native_allocation_details(requested, None)),
            ReplayRefusal::RefinementSubject(refusal) => match refusal.as_ref() {
                ProtocolSystemsRefusal::Package(package) => match package.as_ref() {
                    fsl_eval::simulation::model::PendingPackageForm::World(failure)
                    | fsl_eval::simulation::model::PendingPackageForm::Reward(failure) => {
                        match failure.as_ref() {
                            fsl_package::BareSelectionFailure::NativeJoin(failure) => failure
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
                        }
                    }
                    _ => None,
                },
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

    #[implements("FR-862-AC-16")]
    fn from_replay_row(
        arm: &ReplayResult,
        row_position: usize,
        row: Result<serde_json::Value, CauseCodecError>,
    ) -> Self {
        match row {
            Ok(row) => {
                let category = match arm {
                    ReplayResult::Input(input)
                        if input.settlement()
                            == fsl_replay_base::result::InputSettlement::ReproducedWithoutWitness =>
                    {
                        Category::Success
                    }
                    _ => arm.category(),
                };
                let mut document = Self::new(Operation::Replay, Some(OutcomeStage::S8), category);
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
        output: Option<(&mut OutputAdmission, &WireLimits<'_>)>,
    ) -> Result<Self, CauseCodecError> {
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
                let legacy = writer_wire_limits();
                let wire = output.as_ref().map_or(&legacy, |(_, wire)| *wire);
                let form = value
                    .form(wire.bounds, wire.storage)
                    .map_err(CauseCodecError::Stopped)?;
                document.result = Some(OutcomeResult::Execute(ExecuteResult::Completed {
                    value: ResultValue(OwnedJson::new(form)),
                }));
            }
            CallOutcome::Undefined {
                reason,
                detail,
                operation,
                location,
            } => {
                if !undefined_detail_matches(reason, detail.is_some()) {
                    return Err(CauseCodecError::Value("undefined evaluation detail"));
                }
                let location = if *reason == "malformed-number" {
                    Some(ExpressionLocationWire::of(location.as_ref().ok_or(
                        CauseCodecError::Value("malformed-number expression location"),
                    )?))
                } else {
                    None
                };
                let operation = if *reason == "malformed-number" {
                    Some(
                        operation
                            .and_then(filament_checked::node::admitted_text_conversion_operation)
                            .ok_or(CauseCodecError::Value("malformed-number catalog operation"))?,
                    )
                } else {
                    None
                };
                document.result = Some(OutcomeResult::Execute(ExecuteResult::Undefined {
                    reason,
                    detail: *detail,
                    operation,
                    location,
                }));
            }
            CallOutcome::Incomplete(incomplete) => {
                document.result = Some(OutcomeResult::Execute(ExecuteResult::Incomplete {
                    limit: ResultLimit::from(&*incomplete),
                }));
            }
            CallOutcome::FamilyIncomplete(cause) => {
                let (owner, wire) = output.ok_or(CauseCodecError::OutputAdmissionUnavailable)?;
                let fields = fsl_replay_base::result::keep_incomplete_fields_json(
                    cause,
                    owner,
                    wire.bounds,
                    wire.storage,
                )?;
                let value_path = cause
                    .source_value_path()
                    .map(|path| runtime_value_path_json(path, Some(owner), wire))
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
        output: Option<(&mut OutputAdmission, &WireLimits<'_>)>,
    ) -> Result<Self, CauseCodecError> {
        match result {
            Ok(outcome) => Self::from_call(outcome, output),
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

    #[implements("FR-404-AC-11", "FR-286-AC-45")]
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
            RunRefusal::Stopped(stop) => match stop_source(stop) {
                Some(cause) => Self::cancelled(operation, cause),
                None => {
                    // The same incomplete result a stop met during the call writes.
                    let incomplete = fsl_replay_spine::spine::CallIncomplete {
                        stop: (**stop).clone(),
                        location: None,
                    };
                    let mut document = Self::new(operation, None, refusal.category());
                    document.result = Some(OutcomeResult::Execute(ExecuteResult::Incomplete {
                        limit: ResultLimit::from(&incomplete),
                    }));
                    document.with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some(stop.cause.as_str()),
                        refusal.code().as_str(),
                        None,
                        refusal.to_string(),
                    )])
                }
            },
            RunRefusal::KernelStop(stop) => {
                if let Some(requested) =
                    fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes(stop)
                {
                    return Self::native_allocation(operation, requested, None);
                }
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                Self::new(operation, None, code.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(cause),
                        code.as_str(),
                        None,
                        "the kernel stopped the run",
                    ),
                ])
            }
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
                    limit: incomplete.setting.unwrap_or("population-admission"),
                }));
                document.with_diagnostics(vec![OutcomeDiagnostic::new(
                    Some("insufficient-next-charge"),
                    refusal.code().as_str(),
                    None,
                    refusal.to_string(),
                )])
            }
            RunRefusal::Unsupported(_) | RunRefusal::PrepareLimit(_) => Self::new(
                operation,
                refusal.stage().map(|_| OutcomeStage::S6a),
                refusal.category(),
            )
            .with_diagnostics(vec![OutcomeDiagnostic::new(
                refusal.execution_cause(),
                refusal.code().as_str(),
                None,
                refusal.to_string(),
            )]),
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
#[implements("FR-255-AC-68")]
fn replay_row_output_failure(row_position: usize, error: &CauseCodecError) -> OutcomeDocument {
    let mut diagnostic = OutcomeDiagnostic::from_cause_codec_error(error);
    let message = format!(
        "replay result row at position {row_position} did not serialize: {}",
        diagnostic.message()
    );
    diagnostic::set_message(&mut diagnostic, message);
    OutcomeDocument::new(Operation::Replay, None, error.catalog().0.category())
        .with_diagnostics(vec![diagnostic])
}

#[implements("FR-286-AC-21")]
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
        | ReplayRefusal::CatalogUnavailable(_)
        | ReplayRefusal::InvalidPackageName(_)
        | ReplayRefusal::ObservedTemporalRefusal(fsl_eval::temporal::TemporalRefusal::Fault(_))
        | ReplayRefusal::Admission(AdmissionFailure::Fault(_)) => None,
        ReplayRefusal::ConsumingUse { .. }
        | ReplayRefusal::NativeProtocolKey(_)
        | ReplayRefusal::NativeClause(_)
        | ReplayRefusal::NativeClausePreparation(_)
        | ReplayRefusal::InitialMapping(_)
        | ReplayRefusal::NativeExpansion(_)
        | ReplayRefusal::Provision(_)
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
        | ReplayRefusal::PackageWireRead(_)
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
        | ReplayRefusal::Stopped(_)
        | ReplayRefusal::NativePayload { .. }
        | ReplayRefusal::ModelTrace(_)
        | ReplayRefusal::HybridTrace(_)
        | ReplayRefusal::HybridCertificate(_)
        | ReplayRefusal::UnfairLasso { .. }
        | ReplayRefusal::MissingFairnessPremise { .. }
        | ReplayRefusal::ObservedTemporalMismatch { .. }
        | ReplayRefusal::ObservedTemporalInput(_)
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

/// Move a terminal record's diagnostic field into an already prepared outcome item.
/// Return the terminal record with the field absent, the target owning the
/// original field, and the target's previous field. All verdict and evidence
/// fields stay in their original holders. This move allocates nothing and
/// does not establish that the two supplied records describe the same run.
/// The caller prepares the outcome item through the ordinary terminal route
/// before diagnostic production can stop.
#[implements("FR-226-AC-6", "FR-226-AC-16")]
#[must_use]
pub fn move_load_buffering_diagnostics_to_outcome<D, E>(
    terminal: TerminalRecord<D>,
    item: OutcomeItem<E>,
) -> (TerminalRecord, OutcomeItem<D>, Option<E>) {
    let mut diagnostic = None;
    let terminal = match terminal.try_map_load_buffering_diagnostics(|original| {
        diagnostic = original;
        Ok::<_, (Option<D>, core::convert::Infallible)>(None::<RecordedDiagnosticStream>)
    }) {
        Ok(terminal) => terminal,
        Err((_, never)) => match never {},
    };
    let mut previous = None;
    let item = match item.try_map_load_buffering_diagnostics(|original| {
        previous = original;
        Ok::<_, Box<(Option<E>, core::convert::Infallible)>>(diagnostic)
    }) {
        Ok(item) => item,
        Err((_, never)) => match never {},
    };
    (terminal, item, previous)
}

#[cfg(test)]
use crate::outcome_diagnostic_fixture::assert_diagnostic_valid;

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use filament_semantic_value::selection::DefinitionRef;
    use fsl_foundation::{BackendId, Position, RequestIndex, SourceIdentity};
    use ix_trace_rs::trace;

    use filament_exact::{Cancel, CancelCause, Identifier};
    use filament_semantic_value::catalog::{CatalogCode, InternalFault};
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use serde_json::{json, Value};

    use super::*;
    use filament_exact::NodeKey;
    use fsl_foundation::diagnostic::Locus;
    use fsl_foundation::QualifiedName;
    use fsl_replay_base::proof_result::certificate_locus::CertificateLocus;
    use fsl_replay_base::proof_result::SpillStorageFailure;
    use fsl_replay_engine::statistical;

    /// FR-621-AC-38: an item that names a dependency package resolves its
    /// accounting references in that dependency's graph, not the request's own.
    #[test]
    #[trace("FR-621-AC-38")]
    fn accounting_references_resolve_in_the_named_dependency_graph() {
        use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment};
        use fsl_package_base::wire_id::WireGraph;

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
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = fsl_replay_base::test_support::fixture_storage();
        let own =
            WireGraph::new(std::iter::empty(), &bounds, &storage).expect("an empty own graph");
        let held = CheckedNodeId {
            package: "dep".into(),
            path: vec![CheckedNodePathSegment::Name("held".into())],
            ordinal: 0,
        };
        let dependency = WireGraph::new([&held], &bounds, &storage).expect("a dependency graph");
        let dependencies = BTreeMap::from([("dep".to_owned(), dependency)]);
        document(json!({"request_index": 0, "package": "dep"}))
            .validate_accounting_references(&own, &dependencies, &bounds, &storage)
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .expect("the reference resolves in the named dependency graph");
        let own_scope = document(json!({"request_index": 0}))
            .validate_accounting_references(&own, &dependencies, &bounds, &storage)
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .expect_err("the own graph has no node at the held index");
        assert!(matches!(
            own_scope,
            OutcomeReadError::Schema(ref located) if located.at == "/items/0/accounting"
        ));
        let unknown = document(json!({"request_index": 0, "package": "elsewhere"}))
            .validate_accounting_references(&own, &dependencies, &bounds, &storage)
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .expect_err("an unnamed dependency graph is refused");
        assert!(matches!(
            unknown,
            OutcomeReadError::Schema(ref located) if located.at == "/items/0/package"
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

        assert_eq!(document.operation(), Operation::Generate);
        assert_eq!(document.category(), Category::Success);
        assert_eq!(document.generate_registry_data(), Some(&[][..]));
        let items = serde_json::to_value(document.generate_items_data())
            .expect("generated items serialize as typed data");
        assert_eq!(items[0]["target"], "proof-harness");
        assert_eq!(items[0]["artifacts"][0]["bytes"], "Zm4gaGFybmVzcygpIHt9");
        assert!(document.items().is_empty());
        assert!(document.diagnostics().is_empty());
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
                diagnostic: Box::new(diagnostic.clone()),
            },
            vec![diagnostic.clone()],
            Vec::new(),
        );
        let document = OutcomeDocument::from_generate(vec![item], Vec::new());
        let items = serde_json::to_value(document.generate_items_data())
            .expect("generated items serialize as typed data");
        assert_eq!(
            items[0]["diagnostics"][0]["details"]["claim_occurrence"],
            occurrence
        );

        let mut bad_role = json!({
            "format": OUTCOME_FORMAT,
            "operation": "generate",
            "last_stage": "S5",
            "category": document.category().as_str(),
            "items": items.clone(),
            "diagnostics": serde_json::to_value(document.diagnostics()).unwrap(),
            "artifacts": [],
            "aggregate": serde_json::to_value(document.generate_aggregate_data()).unwrap(),
            "registry": document.generate_registry_data(),
            "result": null,
        });
        bad_role["items"][0]["diagnostics"][0]["details"]["claim_occurrence"]["role"] =
            json!("invented");
        let bad_role_bytes = fsl_foundation::canonical_json::encode(&bad_role)
            .expect("the malformed role remains canonical JSON");
        assert!(matches!(
            read_outcome_document(&bad_role_bytes),
            Err(OutcomeReadError::Schema(_))
        ));

        let mut extra_detail = json!({
            "format": OUTCOME_FORMAT,
            "operation": "generate",
            "last_stage": "S5",
            "category": document.category().as_str(),
            "items": items,
            "diagnostics": serde_json::to_value(document.diagnostics()).unwrap(),
            "artifacts": [],
            "aggregate": serde_json::to_value(document.generate_aggregate_data()).unwrap(),
            "registry": document.generate_registry_data(),
            "result": null,
        });
        extra_detail["items"][0]["diagnostics"][0]["details"]["unowned"] = json!(true);
        let extra_detail_bytes = fsl_foundation::canonical_json::encode(&extra_detail)
            .expect("the extra detail remains canonical JSON");
        assert!(matches!(
            read_outcome_document(&extra_detail_bytes),
            Err(OutcomeReadError::Schema(_))
        ));

        let non_generate = OutcomeDocument::new(Operation::Check, None, Category::Unsupported)
            .with_diagnostics(vec![diagnostic]);
        let non_generate_bytes = fsl_foundation::canonical_json::encode(&json!({
            "format": OUTCOME_FORMAT,
            "operation": "check",
            "last_stage": null,
            "category": "unsupported",
            "items": [],
            "diagnostics": [serde_json::to_value(non_generate.diagnostics()).unwrap()[0].clone()],
            "artifacts": [],
            "result": null
        }))
        .expect("the malformed context is canonical JSON");
        assert!(matches!(
            read_outcome_document(&non_generate_bytes),
            Err(OutcomeReadError::Schema(_))
        ));
    }

    #[trace("TC-3136", "FR-621-AC-15")]
    #[test]
    fn witness_limit_note_writes_exact_kept_and_found_counts() {
        let probability = || {
            filament_exact::Rational::from_parts(
                &filament_exact::Integer::one(),
                &filament_exact::Integer::one(),
                fsl_replay_base::test_support::fixture_bounds(),
            )
            .expect("bounded unit probability")
        };
        let mut verdict = measured_verdict_for_reader(Decision::Rejected);
        verdict.witnesses = (0..2)
            .map(|trace| statistical::SampledWitness {
                test: 0,
                trace,
                steps: Vec::new(),
                end: None,
                path_probability: probability(),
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
            filament_exact::Rational::from_parts(
                &filament_exact::Integer::from(n),
                &filament_exact::Integer::from(d),
                fsl_replay_base::test_support::fixture_bounds(),
            )
            .expect("bounded ratio")
        };
        let confidence =
            statistical::StatisticalConfidence::new(ratio(1, 100), ratio(1, 100), ratio(1, 10))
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
            estimate: match decision {
                Decision::Undecided(statistical::UndecidedCause::UndecidedSuccessor) => None,
                Decision::Accepted | Decision::Rejected | Decision::Undecided(_) => {
                    Some(ratio(1, 2))
                }
            },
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
            threshold: fsl_replay_base::test_support::fixture_rational(1, 2),
            level: None,
        };
        let wire_for = |decision| {
            statistical_verdict_wire(
                &measured_verdict_for_reader(decision),
                &writer_wire_limits(),
            )
            .expect("the writer is bounded")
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
            let read = statistical::read_statistical_verdict(
                &wire,
                &expected,
                &fsl_replay_base::test_support::fixture_bounds(),
                &fsl_replay_base::test_support::fixture_storage(),
            )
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
            statistical::read_statistical_verdict(
                &missing,
                &expected,
                &fsl_replay_base::test_support::fixture_bounds(),
                &fsl_replay_base::test_support::fixture_storage()
            ),
            Err(statistical::StatisticalVerdictReadError::Bound(
                statistical::StatisticalBoundReadError::Missing
            ))
        ));

        let mut malformed = rejected.clone();
        malformed["bound"]["threshold"]["numerator"] = json!("one");
        assert!(matches!(
            statistical::read_statistical_verdict(
                &malformed,
                &expected,
                &fsl_replay_base::test_support::fixture_bounds(),
                &fsl_replay_base::test_support::fixture_storage()
            ),
            Err(statistical::StatisticalVerdictReadError::Bound(
                statistical::StatisticalBoundReadError::Malformed
            ))
        ));

        let mut mismatched = rejected.clone();
        mismatched["bound"]["comparison"] = json!("less-or-equal");
        assert!(matches!(
            statistical::read_statistical_verdict(
                &mismatched,
                &expected,
                &fsl_replay_base::test_support::fixture_bounds(),
                &fsl_replay_base::test_support::fixture_storage()
            ),
            Err(statistical::StatisticalVerdictReadError::Bound(
                statistical::StatisticalBoundReadError::Mismatch
            ))
        ));

        let mut extra_member = rejected.clone();
        extra_member["unexpected"] = json!(true);
        assert!(matches!(
            statistical::read_statistical_verdict(
                &extra_member,
                &expected,
                &fsl_replay_base::test_support::fixture_bounds(),
                &fsl_replay_base::test_support::fixture_storage()
            ),
            Err(statistical::StatisticalVerdictReadError::Schema(_))
        ));

        let mut invalid_decision_shape = wire_for(Decision::Accepted);
        invalid_decision_shape
            .as_object_mut()
            .expect("verdict object")
            .remove("estimate");
        assert!(matches!(
            statistical::read_statistical_verdict(
                &invalid_decision_shape,
                &expected,
                &fsl_replay_base::test_support::fixture_bounds(),
                &filament_exact::StorageBudget::new(
                    filament_exact::StorageClass::Builder,
                    u64::MAX
                )
            ),
            Err(statistical::StatisticalVerdictReadError::Schema(_))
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
        let read = statistical::read_statistical_verdict(
            &witnessed,
            &expected,
            &fsl_replay_base::test_support::fixture_bounds(),
            &fsl_replay_base::test_support::fixture_storage(),
        )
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
            typed.hint(),
            hint::hint_for(Code::IllTyped, Some("type-mismatch"), None)
        );

        let io = OutcomeDiagnostic::new(None, Code::IoError.as_str(), None, "cannot read file");
        assert_eq!(io.hint(), hint::hint_for(Code::IoError, None, None));

        let generic =
            OutcomeDiagnostic::new(None, Code::InvalidRequest.as_str(), None, "invalid request");
        assert_eq!(generic.hint(), None);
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
        let library = || CompileRefusal::Dependency {
            path: vec![fsl_semantics::library::LibraryName::new("lib/a".to_owned()).unwrap()],
            refusal: fsl_replay_spine::spine::NestedRefusal::new(CompileRefusal::Limit(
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
        assert_eq!(document.operation(), Operation::Execute);
        assert_eq!(document.category(), Category::Refusal);
        assert!(!document.has_result());
        let [diagnostic] = document.diagnostics() else {
            panic!("one refusal diagnostic");
        };
        assert_eq!(diagnostic.code(), "invalid-request");
        assert_eq!(
            diagnostic.details().expect("request path detail")["path"],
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
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = fsl_replay_base::test_support::fixture_storage();
        let mut key = NodeKey::construct(
            "fixture".to_owned(),
            vec![filament_exact::PathSegment::Text("leaf".into())],
            0,
            &bounds,
            &storage,
        )
        .expect("a fixture key");
        for ordinal in 1..=200 {
            key = NodeKey::construct(
                "fixture".to_owned(),
                vec![filament_exact::PathSegment::Node(key)],
                ordinal,
                &bounds,
                &storage,
            )
            .expect("a nested key");
        }
        let text = serde_json::to_string(&WireNode::of(&key)).expect("writes");
        let mut deserializer = serde_json::Deserializer::from_str(&text);
        deserializer.disable_recursion_limit();
        let read = <WireNode as serde::Deserialize>::deserialize(&mut deserializer).expect("reads");
        assert_eq!(read.into_key(), key);
    }
    use fsl_package::UseEmissionBudget;
    use fsl_replay_base::proof_result::{ProofRefusalCause, UnavailabilityCause};
    use fsl_replay_base::result::terminal_data::IncompleteCause;
    use fsl_replay_base::result::{
        DisagreementCause, EvaluatedValue, InputArmResult, ReplayResultVerdict, WitnessCheck,
    };
    use fsl_replay_spine::spine::{
        check, package, parse, run, select, Call, CallLocus, DependencyInput,
        PackageEmissionLimits, ParseRequest, SpineLimits,
    };

    /// One unit of the `fixture` package.
    fn fixture_unit(bytes: &str) -> fsl_replay_spine::spine::compile::CompileUnit<'_> {
        fsl_replay_spine::spine::compile::CompileUnit {
            source: SourceIdentity::new("agent-ix", "test:outcome"),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: bytes.as_bytes(),
        }
    }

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
        let bounds = fsl_replay_spine::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
        );
        let request = ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        };
        let parsed = parse(&request, limits.source, bounds.cancel())
            .expect("parses")
            .into_value();
        let models = select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            limits.model,
            &bounds,
            &storage,
        )
        .expect("selects")
        .into_value();
        let checked = check::<UseEmissionBudget>(
            &parsed,
            fsl_replay_spine::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                &bounds,
                &storage,
            ),
        );
        let emitted = checked.as_ref().ok().map(|staged| {
            package::<UseEmissionBudget>(
                staged.value(),
                PackageEmissionLimits::default(),
                bounds.cancel(),
            )
        });
        (checked, emitted)
    }

    fn assert_outcome_round_trip(document: &OutcomeDocument, expected: Value) {
        assert_eq!(
            document.operation(),
            serde_json::from_value(expected["operation"].clone()).unwrap()
        );
        assert_eq!(
            serde_json::to_value(document.last_stage()).expect("the stage is typed data"),
            expected["last_stage"]
        );
        assert_eq!(document.category().as_str(), expected["category"]);
        assert_eq!(
            serde_json::to_value(document.items()).expect("the items are typed data"),
            expected["items"]
        );
        assert_eq!(
            serde_json::to_value(document.diagnostics()).expect("the diagnostics are typed data"),
            expected["diagnostics"]
        );
        assert_eq!(
            serde_json::to_value(document.result_data()).expect("the result is typed data"),
            expected["result"]
        );
        assert_eq!(expected["artifacts"], json!([]));
    }

    fn item_values_of(document: &OutcomeDocument) -> Value {
        serde_json::to_value(document.items()).expect("typed outcome items serialize")
    }

    fn result_value_of(document: &OutcomeDocument) -> Value {
        serde_json::to_value(document.result_data()).expect("typed outcome result serializes")
    }

    fn diagnostic_values_of(document: &OutcomeDocument) -> Value {
        serde_json::to_value(document.diagnostics()).expect("typed diagnostics serialize")
    }

    #[trace("TC-770", "FR-286-AC-1", "FR-621-AC-1", "FR-267-AC-33")]
    #[test]
    fn filament_outcome_imported_diagnostic_keeps_its_typed_locus() {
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
        assert_eq!(expected.operation(), Operation::Analyze);
        assert_eq!(expected.last_stage(), Some(OutcomeStage::S2));
        assert_eq!(expected.category(), Category::Refusal);
        assert!(expected.items().is_empty());
        assert!(expected.empty_lifecycle_members());
        assert_eq!(
            serde_json::to_value(expected.diagnostics()).expect("typed diagnostics serialize")[0]
                ["locus"],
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
        assert_eq!(expected.generate_registry_data(), None);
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
            accounting: fsl_replay_spine::route::test_limits(),
            storage: filament_eval::StorageLimits::default(),
            supplied: Default::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            // No frame may be live, so entering `seven` stops the call.
            live_occurrences: 0,
        };
        let mut outcome = run::<UseEmissionBudget>(fsl_replay_spine::spine::call::RunRequest::new(
            fixture_unit(FIXTURE),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome)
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
                    "kind": "live-frames",
                    "bound": "0",
                    "counter": "1",
                    "field": "evaluation.live_occurrences",
                    "setting": "evaluation.live_occurrences"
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
                ValuePathStep::Reference(fsl_replay_base::test_support::fixture_object_reference(
                    fsl_replay_base::test_support::fixture_universe(1),
                    fsl_replay_base::test_support::fixture_effective(2),
                    "r1",
                )),
            ],
        };
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 256,
            },
        );
        let bounds = fsl_replay_spine::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
        );
        let cause = UnavailableObservation::new(3)
            .attach_value_path(path, 2, &bounds, &storage)
            .expect("the source index is reserved and appended to the typed prefix");
        let cause = fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(cause.index()),
            value_path: None,
            source: Some(Box::new(cause)),
        };
        let limits = WireLimits::new(&bounds, &storage);
        let document = OutcomeDocument::from_call(
            &mut CallOutcome::FamilyIncomplete(cause),
            Some((&mut owner, &limits)),
        )
        .expect("the semantic incomplete cause serializes");
        let wire = result_value_of(&document);

        assert_eq!(wire["kind"], "incomplete");
        assert_eq!(wire["code"], "unavailable_observation");
        assert_eq!(wire["cause"], "missing-required-valuation");
        assert_eq!(wire["occurrence_index"], 3);
        assert_eq!(
            wire["value_path"]["root"]["observation"]["identity"],
            "request"
        );
        assert_eq!(wire["value_path"]["root"]["subject"]["tag"], "invocation");
        assert_eq!(
            wire["value_path"]["root"]["subject"]["binding"],
            "parameter"
        );
        assert_eq!(
            wire["value_path"]["root"]["observation"]["authority"],
            "test"
        );
        assert_eq!(
            wire["value_path"]["steps"],
            json!([
                {"tag": "member", "name": "settings"},
                {"tag": "map_key", "key": {"kind": "boolean", "value": true}},
                {"tag": "reference", "object": {"universe": fsl_replay_base::id_text::universe_text(&fsl_replay_base::test_support::fixture_universe(1), &writer_wire_limits()).unwrap(), "type": fsl_replay_base::id_text::effective_text(&fsl_replay_base::test_support::fixture_effective(2)).expect("fixture effective id spells"), "object_identity": "r1"}},
                {"tag": "index", "index": 2}
            ])
        );
        assert_eq!(
            wire["value_path"]["steps"][2]["object"]["object_identity"],
            "r1"
        );
    }

    /// FSpec-FR-331-AC-87: owned and retained shared incomplete records keep
    /// one wire spelling, and the request owner refuses output before emit.
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    #[test]
    fn funded_terminal_projection_preserves_shared_wire_and_refusal_boundary() {
        use filament_exact::{PhysicalStop, StorageBudget, StorageClass};
        use fsl_replay_base::proof_result::RetainedOutput;
        use fsl_replay_base::test_support::fixture_bounds;

        let make = || interrupted_incomplete(CancelCause::Deadline);
        let storage = StorageBudget::new(StorageClass::Retained, 4096);
        let limits = WireLimits::new(fixture_bounds(), &storage);
        let owned = fsl_replay_base::proof_result::TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Incomplete(make()),
        );
        let shared = fsl_replay_base::proof_result::TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::IncompleteShared(
                RetainedOutput::admit(make(), limits.bounds, limits.storage).unwrap(),
            ),
        );
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 16,
            },
        );
        let retained = storage.live();
        let owned_wire = OutcomeItem::wire_from_terminal_using(&owned, &mut owner, &limits)
            .expect("funded owned terminal projection");
        let shared_wire = OutcomeItem::wire_from_terminal_using(&shared, &mut owner, &limits)
            .expect("funded shared terminal projection");
        assert_eq!(owned_wire, shared_wire);
        assert_eq!(storage.live(), retained);

        let refusing = StorageBudget::new(StorageClass::Retained, 0);
        let refusing_limits = WireLimits::new(fixture_bounds(), &refusing);
        assert!(matches!(
            OutcomeItem::wire_from_terminal_using(&owned, &mut owner, &refusing_limits),
            Err(CauseCodecError::Stopped(Stop::Physical(
                PhysicalStop::WorkspaceLimit { bound: 0, .. }
            )))
        ));
        assert_eq!(refusing.live(), 0);
    }

    #[trace("TC-770", "FR-286-AC-5", "FR-100-AC-10")]
    #[test]
    fn filament_outcome_execute_undefined_round_trips() {
        let document = OutcomeDocument::from_call(
            &mut CallOutcome::Undefined {
                reason: "sum-out-of-domain",
                detail: None,
                operation: None,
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
        let parsed = fsl_replay_spine::spine::ParseReport {
            source: source_ref.clone(),
            path: staged.value().source().path().to_owned(),
            bytes: staged.value().source().text().len(),
            limits: staged.value().syntax().effective_limits(),
            tokens: staged.value().syntax().cst().tokens().len(),
            nodes: staged.value().syntax().cst().nodes().len(),
            parser_work: staged.value().syntax().parser_work(),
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
                        {"setting": "s1.nodes", "bound": parsed.limits.nodes.to_string(), "used": parsed.nodes.to_string()}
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

    fn clause_document(disposition: ClauseDisposition) -> Value {
        let report = ClauseRunReport {
            binding: None,
            disposition,
            usage: Default::default(),
            basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
            witness: None,
            member_reads: Vec::new(),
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
        item_values_of(&document)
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
            detail: None,
            operation: None,
            location: Some(location),
        }));
        assert_eq!(
            document[0]["cause"],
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
            document[0]["cause"],
            json!({"kind": "type-mismatch", "code": "ill_typed"})
        );
        assert_eq!(
            document[0]["diagnostic"],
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
            document[0]["cause"],
            json!({"kind": "type-mismatch", "code": "ill_typed"})
        );
        assert_eq!(document[0]["diagnostic"]["detail"]["actual"], "Int[0, 3]");
    }

    /// FR-867-AC-4: an unknown function claim emits missing-name detail.
    #[trace("TC-2951", "FR-867-AC-4", "FR-286-AC-13")]
    #[test]
    fn unknown_claim_item_serializes_diagnostic_detail() {
        let document = clause_document(ClauseDisposition::MissingName {
            name: "missingClaim".to_owned(),
        });
        assert_eq!(
            document[0]["cause"],
            json!({"kind": "missing-name", "code": "missing_declaration"})
        );
        assert_eq!(
            document[0]["diagnostic"],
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
        let mut wire = json!({
            "format": OUTCOME_FORMAT,
            "operation": "analyze",
            "last_stage": null,
            "category": "refusal",
            "items": item_values_of(&document),
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "incomplete", "gaps": []}
        });
        wire["items"][0]["record"] = json!({"settled_by": if terminal.settled_by_disposition() { "disposition" } else { "result" }});
        wire["items"][0]["accounting"] = serde_json::to_value(
            accounting::ItemAccounting::from_terminal(&terminal).expect("terminal accounting"),
        )
        .expect("accounting writes");
        let bytes = fsl_foundation::canonical_json::encode(&wire).expect("outcome fixture encodes");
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

    /// An item holds one diagnostic stream, beside its record or inside it.
    #[test]
    fn an_item_with_two_diagnostic_streams_is_refused() {
        let mut terminal = fsl_replay_base::proof_result::TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 1 },
                certification: Certification::Certified,
            },
        );
        let items = vec![OutcomeItem::from_terminal(&mut terminal)];
        let document =
            OutcomeDocument::settled(Operation::Prove, None, items).with_empty_lifecycle_members();
        let mut wire = json!({
            "format": OUTCOME_FORMAT,
            "operation": "prove",
            "last_stage": null,
            "category": "success",
            "items": item_values_of(&document),
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "incomplete", "gaps": []}
        });
        wire["items"][0]["load_buffering_diagnostics"] = json!({});
        wire["items"][0]["record"]["load_buffering_diagnostics"] = json!({});
        assert!(matches!(
            read_outcome_document_owned(wire),
            Err(OutcomeReadError::Schema(reason))
                if reason.to_string().contains("one diagnostic stream")
        ));
    }

    /// A stream that does not read is located where it was written.
    #[test]
    fn an_unreadable_stream_is_located_beside_or_inside_the_record() {
        let mut terminal = fsl_replay_base::proof_result::TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 1 },
                certification: Certification::Certified,
            },
        );
        let items = vec![OutcomeItem::from_terminal(&mut terminal)];
        let document =
            OutcomeDocument::settled(Operation::Prove, None, items).with_empty_lifecycle_members();
        let base = json!({
            "format": OUTCOME_FORMAT,
            "operation": "prove",
            "last_stage": null,
            "category": "success",
            "items": item_values_of(&document),
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "incomplete", "gaps": []}
        });
        let facts = [fsl_foundation::budget::DiagnosticItemContext {
            request_index: RequestIndex::new(0),
            applicable: true,
            disposition_settled: false,
        }];
        let context = fsl_foundation::budget::DiagnosticReadContext {
            grant: None,
            items: &facts,
        };
        for (within, expected) in [
            (None, "/items/0/load_buffering_diagnostics"),
            (Some("record"), "/items/0/record/load_buffering_diagnostics"),
        ] {
            let mut wire = base.clone();
            let item = &mut wire["items"][0];
            let holder = match within {
                Some(name) => &mut item[name],
                None => item,
            };
            holder["load_buffering_diagnostics"] = json!(7);
            assert!(matches!(
                read_outcome_document_owned_in_context(wire, Some(&context)),
                Err(OutcomeReadError::Member { path, .. }) if path == expected
            ));
        }
    }

    /// FR-090-AC-27: unprojectable family fields are refused, not left out.
    #[trace("FR-090-AC-27", "FSpec-FR-331-AC-87")]
    #[test]
    fn an_execute_outcome_refuses_unavailable_family_fields() {
        use fsl_foundation::semantic_incomplete::{
            IncompleteFields, IncompleteProjectionState, SemanticIncomplete,
        };
        let cause = SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: IncompleteFields::Unavailable,
            occurrence_index: None,
            value_path: None,
            source: None,
        };
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 256,
            },
        );
        assert!(matches!(
            OutcomeDocument::from_call(
                &mut CallOutcome::FamilyIncomplete(cause),
                Some((&mut owner, &writer_wire_limits())),
            ),
            Err(
                fsl_replay_base::result::CauseCodecError::IncompleteProjection(
                    IncompleteProjectionState::Unavailable
                )
            )
        ));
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
        let mut base = json!({
            "format": OUTCOME_FORMAT,
            "operation": "analyze",
            "last_stage": null,
            "category": "refusal",
            "items": item_values_of(&document),
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "incomplete", "gaps": []}
        });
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
        OutcomeItem::from_terminal(
            &mut fsl_replay_base::proof_result::TerminalRecord::from_value(
                RequestIndex::new(index),
                value,
            ),
        )
    }

    /// This fixture funds one retained point; request-owner reuse is exercised
    /// by shared_certificate_locus_admits_once_and_returns_original_on_denial.
    fn retained_locus(
        at: CertificateLocus,
    ) -> fsl_replay_base::proof_result::SharedCertificateLocus {
        fsl_replay_base::proof_result::SharedCertificateLocus::try_new(
            at,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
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
                Some(&fsl_replay_base::test_support::fixture_object_reference(
                    fsl_replay_base::test_support::fixture_universe(1),
                    fsl_replay_base::test_support::fixture_effective(2),
                    "a",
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
        let check = OutcomeDocument::from_check(&checked);
        assert_outcome_round_trip(
            &check,
            json!({
                "format": "filament-outcome/1",
                "operation": "check",
                "last_stage": "S4",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": null,
            }),
        );
        let emitted = emitted.expect("the fixture checks");
        let package = OutcomeDocument::from_package(&emitted);
        assert_outcome_round_trip(
            &package,
            json!({
                "format": "filament-outcome/1",
                "operation": "package",
                "last_stage": "S4",
                "category": "success",
                "items": [],
                "diagnostics": [],
                "artifacts": [],
                "result": null,
            }),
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
        let document = OutcomeDocument::from_check(&result);
        let diagnostics = diagnostic_values_of(&document);
        assert_eq!(document.operation(), Operation::Check);
        assert_eq!(document.last_stage(), Some(OutcomeStage::S3));
        assert_eq!(document.category(), Category::Refusal);
        assert!(!document.has_result());
        assert_eq!(
            diagnostics,
            json!([{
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
            }])
        );
    }

    /// FR-286-AC-3: three items retain request order, records and categories.
    #[trace("TC-770", "FR-286-AC-3")]
    #[test]
    fn analyze_items_keep_request_order_and_typed_contents() {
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
        assert_eq!(document.operation(), Operation::Analyze);
        assert_eq!(document.last_stage(), Some(OutcomeStage::S6c));
        assert_eq!(
            item_values_of(&document),
            json!([
                {"accounting":{"request_index":0,"settled_by":"result"},"category":"unsupported","cause":{"kind":"solver-absent"},"record":{"settled_by":"result"},"request_index":0,"result":"unsupported"},
                {"accounting":{"request_index":1,"settled_by":"result"},"basis":{"checks":3,"type":"bounded-proof"},"category":"success","cause":null,"certification":"certified","record":{"settled_by":"result"},"request_index":1,"result":"proved"},
                {"accounting":{"request_index":2,"settled_by":"result"},"category":"violation","cause":null,"record":{"settled_by":"result"},"request_index":2,"result":"refuted"}
            ])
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
                            basis: match &basis {
                                ProofBasis::Checks { success_checks } => ProofBasis::Checks {
                                    success_checks: *success_checks,
                                },
                                ProofBasis::Exhaustive => ProofBasis::Exhaustive,
                                ProofBasis::BoundedComplete { depth } => {
                                    ProofBasis::BoundedComplete { depth: *depth }
                                }
                                ProofBasis::Inductive { depth } => {
                                    ProofBasis::Inductive { depth: *depth }
                                }
                                other => panic!("unexpected basis in fixture: {other:?}"),
                            },
                            certification,
                        },
                    )],
                );
                let written = item_values_of(&document);
                assert_eq!(
                    written,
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
        use filament_checked::key::DeclarationKey;
        use filament_semantic_value::fairness::PropertyForm;
        use fsl_eval::simulation::Permutation;
        use fsl_foundation::ReductionKind;
        use fsl_replay_base::proof_result::SymmetryBrokenCause;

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
        use fsl_replay_base::model_check::state_graph::WitnessSource;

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
                TerminalValue::Incomplete(interrupted_incomplete(CancelCause::Requested)),
                json!({"kind": "cancelled", "source": "requested"}),
                "incomplete",
            ),
            (
                TerminalValue::Incomplete(interrupted_incomplete(CancelCause::Deadline)),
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

        use fsl_replay_base::proof_result::certificate_locus::QueryPart;
        use fsl_replay_base::proof_result::proof_certificate::ProductStateRef;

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
            let document =
                OutcomeDocument::settled(Operation::Analyze, Some(OutcomeStage::S6c), vec![item]);
            let items = item_values_of(&document);
            let cause = &items[0]["cause"];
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
                    part: fsl_replay_base::proof_result::certificate_locus::QueryPart::Base,
                },
            ),
            (
                CertificateRule::QueryMismatch,
                CertificateLocus::ProofStep {
                    part: fsl_replay_base::proof_result::certificate_locus::QueryPart::Unrolling,
                    index: 0,
                },
            ),
            (
                CertificateRule::ProofStepInvalid,
                CertificateLocus::Query {
                    part: fsl_replay_base::proof_result::certificate_locus::QueryPart::Step {
                        row: None,
                    },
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
            assert_eq!(document.category(), Category::InternalFailure, "{rule:?}");
            assert!(document.items().is_empty(), "{rule:?}");
            let [diagnostic] = document.diagnostics() else {
                panic!("one internal fault diagnostic");
            };
            let written = serde_json::to_value(diagnostic).expect("typed diagnostic serializes");
            assert_eq!(written["code"], "runtime_invariant");
            assert!(
                written["message"]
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
                    part: fsl_replay_base::proof_result::certificate_locus::QueryPart::Base,
                },
                "not-refutation",
            ),
            (
                CertificateRule::NotRefutation,
                CertificateLocus::ProofStep {
                    part: fsl_replay_base::proof_result::certificate_locus::QueryPart::Base,
                    index: 2,
                },
                "not-refutation",
            ),
            (
                CertificateRule::Malformed,
                CertificateLocus::Query {
                    part: fsl_replay_base::proof_result::certificate_locus::QueryPart::Unrolling,
                },
                "malformed",
            ),
        ] {
            let document = OutcomeDocument::settled(
                Operation::Analyze,
                Some(OutcomeStage::S6c),
                vec![rejected(rule, at)],
            );
            let items = item_values_of(&document);
            assert_eq!(items[0]["cause"]["kind"], "certificate-rejected");
            assert_eq!(items[0]["cause"]["rule"], spelled);
        }
    }

    #[trace("TC-522", "FR-127-AC-9")]
    #[trace("TC-770", "FR-286-AC-3")]
    #[test]
    fn certificate_query_wire_keeps_every_rule_and_query_part() {
        use fsl_replay_base::proof_result::certificate_locus::QueryPart;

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
                assert_eq!(document.operation(), Operation::Analyze);
                assert_eq!(document.last_stage(), Some(OutcomeStage::S6c));
                assert_eq!(document.category(), Category::Inconclusive);
                assert_eq!(
                    item_values_of(&document),
                    json!([
                        {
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
                        }
                    ])
                );
            }
        }
    }

    #[trace("TC-522", "FR-127-AC-9")]
    #[trace("TC-770", "FR-286-AC-3")]
    #[test]
    fn proof_step_wire_preserves_each_part_and_canonical_index() {
        use fsl_replay_base::proof_result::certificate_locus::QueryPart;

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
                assert_eq!(document.operation(), Operation::Analyze);
                assert_eq!(document.last_stage(), Some(OutcomeStage::S6c));
                assert_eq!(document.category(), Category::Inconclusive);
                assert_eq!(
                    item_values_of(&document),
                    json!([
                        {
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
                        }
                    ])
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
        let proved = ReplayResultVerdict::from_category(Category::Violation);
        let replayed = ReplayResultVerdict::from_category(Category::Success);
        let replay = fsl_replay_base::result::WitnessArmResult::settle(
            proved,
            replayed,
            Category::Success,
            Some(EvaluatedValue::Boolean(true)),
            WitnessCheck::Agrees(None),
            Vec::new(),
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
        use crate::replay_execution::{
            input, name, parameter, proved, request, spine, AUTHORITY, IDENTITY,
        };
        use fsl_replay_engine::scalar::{ScalarOutcome, ValueClaim};
        use fsl_replay_spine::spine::lifecycle::AdmittedModelsExt as _;

        let source = proved();
        let packages = fsl_semantics::model::intake::ModelPackageInput::new();
        let compiled = spine(&source, &packages);
        let function = name(&["f"]);
        let bounds = fsl_replay_spine::route::test_bounds();
        let exec = fsl_replay_spine::route::route_exec(&bounds);
        let site = fsl_replay_spine::spine::call_site::call_site::<UseEmissionBudget, _>(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new(AUTHORITY, IDENTITY),
            fsl_replay_spine::spine::call_site::CallSiteUnit::new(
                "fixture".to_owned(),
                IDENTITY,
                compiled.emitted_unit.sources()[0].text().as_bytes(),
            ),
            fsl_replay_spine::spine::call_site::CallSiteInputs {
                packages: &packages,
                dependencies: &fsl_replay_spine::spine::DependencyInput::default(),
                clocks: &fsl_replay_base::shared_wire::request_clocks::RequestClocks::default(),
            },
            &function,
            &exec,
        )
        .expect("the real function is located");
        let mut wire = request(
            compiled.source.text().as_bytes(),
            &compiled,
            function,
            input(parameter(&compiled, "f", 0), 1),
        );
        wire.obligation_identity = site
            .site
            .value_parity
            .expect("an integer value claim")
            .obligation_identity;
        let report = fsl_replay_engine::execute::replay_value_parity(
            wire,
            compiled.models.packages(),
            ValueClaim {
                generated: ScalarOutcome::Value(Box::new(filament_exact::Value::Integer(
                    filament_exact::Integer::from(2_i64),
                ))),
            },
            ReplayLimits::default(),
            &Cancel::new(),
        );
        assert!(
            matches!(
                report.result(),
                fsl_replay_engine::execute::ValueParityResult::Agrees { .. }
            ),
            "{report:?}"
        );
        let scalar_agrees = report.into_terminal_value();
        let parity = DisagreementCause::Verdicts {
            proved: ReplayResultVerdict::from_category(Category::Success),
            replayed: ReplayResultVerdict::from_category(Category::Violation),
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
                TerminalValue::Incomplete(interrupted_incomplete(CancelCause::Requested)),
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
                    hypothesis: filament_exact::NodeKey::construct(
                        "fixture".to_owned(),
                        vec![filament_exact::PathSegment::Text("node".into())],
                        0xdc,
                        &fsl_replay_base::test_support::fixture_bounds(),
                        &fsl_replay_base::test_support::fixture_storage(),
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
                    form: fsl_replay_base::model_check::state_graph::StateGraphPropertyForm::UniquePath,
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
                scalar_agrees,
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
                fsl_replay_engine::statistical::IdleTailReason::TimedFormula,
                "timed-formula",
            ),
            (
                fsl_replay_engine::statistical::IdleTailReason::ClockPredicate,
                "clock-predicate",
            ),
        ] {
            let undecided = cause(TerminalValue::Incomplete(
                IncompleteCause::IdleTailUndecided(
                    fsl_replay_engine::statistical::IdleTailUndecided {
                        state: state.clone(),
                        reason,
                    },
                ),
            ));
            assert_eq!(undecided["kind"], "idle-tail-undecided");
            assert_eq!(undecided["state"]["key"], "WzAsW11d");
            assert_eq!(undecided["reason"], name);
        }
    }

    #[trace("TC-638", "FR-203-AC-2")]
    #[test]
    fn precision_budget_cause_serializes_its_exact_interval() {
        use fsl_replay_base::test_support::{fixture_bounds, fixture_rational, fixture_storage};
        let exact = |numerator: u64| {
            fsl_replay_base::result::terminal_data::ExactRational::new(
                fixture_rational(numerator, 3),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("a third spells under the fixture bounds")
        };
        let (lower, upper) = (exact(1), exact(2));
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
            item_values_of(&document)[0],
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

    #[trace("FSpec-FR-478-AC-13")]
    #[test]
    fn analyze_counterexample_requires_the_typed_malformed_number_detail() {
        let mut terminal = fsl_replay_base::proof_result::TerminalStorage::decoded_observation(
            RequestIndex::new(0),
            fsl_foundation::BackendId::new("value-check"),
            TerminalValue::Refuted,
        );
        let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 64,
        });
        let limits = WireLimits::new(
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        );
        let counterexample = json!({"kind": "assignments", "assignments": []});
        let summary =
            |reason: &str, detail| Some(("position 1".to_owned(), reason.to_owned(), detail));
        let indexed =
            MalformedNumberDetail::from_kernel(&filament_exact::Undefined::MalformedNumber {
                scalar_index: 3,
            });
        for invalid in [
            summary("malformed-number", None),
            summary("division-by-zero", indexed),
        ] {
            assert!(matches!(
                OutcomeItem::wire_from_analyze_using(
                    &terminal,
                    Some(counterexample.clone()),
                    invalid,
                    &mut owner,
                    &limits,
                ),
                Err(OutcomeItemError::CauseProjection(CauseCodecError::Value(_)))
            ));
        }
        let borrowed = OutcomeItem::wire_from_analyze_using(
            &terminal,
            Some(counterexample.clone()),
            summary("malformed-number", indexed),
            &mut owner,
            &limits,
        )
        .unwrap();
        let actual = OutcomeItem::from_analyze_using(
            &mut terminal,
            Some(counterexample),
            summary("malformed-number", indexed),
            &mut owner,
            &limits,
        )
        .unwrap();
        assert_eq!(serde_json::to_value(actual).unwrap(), borrowed);
        assert_eq!(
            borrowed["cause"],
            json!({
                "kind": "undefined-evaluation", "where": "position 1", "cause": "malformed-number",
                "detail": {"scalar_index": "3"}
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
            let items = item_values_of(&document);
            assert_eq!(document.operation(), operation);
            assert_eq!(document.category(), Category::Violation);
            assert!(!items.to_string().contains("\"undefined\""));
            assert_eq!(
                items,
                json!([{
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
                }])
            );
            assert_eq!(document.last_stage(), Some(OutcomeStage::S6c), "{name}");
        }
        let execute = OutcomeDocument::from_call(
            &mut CallOutcome::Undefined {
                reason: "sum-out-of-domain",
                detail: None,
                operation: None,
                location: None,
            },
            None,
        )
        .expect("non-semantic call outcome serializes");
        assert_eq!(execute.operation(), Operation::Execute);
        assert_eq!(execute.last_stage(), Some(OutcomeStage::S6a));
        assert_eq!(execute.category(), Category::Undefined);
        assert_eq!(
            result_value_of(&execute),
            json!({"kind": "undefined", "reason": "sum-out-of-domain"})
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
        assert_eq!(document.last_stage(), None);
        assert_eq!(document.category(), Category::Incomplete);
        assert_eq!(
            result_value_of(&document),
            json!({"kind": "incomplete", "reasons": reasons})
        );

        let limited =
            OutcomeDocument::from_call(&mut CallOutcome::RelationshipLimit("max_records"), None)
                .expect("non-semantic call outcome serializes");
        assert_eq!(limited.category(), Category::Incomplete);
        assert_eq!(
            result_value_of(&limited),
            json!({"kind": "incomplete", "limit": "max_records"})
        );
    }

    /// FR-255-AC-7: `seven` under the value limits the settings operation
    /// returns for `value.integer_bits=0` settles `Incomplete` naming the
    /// needed count, bound and setting; under `value.integer_bits=64` it
    /// completes with 7.
    #[trace("TC-921", "FR-255-AC-7")]
    #[test]
    fn a_reached_budget_set_by_operand_names_its_setting() {
        let run_under = |operand: &str| {
            let accounting = fsl_replay_base::limits::CallerLimits::from_operands([operand])
                .expect("a settings operand")
                .value;
            let call = Call {
                clocks: Default::default(),
                wire_arguments: Vec::new(),
                canonical_values: false,
                snapshot: None,
                function: "seven".to_owned(),
                arguments: Vec::new(),
                accounting,
                storage: filament_eval::StorageLimits::default(),
                supplied: Default::default(),
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
                live_occurrences: fsl_replay_spine::spine::DEFAULT_LIVE_OCCURRENCES,
            };
            let mut outcome =
                run::<UseEmissionBudget>(fsl_replay_spine::spine::call::RunRequest::new(
                    fixture_unit(FIXTURE),
                    &fsl_semantics::model::intake::ModelPackageInput::new(),
                    &DependencyInput::default(),
                    SpineLimits::default(),
                    &call,
                    &ObjectEnvironment::default(),
                    &Cancel::new(),
                ))
                .map(|execution| execution.outcome)
                .expect("seven runs");
            result_value_of(
                &OutcomeDocument::from_call(&mut outcome, None)
                    .expect("non-semantic call outcome serializes"),
            )
        };
        let stopped = run_under("value.integer_bits=0");
        let limit = &stopped["limit"];
        assert_eq!(stopped["kind"], "incomplete", "{stopped}");
        assert_eq!(limit["kind"], "value-limit", "{stopped}");
        assert_eq!(limit["bound"], "0", "{stopped}");
        assert_eq!(limit["field"], "value.integer_bits", "{stopped}");
        assert_eq!(limit["setting"], "value.integer_bits", "{stopped}");
        // The bits 7 needs: a positive count beyond the zero bound.
        let needed: u64 = limit["counter"]
            .as_str()
            .and_then(|counter| counter.parse().ok())
            .expect("the stop names the bits it needed");
        assert!(needed > 0, "{stopped}");
        assert_eq!(
            run_under("value.integer_bits=64"),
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
            accounting: fsl_replay_spine::route::test_limits(),
            storage: filament_eval::StorageLimits::default(),
            supplied: Default::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: fsl_replay_spine::spine::DEFAULT_LIVE_OCCURRENCES,
        };
        let mut outcome = run::<UseEmissionBudget>(fsl_replay_spine::spine::call::RunRequest::new(
            fixture_unit(FIXTURE),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome)
        .expect("seven runs");
        let completed = OutcomeDocument::from_call(&mut outcome, None)
            .expect("non-semantic call outcome serializes");
        assert_eq!(completed.operation(), Operation::Execute);
        assert_eq!(completed.last_stage(), Some(OutcomeStage::S6a));
        assert_eq!(completed.category(), Category::Success);
        assert_eq!(
            result_value_of(&completed),
            json!({"kind": "completed", "value": {"integer": "7"}})
        );

        // No frame may be live, so entering `seven` stops the call.
        let starved = Call {
            live_occurrences: 0,
            supplied: Default::default(),
            ..call
        };
        let mut outcome = run::<UseEmissionBudget>(fsl_replay_spine::spine::call::RunRequest::new(
            fixture_unit(FIXTURE),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &starved,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome)
        .expect("seven runs");
        let incomplete = OutcomeDocument::from_call(&mut outcome, None)
            .expect("non-semantic call outcome serializes");
        assert_eq!(incomplete.operation(), Operation::Execute);
        assert_eq!(incomplete.last_stage(), Some(OutcomeStage::S6a));
        assert_eq!(incomplete.category(), Category::Incomplete);
        assert_eq!(
            result_value_of(&incomplete),
            json!({"kind": "incomplete", "limit": {
                    "kind": "live-frames", "bound": "0", "counter": "1",
                    "field": "evaluation.live_occurrences",
                    "setting": "evaluation.live_occurrences"}})
        );

        let source = SourceIdentity::new("agent-ix", "test:outcome");
        let limits = SpineLimits::default();
        let live = fsl_replay_spine::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
        );
        let request = ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: FIXTURE.as_bytes(),
        };
        let parsed = parse(&request, limits.source, live.cancel())
            .expect("parses")
            .into_value();
        let models = select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            limits.model,
            &live,
            &storage,
        )
        .expect("selects")
        .into_value();
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let cancelled =
            fsl_replay_spine::route::route_bounds(fsl_replay_spine::route::test_limits(), &cancel);
        let result = check::<UseEmissionBudget>(
            &parsed,
            fsl_replay_spine::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                &cancelled,
                &storage,
            ),
        );
        let document = OutcomeDocument::from_check(&result);
        assert_eq!(document.category(), Category::Incomplete);
        assert_eq!(document.last_stage(), None);
        assert!(document.items().is_empty());
        assert!(!document.has_result());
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
                record(
                    3,
                    TerminalValue::Incomplete(interrupted_incomplete(CancelCause::Deadline)),
                ),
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
        let document = OutcomeDocument::from_call(&mut CallOutcome::Refused(refusal), None)
            .expect("non-semantic call outcome serializes");
        assert_eq!(document.category(), Category::Refusal);
        let [diagnostic] = document.diagnostics() else {
            panic!("one call refusal diagnostic");
        };
        assert_eq!(diagnostic.code(), "ill_typed");
        assert_eq!(diagnostic.cause(), Some("type-mismatch"));
        assert_eq!(
            diagnostic.locus(),
            Some(&OutcomeLocus::Located {
                file: "fixture.native".to_owned(),
                span,
            })
        );
    }

    /// FR-095-AC-7 (TC-422): caller-named input loci preserve operand text
    /// and always write nullable `member` and `pointer` members.
    #[trace("TC-422", "FR-095-AC-7")]
    #[test]
    fn input_loci_preserve_operand_and_nullable_members_on_the_wire() {
        let first = OutcomeLocus::Input {
            operand: "./out/handoff".to_owned(),
            member: Some("selection.json".to_owned()),
            pointer: None,
        };
        assert_eq!(
            serde_json::to_value(first).expect("input locus serializes"),
            json!({
                "kind": "input",
                "member": "selection.json",
                "operand": "./out/handoff",
                "pointer": null
            })
        );

        let second = OutcomeLocus::Input {
            operand: "pkg.json".to_owned(),
            member: None,
            pointer: Some("/lock".parse().expect("valid pointer")),
        };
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
        let success = ReplayResultVerdict::from_category(Category::Success);
        let arm = InputArmResult::settle(
            success,
            success,
            Category::Success,
            Some(EvaluatedValue::Boolean(true)),
            WitnessCheck::Agrees(None),
            Vec::new(),
        );
        let replay = ReplayResult::Input(arm);
        let row: Value = serde_json::from_str(
            &fsl_replay_settle::settle::replay_result_function_json(
                &replay,
                None,
                &writer_wire_limits(),
            )
            .expect("a row"),
        )
        .expect("the row is JSON");
        assert_eq!(
            result_value_of(&OutcomeDocument::from_replay(&Ok(replay))),
            json!({"kind": "replayed", "results": [row]})
        );
        let unknown = ReplayRefusal::UnknownFunction {
            selection: QualifiedName::new(vec![Identifier::construct(
                "seven".to_owned(),
                &fsl_replay_base::test_support::fixture_bounds(),
                &fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("an identifier")])
            .expect("a qualified name"),
            package: fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        };
        let unknown = OutcomeDocument::from_replay(&Err(unknown));
        assert_eq!(unknown.last_stage(), Some(OutcomeStage::S8));
        assert_eq!(unknown.diagnostics()[0].code(), "missing_declaration");
        assert_eq!(unknown.diagnostics()[0].cause(), Some("missing-name"));
        let fault = ReplayRefusal::Fault(InternalFault::new("replay", "broken"));
        let document = OutcomeDocument::from_replay(&Err(fault));
        assert_eq!(document.category(), Category::InternalFailure);
        assert_eq!(document.last_stage(), None);
        assert_eq!(document.diagnostics()[0].code(), "runtime_invariant");
    }

    /// Owner-denied replay has no result row. Native counts remain on the
    /// original refusal and the wire carries the closed stage-limit fields.
    #[trace("FR-286-AC-21", "FR-286-AC-43", "TC-720", "FR-255-AC-68")]
    #[test]
    fn replay_output_admission_preserves_native_denial_details() {
        use fsl_foundation::budget::OutputAdmissionFailure;
        use fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure;
        for (failure, setting, kind, actual) in [
            (
                OutputAdmissionFailure::ProjectedNodes {
                    limit: 13,
                    consumed: 11,
                    requested: 3,
                },
                "output.projected_nodes",
                "node-count-exceeded",
                "14",
            ),
            (
                OutputAdmissionFailure::ProjectedNodes {
                    limit: u64::MAX,
                    consumed: u64::MAX - 1,
                    requested: 2,
                },
                "output.projected_nodes",
                "node-count-exceeded",
                "18446744073709551616",
            ),
        ] {
            // Value materialization and path comparison now stop on the
            // route's bounds; only these two forms carry an owner denial.
            for refusal in [
                ReplayRefusal::OutputAdmission(failure),
                ReplayRefusal::RuntimeValuePathComparison(
                    RuntimeValuePathCompareFailure::Admission(failure),
                ),
            ] {
                assert_eq!(refusal.native_allocation_requested(), None);
                let original = refusal.output_admission_failure().expect("original denial");
                let original_pointer = std::ptr::from_ref(original);
                let (limit, consumed, requested) = match original {
                    OutputAdmissionFailure::ProjectedNodes {
                        limit,
                        consumed,
                        requested,
                    } => (*limit, *consumed, *requested),
                };
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::output_admission_catalog(original);
                let outcome = OutcomeDocument::from_replay_refusal(&refusal);
                assert_eq!(outcome.category(), code.category());
                assert_eq!(outcome.last_stage(), Some(OutcomeStage::S8));
                assert!(!outcome.has_result());
                let [diagnostic] = outcome.diagnostics() else {
                    panic!("one output-admission diagnostic");
                };
                assert_eq!(diagnostic.code(), code.as_str());
                assert_eq!(diagnostic.cause(), Some(cause));
                assert_eq!(diagnostic.code(), "stage_limit_exceeded");
                assert_eq!(diagnostic.cause(), Some(kind));
                assert_eq!(
                    (u128::from(consumed) + u128::from(requested)).to_string(),
                    actual
                );
                let details = json!({
                    "kind": kind, "bound": limit.to_string(), "setting": setting, "actual": actual,
                });
                assert_eq!(diagnostic.details(), details.as_object());
                let wire = json!({
                    "format": "filament-outcome/1", "operation": "replay",
                    "category": "incomplete", "last_stage": "S8",
                    "diagnostics": outcome.diagnostics(), "items": [], "artifacts": [], "result": null,
                });
                let bytes = fsl_foundation::canonical_json::encode(&wire).unwrap();
                let read = read_outcome_document(&bytes).expect("replay limit meets the schema");
                assert_eq!(read.diagnostics()[0]["details"], details);
                assert_eq!(read.diagnostics()[0]["cause"], kind);
                assert_eq!(
                    read.diagnostics()[0]["message"],
                    format!("replay output admission: {setting} limit {limit} reached ({actual}). Raise it with --limit {setting}=<n>.")
                );
                let after = refusal
                    .output_admission_failure()
                    .expect("same native denial");
                assert_eq!(std::ptr::from_ref(after), original_pointer);
                assert_eq!(after, &failure);
                assert!(matches!(after,
                    OutputAdmissionFailure::ProjectedNodes { requested: actual, .. }
                    if *actual == requested
                ));
            }
        }
        // Only physical allocation carries the allocator's requested count.
        let physical = OutcomeDocument::from_replay_refusal(&ReplayRefusal::WitnessCodec(
            fsl_replay_base::result::CauseCodecError::ProofBasisAllocation { requested: 4096 },
        ));
        assert_eq!(physical.diagnostics()[0].code(), "resource_exhausted");
        assert_eq!(physical.diagnostics()[0].cause(), Some("allocation-failed"));
        assert_eq!(
            physical.diagnostics()[0].details(),
            json!({"requested": "4096"}).as_object()
        );
    }

    /// Physical native allocation requests survive each replay carrier; capacity is distinct.
    #[trace("FR-286-AC-21", "FR-286-AC-43")]
    #[test]
    fn replay_native_allocation_details_follow_only_physical_carriers() {
        use fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure;
        let denied = || {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: 4096,
            })
        };
        for refusal in [
            ReplayRefusal::ValueMaterialization(denied()),
            ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: 4096 },
            ReplayRefusal::RuntimeValuePathComparison(RuntimeValuePathCompareFailure::Stopped(
                denied(),
            )),
        ] {
            assert_eq!(refusal.native_allocation_requested(), Some(4096));
            assert!(refusal.output_admission_failure().is_none());
            let document = OutcomeDocument::from_replay_refusal(&refusal);
            assert_eq!(document.operation(), Operation::Replay);
            assert_eq!(document.last_stage(), Some(OutcomeStage::S8));
            assert_eq!(document.category(), Category::Incomplete);
            assert!(!document.has_result());
            let [diagnostic] = document.diagnostics() else {
                panic!("one allocation diagnostic");
            };
            assert_eq!(diagnostic.code(), "resource_exhausted");
            assert_eq!(diagnostic.cause(), Some("allocation-failed"));
            assert_eq!(diagnostic.locus(), None);
            assert_eq!(
                diagnostic.details(),
                json!({"requested": "4096"}).as_object()
            );
            assert_eq!(refusal.native_allocation_requested(), Some(4096));
        }
        let overflow = || {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Exact(4096),
            })
        };
        for refusal in [
            ReplayRefusal::ValueMaterialization(overflow()),
            ReplayRefusal::RuntimeValuePathComparison(RuntimeValuePathCompareFailure::Stopped(
                overflow(),
            )),
        ] {
            assert_eq!(refusal.native_allocation_requested(), None);
            assert!(refusal.output_admission_failure().is_none());
            let document = OutcomeDocument::from_replay_refusal(&refusal);
            assert_eq!(document.last_stage(), Some(OutcomeStage::S8));
            assert_eq!(document.category(), Category::Incomplete);
            assert!(!document.has_result());
            let [diagnostic] = document.diagnostics() else {
                panic!("one capacity diagnostic");
            };
            assert_eq!(diagnostic.code(), "resource_exhausted");
            assert_eq!(diagnostic.cause(), Some("reservation-size-overflow"));
            assert_eq!(diagnostic.details(), None);
            match &refusal {
                ReplayRefusal::ValueMaterialization(stop)
                | ReplayRefusal::RuntimeValuePathComparison(
                    RuntimeValuePathCompareFailure::Stopped(stop),
                ) => assert_eq!(stop, &overflow()),
                _ => panic!("the original native capacity refusal remains unchanged"),
            }
        }
    }

    /// The replay document retains the actual byte limit and distinguishes
    /// physical allocation and malformed-value adverse cases.
    #[trace("FR-255-AC-1", "FR-259-AC-7")]
    #[test]
    fn replay_identity_diagnostics_serialize_the_limit_and_distinguish_non_limits() {
        use fsl_foundation::diagnostic::EncodingRefusal;
        use fsl_replay_certificate_check::model_check::replay::ModelTraceRefusal;

        for (error, code, cause, details) in [
            (
                EncodingRefusal::Limit(LimitExceeded::new(Setting::IdentityInputBytes, 7, 9)),
                "stage_limit_exceeded",
                "input-bytes-exceeded",
                json!({"kind": "input-bytes-exceeded", "setting": "identity.input_bytes",
                    "bound": "7", "actual": "9"}),
            ),
            (
                EncodingRefusal::Allocation { requested: 64 },
                "resource_exhausted",
                "allocation-failed",
                json!({"requested": "64"}),
            ),
            (
                EncodingRefusal::NoEncoding("non-finite float".to_owned()),
                "invalid_runtime_input",
                "invalid-value",
                Value::Null,
            ),
        ] {
            let refusal = ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::Identity(error)));
            let document = OutcomeDocument::from_replay_refusal(&refusal);
            let wire = serde_json::to_value(document.diagnostics())
                .expect("the replay document's diagnostics serialize");
            assert!(!document.has_result());
            let diagnostics = wire.as_array().expect("diagnostics array");
            assert_eq!(diagnostics.len(), 1, "{wire}");
            assert_eq!(diagnostics[0]["code"], code, "{wire}");
            assert_eq!(diagnostics[0]["cause"], cause, "{wire}");
            assert_eq!(diagnostics[0]["details"], details, "{wire}");
        }
    }

    /// FSpec FR-286-AC-21: a refused replay outcome has no result row.
    #[trace("TC-2963", "FR-286-AC-21")]
    #[test]
    fn a_refused_replay_outcome_has_null_result() {
        let refusal = ReplayRefusal::Request(
            fsl_replay_base::request::ReplayRequestRefusal::MissingReplayTarget,
        );
        let document = OutcomeDocument::from_replay(&Err(refusal));
        assert_eq!(document.operation(), Operation::Replay);
        assert!(!document.has_result());
    }

    /// An unwriteable replay row is an internal failure with no reached stage; its one
    /// output-failure diagnostic names the failed row, and the result is null.
    #[test]
    fn replay_row_encoding_failure_is_an_unstaged_output_failure_without_partial_result() {
        let result = ReplayResult::ProtocolAnalysis(
            fsl_replay_engine::protocol_analysis::ProtocolReplayResult {
                settlement:
                    fsl_replay_engine::protocol_analysis::ProtocolReplaySettlement::Reproduced,
            },
        );
        let document = OutcomeDocument::from_replay_row(
            &result,
            2,
            Err(fsl_replay_base::result::CauseCodecError::Empty(
                "result row",
            )),
        );
        assert_eq!(document.category(), Category::InternalFailure);
        assert_eq!(document.last_stage(), None);
        assert!(!document.has_result());
        let [diagnostic] = document.diagnostics() else {
            panic!("one output-failure diagnostic");
        };
        assert_eq!(diagnostic.code(), "output-failure");
        assert_eq!(diagnostic.cause(), Some("output-failure"));
        assert!(
            diagnostic.message().contains("row at position 2"),
            "{diagnostic:?}"
        );
    }

    fn run_source(
        text: &str,
        function: &str,
        cancel: &Cancel,
    ) -> Result<CallOutcome, Box<RunRefusal>> {
        run::<UseEmissionBudget>(fsl_replay_spine::spine::call::RunRequest::new(
            fixture_unit(text),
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
                accounting: fsl_replay_spine::route::test_limits(),
                storage: filament_eval::StorageLimits::default(),
                supplied: Default::default(),
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
                live_occurrences: fsl_replay_spine::spine::DEFAULT_LIVE_OCCURRENCES,
            },
            &ObjectEnvironment::default(),
            cancel,
        ))
        .map(|execution| execution.outcome)
    }

    /// FR-286-AC-6: `from_run` over each arm of `spine::run`'s result.
    #[trace("TC-770", "FR-286-AC-6", "FR-286-AC-45")]
    #[test]
    fn from_run_documents_every_arm() {
        // Completed: the call's document.
        let mut completed = run_source(FIXTURE, "seven", &Cancel::new());
        let document = OutcomeDocument::from_run(&mut completed, None)
            .expect("completed outcome is constructed");
        assert_eq!(document.operation(), Operation::Execute);
        assert_eq!(document.last_stage(), Some(OutcomeStage::S6a));
        assert_eq!(document.category(), Category::Success);
        assert!(document.items().is_empty());
        assert!(document.diagnostics().is_empty());
        assert_eq!(
            result_value_of(&document),
            json!({"kind": "completed", "value": {"integer": "7"}})
        );
        // Undefined: the call's undefined result.
        let mut undefined = Ok(CallOutcome::Undefined {
            reason: "division-by-zero",
            detail: None,
            operation: None,
            location: None,
        });
        let document = OutcomeDocument::from_run(&mut undefined, None)
            .expect("undefined outcome is constructed");
        assert_eq!(document.category(), Category::Undefined);
        assert_eq!(
            result_value_of(&document),
            json!({"kind": "undefined", "reason": "division-by-zero"})
        );

        // Refused call: its catalog code and cause as one diagnostic.
        let mut refused = Ok(CallOutcome::Refused(CallRefusal::Family {
            code: CatalogCode::new("ill_typed", "type-mismatch"),
            location: None,
        }));
        let document =
            OutcomeDocument::from_run(&mut refused, None).expect("refused outcome is constructed");
        assert_eq!(document.category(), Category::Refusal);
        assert_eq!(document.diagnostics()[0].code(), "ill_typed");
        assert_eq!(document.diagnostics()[0].cause(), Some("type-mismatch"));

        // Compile refusal: the stage it reached and its own diagnostic.
        let mut refusal = run_source(ILL_TYPED, "inv", &Cancel::new());
        let Err(boxed) = &refusal else {
            panic!("the source does not type");
        };
        let RunRefusal::Compile(compile) = boxed.as_ref() else {
            panic!("a compile refusal");
        };
        let compile_message = compile.to_string();
        let document = OutcomeDocument::from_run(&mut refusal, None)
            .expect("compile refusal outcome is constructed");
        assert_eq!(document.operation(), Operation::Execute);
        assert_eq!(document.last_stage(), Some(OutcomeStage::S3));
        assert_eq!(document.category(), Category::Refusal);
        assert!(document.items().is_empty());
        assert_eq!(document.diagnostics().len(), 1);
        assert_eq!(document.diagnostics()[0].code(), "ill_typed");
        assert_eq!(document.diagnostics()[0].message(), compile_message);

        // A call-stage refusal: S6a, its code.
        let mut missing = run_source(FIXTURE, "nope", &Cancel::new());
        let document =
            OutcomeDocument::from_run(&mut missing, None).expect("missing outcome is constructed");
        assert_eq!(document.last_stage(), Some(OutcomeStage::S6a));
        assert_eq!(document.category(), Category::Refusal);
        assert_eq!(document.diagnostics()[0].code(), "missing_declaration");

        // Fault: internal failure with its catalog code, at no stage.
        let fault = InternalFault::new("call", "broken");
        let code = fault.catalog_code();
        let mut faulted = Err(Box::new(RunRefusal::Fault(fault)));
        let document =
            OutcomeDocument::from_run(&mut faulted, None).expect("faulted outcome is constructed");
        assert_eq!(document.category(), Category::InternalFailure);
        assert_eq!(document.last_stage(), None);
        assert_eq!(document.diagnostics()[0].code(), code.code());
        assert_eq!(document.diagnostics()[0].cause(), Some(code.cause()));

        // Cancelled: incomplete at no stage, naming the cause.
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let mut cancelled = run_source(FIXTURE, "seven", &cancel);
        assert!(matches!(
            cancelled.as_ref().err().map(AsRef::as_ref),
            Some(RunRefusal::Cancelled(CancelCause::Requested))
        ));
        let document = OutcomeDocument::from_run(&mut cancelled, None)
            .expect("cancelled outcome is constructed");
        assert_eq!(document.category(), Category::Incomplete);
        assert_eq!(document.last_stage(), None);
        assert_eq!(document.diagnostics()[0].code(), "cancelled");
        assert_eq!(document.diagnostics()[0].cause(), Some("requested"));

        // A driver's unbuilt engine: `unimplemented_capability`, not
        // `unsupported_construct`, unsupported, no stage, exit 21.
        let driver = OutcomeDocument::from_run_refusal(
            Operation::Execute,
            &RunRefusal::Unsupported(filament_eval::UnsupportedEntry {
                backend: filament_eval::ExecutionBackendChoice::Aot,
                cause: filament_eval::UnsupportedCause::NotSupplied,
            }),
        );
        assert_eq!(
            Code::UnimplementedCapability.category(),
            Category::Unsupported
        );
        assert_eq!(Code::UnimplementedCapability.category().exit_code(), 21);
        assert_eq!(driver.category().exit_code(), 21);
        assert_eq!(driver.category(), Category::Unsupported);
        assert_eq!(driver.last_stage(), None);
        assert_eq!(driver.diagnostics()[0].code(), "unimplemented_capability");
        assert_eq!(
            driver.diagnostics()[0].cause(),
            Some("backend-not-supplied")
        );
        assert_eq!(
            diagnostic_values_of(&driver)[0]["details"],
            json!({"backend":"aot"})
        );
    }

    fn execution_stop(refusal: RunRefusal, exit: u8, stage: Option<OutcomeStage>) -> Value {
        let document = OutcomeDocument::from_run_refusal(Operation::Execute, &refusal);
        assert_eq!(document.category().exit_code(), exit);
        assert_eq!(document.last_stage(), stage);
        assert!(!document.has_result());
        let diagnostics = diagnostic_values_of(&document);
        assert_eq!(diagnostics.as_array().unwrap().len(), 1);
        assert_eq!(diagnostics[0]["locus"], Value::Null);
        let mut wire = json!({
            "format": OUTCOME_FORMAT, "operation": document.operation(),
            "last_stage": document.last_stage(), "category": document.category().as_str(),
            "items": item_values_of(&document), "diagnostics": diagnostics,
            "result": result_value_of(&document), "artifacts": [],
        });
        let schema: Value = serde_json::from_str(OUTCOME_SCHEMA_1).unwrap();
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema)
            .unwrap();
        assert!(schema.is_valid(&wire), "{wire}");
        if diagnostics[0]["details"].get("backend").is_some() {
            wire["diagnostics"][0]["details"]["requested"] = json!("5");
            assert!(!schema.is_valid(&wire), "{wire}");
            wire["diagnostics"][0]["details"] = Value::Null;
            assert!(!schema.is_valid(&wire), "{wire}");
        }
        diagnostics[0].clone()
    }

    #[trace("FR-286-AC-45")]
    #[test]
    fn execution_stop_keeps_the_selected_construct_or_host_resource() {
        use filament_eval::{
            EnvironmentRefusal, ExecutionBackendChoice, UnsupportedCause, UnsupportedEntry,
            UntranslatableConstruct, UntranslatableLocation,
        };
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
        let unsupported = |cause| {
            execution_stop(
                RunRefusal::Unsupported(UnsupportedEntry {
                    backend: ExecutionBackendChoice::Jit,
                    cause,
                }),
                21,
                Some(OutcomeStage::S6a),
            )
        };
        let missing = execution_stop(
            RunRefusal::Unsupported(UnsupportedEntry {
                backend: ExecutionBackendChoice::Jit,
                cause: UnsupportedCause::NotSupplied,
            }),
            21,
            None,
        );
        assert_eq!(missing["details"], json!({"backend":"jit"}));
        let entry = unsupported(UnsupportedCause::Untranslatable {
            construct: UntranslatableConstruct::ExpressionForm("only".into()),
            location: UntranslatableLocation::Expression(ExpressionLocation::at(
                ExpressionOwner::Body {
                    function: "select".into(),
                    index: 3,
                },
                &[1, 0],
            )),
        });
        assert_eq!(entry["code"], "unimplemented_capability");
        assert_eq!(entry["cause"], "untranslatable-entry");
        assert_eq!(
            entry["details"],
            json!({
                "backend": "jit", "construct": "expression-form", "construct_name": "only",
                "location": {"declaration": {"kind":"body","function":"select","index":3}, "path":[1,0]},
            })
        );
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = fsl_replay_base::test_support::fixture_storage();
        let function = filament_exact::NodeKey::construct(
            "fixture".into(),
            vec![filament_exact::PathSegment::Text("select".into())],
            4,
            &bounds,
            &storage,
        )
        .expect("a stable function identity");
        let parameter = unsupported(UnsupportedCause::Untranslatable {
            construct: UntranslatableConstruct::ValueType(Box::new(
                filament_exact::ValueType::Boolean,
            )),
            location: UntranslatableLocation::FunctionParameter {
                function: function.clone(),
                slot: 0,
            },
        });
        assert_eq!(
            parameter["details"]["location"],
            json!({
                "kind": "function-parameter",
                "function": {"package":"fixture","path":["select"],"ordinal":4},
                "slot": 0,
            })
        );
        let host = unsupported(UnsupportedCause::EnvironmentRefused(
            EnvironmentRefusal::ExecutableMemoryRefused,
        ));
        assert_eq!(host["code"], "environment_refused");
        assert_eq!(host["cause"], "environment-refused");
        assert_eq!(
            host["details"],
            json!({"backend":"jit","resource":"executable-memory"})
        );
    }

    #[trace("FR-286-AC-45")]
    #[test]
    fn execution_stop_keeps_preparation_limits_and_cancellation_distinct() {
        use filament_eval::{PrepareLimitReached, PrepareSetting};
        for (setting, name, cause) in [(
            PrepareSetting::CodeBytes,
            "prepare.code_bytes",
            "input-bytes-exceeded",
        )] {
            let diagnostic = execution_stop(
                RunRefusal::PrepareLimit(PrepareLimitReached {
                    setting,
                    bound: 7,
                    actual: 12,
                }),
                22,
                Some(OutcomeStage::S6a),
            );
            assert_eq!(diagnostic["code"], "stage_limit_exceeded");
            assert_eq!(diagnostic["cause"], cause);
            assert_eq!(
                diagnostic["details"],
                json!({
                    "kind": cause, "setting": name, "bound":"7", "actual":"12",
                })
            );
        }
        for (source, cause) in [
            (CancelCause::Requested, "requested"),
            (CancelCause::Deadline, "deadline"),
        ] {
            let diagnostic = execution_stop(RunRefusal::Cancelled(source), 22, None);
            assert_eq!(diagnostic["code"], "cancelled");
            assert_eq!(diagnostic["cause"], cause);
            assert_eq!(diagnostic["details"], Value::Null);
        }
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
                    .unwrap_or_default()
                    .into(),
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

        let defensive =
            fsl_replay_settle::settle::plugin_replay::PluginReplayRefusal::UnresolvedDependency {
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
}

#[cfg(test)]
mod source_use_readback_tests {
    use super::validate_producer_stop_item;
    use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
    use fsl_foundation::{Code, Setting};
    use fsl_replay_base::proof_result::TerminalRecord;
    use fsl_semantics::check::SourceUseLocus;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn source_use_item(setting: &str, locus_type: &str, producer_marker: bool) -> Value {
        let locus = match locus_type {
            "source_declaration" => SourceUseLocus::SourceDeclaration(0),
            "composite_alias" => SourceUseLocus::CompositeAlias(0),
            other => panic!("unexpected fixture locus {other}"),
        };
        let setting = Setting::from_name(setting).expect("registered source-use setting");
        let mut item = typed_source_use_item(setting, locus);
        if !producer_marker {
            item["record"]
                .as_object_mut()
                .unwrap()
                .remove("producer_stop");
        }
        item
    }

    fn real_source_use_item(locus: SourceUseLocus) -> Value {
        let setting = Setting::EmitUseLocationStorage;
        typed_source_use_item(setting, locus)
    }

    fn typed_source_use_item(setting: Setting, locus: SourceUseLocus) -> Value {
        let (bound, needed, cause, unit) = match setting {
            Setting::EmitUseLocationStorage => (63, 64, StopCause::StorageLimit, StopUnit::Bytes),
            Setting::EmitUseLocationSteps => (3, 4, StopCause::SearchLimit, StopUnit::Count),
            other => panic!("unexpected setting {other:?}"),
        };
        let limit =
            fsl_foundation::diagnostic::LimitExceeded::new(setting, bound, u128::from(needed));
        let detail = serde_json::Map::from_iter([
            ("reason".to_owned(), json!(format!("{limit} was reached"))),
            ("kind".to_owned(), json!(setting.kind().catalog_cause())),
            ("bound".to_owned(), json!(bound.to_string())),
            ("actual".to_owned(), json!(needed.to_string())),
            ("setting".to_owned(), json!(setting.name())),
        ]);
        let mut terminal = TerminalRecord::disposition_unavailable_graph_stopped_at_producer(
            fsl_foundation::RequestIndex::new(0),
            Code::StageLimitExceeded,
            filament_semantic_value::catalog::CatalogCode::new(
                Code::StageLimitExceeded.as_str(),
                setting.kind().catalog_cause(),
            ),
            detail,
            StopRecord {
                cause,
                setting: Some(setting.name()),
                bound: Some(bound),
                needed: Some(StopNeeded {
                    amount: filament_exact::Needed::Exact(needed),
                    unit,
                }),
                location: None,
                call_stack: Vec::new(),
                position: None,
                steps: None,
            },
            locus,
        );
        serde_json::to_value(super::OutcomeItem::from_terminal(&mut terminal))
            .expect("typed source-use producer item serializes")
    }

    /// FR-621-AC-52: the reader pairs storage-denial loci with the exact
    /// source-use stop and detects missing causes by typed producer identity.
    #[test]
    #[trace("FR-621-AC-52")]
    fn source_use_stop_readback_checks_typed_locus_and_cause_identity() {
        let source_declaration =
            source_use_item("emit.use_location_storage", "source_declaration", true);
        validate_producer_stop_item(&source_declaration, 0)
            .expect("a source-declaration storage denial reads back");
        let composite_alias = source_use_item("emit.use_location_storage", "composite_alias", true);
        validate_producer_stop_item(&composite_alias, 0)
            .expect("a composite-alias storage denial reads back");

        let published: Value =
            serde_json::from_str(super::OUTCOME_SCHEMA_1).expect("published outcome schema parses");
        let item_schema = json!({
            "$schema": published["$schema"],
            "$defs": published["$defs"],
            "$ref": "#/$defs/item"
        });
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&item_schema)
            .expect("published item schema compiles");
        schema
            .validate(&source_declaration)
            .unwrap_or_else(|errors| {
                panic!(
                    "source declaration schema errors: {}",
                    errors.map(|error| error.to_string()).collect::<Vec<_>>().join("; ")
                )
            });
        assert!(schema.is_valid(&composite_alias), "{composite_alias}");

        let mut wrong_pair = source_use_item("emit.use_location_steps", "source_declaration", true);
        assert!(validate_producer_stop_item(&wrong_pair, 0).is_err());
        assert!(
            !schema.is_valid(&wrong_pair),
            "published schema accepts a storage locus paired with a steps stop"
        );
        wrong_pair["cause"]["producer_locus"]["index"] = json!("00");
        assert!(validate_producer_stop_item(&wrong_pair, 0).is_err());

        let mut wrong_cause =
            source_use_item("emit.use_location_storage", "source_declaration", true);
        wrong_cause["cause"]["stop"]["cause"] = json!("search-limit");
        assert!(validate_producer_stop_item(&wrong_cause, 0).is_err());
        assert!(
            !schema.is_valid(&wrong_cause),
            "published schema accepts a source locus with a non-storage stop cause"
        );

        let mut wrong_unit =
            source_use_item("emit.use_location_storage", "source_declaration", true);
        wrong_unit["cause"]["stop"]["needed"]["unit"] = json!("count");
        assert!(validate_producer_stop_item(&wrong_unit, 0).is_err());
        assert!(
            !schema.is_valid(&wrong_unit),
            "published schema accepts a storage stop with a non-byte needed unit"
        );

        let mut missing_cause = source_declaration.clone();
        missing_cause.as_object_mut().unwrap().remove("cause");
        missing_cause["record"]
            .as_object_mut()
            .unwrap()
            .remove("producer_stop");
        missing_cause["record"]["diagnostic"]["detail"]["reason"] =
            json!("edited prose must not erase the typed source-use identity");
        assert!(validate_producer_stop_item(&missing_cause, 0).is_err());

        let mut missing_cause_with_marker = source_declaration;
        missing_cause_with_marker
            .as_object_mut()
            .unwrap()
            .remove("cause");
        assert!(validate_producer_stop_item(&missing_cause_with_marker, 0).is_err());

        let mut markerless =
            source_use_item("emit.use_location_storage", "source_declaration", false);
        assert!(
            !schema.is_valid(&markerless),
            "marker removal cannot turn a typed record into a legacy record"
        );
        assert!(validate_producer_stop_item(&markerless, 0).is_err());

        let mut legacy =
            source_use_item("emit.use_location_storage", "source_declaration", false);
        let legacy_cause = legacy
            .as_object_mut()
            .unwrap()
            .remove("cause")
            .expect("legacy cause starts beside the record");
        legacy["record"]["cause"] = legacy_cause;
        legacy["record"]["result"] = json!("incomplete");
        legacy["request"] = Value::Null;
        assert!(schema.is_valid(&legacy), "{legacy}");
        validate_producer_stop_item(&legacy, 0)
            .expect("historical nested-cause records retain their legacy wire form");

        let mut forged_legacy =
            source_use_item("emit.use_location_storage", "source_declaration", false);
        forged_legacy["record"]["result"] = json!("incomplete");
        forged_legacy["record"]["seed"] = json!("forged");
        forged_legacy["request"] = Value::Null;
        assert!(
            !schema.is_valid(&forged_legacy),
            "a seed field cannot substitute for the historical nested cause"
        );
        assert!(validate_producer_stop_item(&forged_legacy, 0).is_err());

        let mut misplaced_result = legacy.clone();
        let record_result = misplaced_result["record"]
            .as_object_mut()
            .unwrap()
            .remove("result")
            .expect("historical result starts in the record");
        misplaced_result["result"] = record_result;
        misplaced_result["record"]["seed"] = json!("forged");
        assert!(
            !schema.is_valid(&misplaced_result),
            "item result cannot substitute for the historical record result"
        );
        assert!(validate_producer_stop_item(&misplaced_result, 0).is_err());

        let mut unknown_owner =
            source_use_item("emit.use_location_storage", "source_declaration", true);
        unknown_owner["record"]["producer_stop"] = json!("unknown");
        assert!(validate_producer_stop_item(&unknown_owner, 0).is_err());
        assert!(
            !schema.is_valid(&unknown_owner),
            "unknown producer-owner discriminators are rejected"
        );

        let mut malformed =
            source_use_item("emit.use_location_storage", "source_declaration", true);
        malformed["cause"]["producer_locus"]["index"] = json!(7);
        assert!(!schema.is_valid(&malformed));
        markerless["cause"]["producer_locus"]["index"] = json!(7);
        assert!(!schema.is_valid(&markerless));

        for locus in [
            SourceUseLocus::SourceDeclaration(0),
            SourceUseLocus::CompositeAlias(0),
        ] {
            let item = real_source_use_item(locus);
            assert_eq!(item["record"]["producer_stop"], "source-use");
            let wire = json!({
                "format": super::OUTCOME_FORMAT,
                "operation": "analyze",
                "last_stage": "S4",
                "category": "incomplete",
                "items": [item],
                "diagnostics": [],
                "artifacts": [],
                "result": null,
                "registry": [],
                "aggregate": {"status": "incomplete", "gaps": []}
            });
            super::read_outcome_document_owned(wire)
                .expect("the actual typed producer item reads back");
        }
    }
}

#[cfg(test)]
mod shared_recording_publication_tests;

#[cfg(test)]
mod record_wire_tests;

#[cfg(test)]
mod correction_projection_tests;

#[cfg(test)]
mod replay_settlement_tests;

#[cfg(test)]
mod native_resident_readback_tests {
    use ix_trace_rs::trace;
    use serde_json::Value;

    #[test]
    #[trace("TC-1161", "FR-255-AC-83")]
    fn resident_stop_for_each_field_preserves_its_capacity_and_unit_on_readback() {
        use fsl_foundation::native_execution_limits::{
            NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentUsage,
        };
        use fsl_foundation::stop_record::{StopCause, StopNeeded, StopUnit};
        use fsl_foundation::{BackendId, RequestIndex, SettingLimits};
        use super::OutcomeItem;
        use fsl_replay_base::proof_result::TerminalRecord;
        use fsl_replay_base::result::terminal_data::IncompleteCause;
        use fsl_replay_spine::spine::native_result::read_result_entry_stop;

        let usage = ResidentUsage {
            candidate_tile_rows: 2,
            candidate_tile_bytes: std::mem::size_of::<[[u64; 4]; 2]>() as u128,
            staged_output_slots: 3,
            staged_output_bytes: std::mem::size_of::<[[u64; 6]; 3]>() as u128,
            merge_workspace_bytes: std::mem::size_of::<[usize; 10]>() as u128,
            parent_task_descriptors: 1,
        };
        for (resource, needed, cause, unit) in [
            (
                NativeExecutionLimit::CandidateTileRows,
                2,
                StopCause::SearchLimit,
                StopUnit::Count,
            ),
            (
                NativeExecutionLimit::CandidateTileBytes,
                std::mem::size_of::<[[u64; 4]; 2]>() as u64,
                StopCause::StorageLimit,
                StopUnit::Bytes,
            ),
            (
                NativeExecutionLimit::StagedOutputSlots,
                3,
                StopCause::SearchLimit,
                StopUnit::Count,
            ),
            (
                NativeExecutionLimit::StagedOutputBytes,
                std::mem::size_of::<[[u64; 6]; 3]>() as u64,
                StopCause::StorageLimit,
                StopUnit::Bytes,
            ),
            (
                NativeExecutionLimit::MergeWorkspaceBytes,
                std::mem::size_of::<[usize; 10]>() as u64,
                StopCause::StorageLimit,
                StopUnit::Bytes,
            ),
            (
                NativeExecutionLimit::ParentTaskDescriptors,
                1,
                StopCause::SearchLimit,
                StopUnit::Count,
            ),
        ] {
            let setting = resource.setting();
            let mut limits = NativeExecutionLimitsV1::default();
            assert!(limits.set_bound(setting, needed - 1));
            let budget = NativeExecutionBudget::new(limits);
            let Err(reported) = budget.reserve(usage) else {
                panic!("{setting} must stop one below the fixture capacity");
            };
            let mut terminal = TerminalRecord::incomplete(
                RequestIndex::new(0),
                BackendId::new("fsl-model-check"),
                IncompleteCause::Stopped { stop: reported.clone() },
            );
            let item = serde_json::to_value(OutcomeItem::from_terminal(&mut terminal)).unwrap();
            let cause_wire = &item["cause"];
            assert_eq!(cause_wire["kind"], "stopped", "{item}");
            let stop = read_result_entry_stop(&cause_wire["stop"])
                .unwrap_or_else(|_| panic!("the common stop must read strictly: {cause_wire}"));
            assert_eq!(&stop, reported.as_ref());
            assert_eq!(stop.setting, Some(setting.name()));
            assert_eq!(stop.cause, cause);
            assert_eq!(stop.bound, Some(needed - 1));
            assert_eq!(
                stop.needed,
                Some(StopNeeded {
                    amount: filament_exact::Needed::Exact(needed),
                    unit
                })
            );
            assert_eq!(stop.position, None);

            for bound in [needed, needed + 1] {
                assert!(limits.set_bound(setting, bound));
                let budget = NativeExecutionBudget::new(limits);
                let _lease = budget.reserve(usage).unwrap();
            }
        }
    }
}
