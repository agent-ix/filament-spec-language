// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-267: canonical clause-run result production from the FR-109 report.

use filament_semantic_value::provenance::OccurrenceKey;
use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_canonical::{
    Document, Encode, Limits, Node, NodeRef, Reservation, ReservationDenied, Sink, Writer,
};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::diagnostic::Locus;
use fsl_foundation::wire_format::WireFormat;
use serde::Deserialize;
use serde_json::value::RawValue;

use super::call::{CallOutcome, CallRefusal, CallValue};
use super::{ClauseDisposition, ClauseRunReport};
use crate::limits::AccountingLimits;
use crate::model_check::limits::ModelCheckLimit;
use crate::proof_result::SettlementBasis;
use crate::result::RecordWire;
use fsl_semantics::model::observation::FrameWitness;
use fsl_semantics::value::environment_stage::membership_failure_cause;
use ix_trace_rs::implements;

mod wire;
use wire::{
    present, AdmissionUsage, AdmittedWire, Category, ClauseRunDocument, CounterUsage, Disposition,
    FrameWitnessRecord, InternalFault, LateWire, ModelLimits, Outcome, OutcomeValue, RefusalRecord,
    RunResultFormat, Stage, SupportWire, Usage,
};
use wire::{source_identity_uri, validate_extraction, OperationContract};
pub use wire::{
    CallLocation, CallLocusRecord, CallOrigin, DocumentObject, ExtractionBinding, ExtractionBody,
    ExtractionMap, ExtractionOriginal, ExtractionOutcome, ExtractionPosition, ExtractionRecord,
    ExtractionRegion, ExtractionSegment, ExtractionSegments, ExtractionSpan, FieldValue,
    FieldsView, Located, OperationClause, RefusalLocus, RunPosition, RunSpan, SourceRef,
};

mod label;
pub use label::{read_labelled, read_route_result, FormatMarker, Label, Labelled, RouteResult};
mod protocol;
pub use protocol::{
    ProtocolAnalysisKind, ProtocolAnalysisRecord, ProtocolIncompleteCause,
    ProtocolInconclusiveCause, ProtocolProofBasis, ProtocolRecordError, ProtocolSettlementEntry,
    UnsupportedDiagnostic,
};
mod temporal;
pub(crate) use temporal::undefined_cause;
pub(crate) use temporal::{fairness_wire, replay_locus_wire, replay_outcome_wire};
pub use temporal::{
    ClosureRead, CounterexampleRead, DimensionRead, EffectiveIdRead, FairnessGranularityRead,
    FairnessKindRead, FairnessOperationRead, FairnessRead, GuardRead, IndeterminateReasonRead,
    ModelBindingRead, ModelStepRead, ModelTransitionRead, ProgressValueRead, StepTag,
    TemporalRecord, UndefinedLocusRead,
};

/// Why a clause-run report could not be written as a canonical document.
#[derive(Debug, thiserror::Error)]
pub enum NativeRunResultError {
    /// A composed disposition does not satisfy the shared reader's contract.
    #[error("invalid composed disposition: {0}")]
    Disposition(#[from] NativeRunReadError),
    /// The report's settlement basis and witness disagree.
    #[error("basis and witness presence disagree")]
    BasisWitness,
    /// A verdict has no decisive or closed settlement, or a non-verdict has one.
    #[error("basis and disposition disagree")]
    BasisDisposition,
    /// A separating witness did not have the record its family assigns.
    #[error("invalid separating witness: {0}")]
    Witness(#[from] crate::result::CauseCodecError),
    /// A temporal violation's report holds no observed counterexample at its
    /// position (FR-330 Outputs), or one of the other refutation kind.
    #[error("a temporal violation needs its observed counterexample at its position")]
    Counterexample,
    /// A carried model witness needs the actual request's expansion ceiling.
    #[error("a model counterexample requires its actual model selection")]
    ModelSelectionRequired,
    /// A body-walk failure reached a boundary that only reads occurrence metadata.
    #[error("unexpected body-walk attribution at a metadata boundary: {}", .0.reason)]
    SourceAttributionInvariant(Box<super::clause::PackageAtomAttributionFailure>),
    /// A temporal report's basis is not its verdict's FR-266 Temporal row.
    #[error("temporal basis disagrees with its verdict")]
    TemporalBasis,
    /// The finite-window result's correction relation is refused (FR-526).
    #[error("the correction relation is refused: {0}")]
    Correction(#[from] super::clause::CorrectionRefusal),
    /// The report's progress ledger has no document form.
    #[error("cannot write the progress ledger: {0}")]
    Ledger(#[from] super::clause::LedgerReadError),
    /// An item refusal names a code the catalog does not define.
    #[error("unknown catalog code `{0}`")]
    UnknownCatalogCode(String),
    /// The typed report could not be represented as JSON.
    #[error("cannot serialize clause-run result: {0}")]
    Json(#[from] serde_json::Error),
    /// The canonical reader refused a producer document.
    #[error("cannot read clause-run result for canonical encoding: {0}")]
    Read(#[from] filament_canonical::ReadError),
    /// The canonical encoder could not write the report.
    #[error("cannot encode clause-run result canonically: {0}")]
    Canonical(#[from] filament_canonical::Error),
    /// A semantic-incomplete result has not reached its owner-funded field boundary.
    #[error("semantic-incomplete projection has not been admitted by its owner: {0:?}")]
    IncompleteProjection(fsl_foundation::semantic_incomplete::IncompleteProjectionState),
}

/// A refused `native-run-result/2` read, with the failing wire member named.
#[derive(Debug, thiserror::Error)]
pub enum NativeRunReadError {
    /// The identifier is absent or is not the one supported version.
    #[error("unsupported format: {0}")]
    UnsupportedFormat(String),
    /// The document or a closed member is malformed.
    #[error("invalid native run result: {0}")]
    Malformed(#[from] serde_json::Error),
    /// A closed member has a wrong type or shape at this exact path.
    #[error("invalid member {member}: {source}")]
    MalformedMember {
        /// The structured member path.
        member: String,
        /// The original JSON decoder error with its line and column.
        #[source]
        source: serde_json::Error,
    },
    /// The canonical JSON reader refused the document, including an encoded
    /// input longer than [`NativeRunLimits::max_input_bytes`].
    #[error("invalid native run result: {0}")]
    Read(#[from] filament_canonical::ReadError),
    /// Decoding would take the working heap past
    /// [`NativeRunLimits::max_working_bytes`]. No partial result exists.
    #[error("native run result needs {required} working bytes, over the bound of {bound}")]
    WorkingBytes {
        /// The caller's working-byte bound.
        bound: u64,
        /// The cumulative working bytes including the refused growth.
        required: u64,
    },
    /// The allocator refused a checked, bounded reader reservation.
    #[error("cannot allocate {requested} diagnostic entries for {member}")]
    Allocation {
        /// Member whose allocation failed.
        member: &'static str,
        /// Number of entries requested after the working-budget check.
        requested: usize,
    },
    /// A report member contradicts another report member.
    #[error("invalid member {member}: {reason}")]
    Invalid {
        /// The member at fault.
        member: &'static str,
        /// The failed constraint.
        reason: &'static str,
    },
    /// The typed separating record is malformed.
    #[error("invalid member witness: {0}")]
    Witness(#[from] crate::result::CauseCodecError),
    /// A protocol-analysis record's `analysis.key` does not read; a
    /// removed member is `invalid_runtime_input`/`missing-member` naming it
    /// (FSpec FR-352).
    #[error("invalid member analysis.key: {0}")]
    AnalysisKey(#[source] crate::protocol_analysis::KeyReadError),
}

/// FR-535: the caller's two independent bounds on reading one `/2` document.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct NativeRunLimits {
    /// The longest encoded document read; a longer one is refused before any
    /// of it is parsed.
    pub max_input_bytes: u64,
    /// The cumulative heap the read may grow, in the unit of
    /// [`filament_canonical::Reservation`]: the shared reader's tree, the
    /// writer heap and canonical copy of each re-encoded member, and the
    /// canonical length of each envelope decoded into typed records.
    pub max_working_bytes: u64,
}

impl NativeRunLimits {
    /// No bound on either provision.
    pub const UNBOUNDED: Self = Self {
        max_input_bytes: u64::MAX,
        max_working_bytes: u64::MAX,
    };
}

/// A cumulative working-byte budget shared by every growth of one read.
struct WorkingBudget {
    bound: u64,
    charged: u64,
    refused: Option<u64>,
}

impl WorkingBudget {
    fn new(bound: u64) -> Self {
        Self {
            bound,
            charged: 0,
            refused: None,
        }
    }

    fn charge(&mut self, bytes: u64) -> Result<(), NativeRunReadError> {
        self.reserve(usize::try_from(bytes).unwrap_or(usize::MAX))
            .map_err(|_| self.denied())
    }

    fn denied(&self) -> NativeRunReadError {
        NativeRunReadError::WorkingBytes {
            bound: self.bound,
            required: self.refused.unwrap_or(u64::MAX),
        }
    }

    /// The refusal for a failed canonical copy: the working bound when it
    /// denied the growth, the member fault otherwise.
    fn copy_failure(&self, member: &'static str, reason: &'static str) -> NativeRunReadError {
        if self.refused.is_some() {
            self.denied()
        } else {
            NativeRunReadError::Invalid { member, reason }
        }
    }

    /// The canonical bytes of `value`, the exact length charged before the
    /// output buffer exists.
    fn canonical<T: Encode + ?Sized>(
        &mut self,
        value: &T,
    ) -> Result<Vec<u8>, filament_canonical::Error> {
        let mut count = ByteCount(0);
        filament_canonical::encode_with_reservation(
            &mut count,
            value,
            Limits::new(u64::MAX),
            &mut *self,
        )?;
        self.reserve(usize::try_from(count.0).unwrap_or(usize::MAX))
            .map_err(|_| filament_canonical::Error::ReservationDenied {
                requested: usize::try_from(count.0).unwrap_or(usize::MAX),
            })?;
        filament_canonical::to_vec(value, Limits::new(u64::MAX))
    }
}

impl Reservation for WorkingBudget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let total = self
            .charged
            .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
        if total > self.bound {
            self.refused = Some(total);
            return Err(ReservationDenied);
        }
        self.charged = total;
        Ok(())
    }
}

/// A sink that only counts the canonical bytes it is given.
struct ByteCount(u64);

impl Sink for ByteCount {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        self.0 = self
            .0
            .saturating_add(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
        Ok(())
    }
}

/// The two closed result variants of the same `/2` reader.
pub enum NativeRunResult {
    /// A clause run reached `run_clause` and returned its report.
    Clause(Box<ClauseRunRecord>),
    /// Request intake or command handling failed before a report existed.
    CommandError(Box<CommandErrorRecord>),
    /// A local-projection or realizability analysis returned a result
    /// (FSpec FR-352 "Protocol-analysis result").
    ProtocolAnalysis(Box<ProtocolAnalysisRecord>),
}

/// The typed clause-run document returned by the strict reader.
pub struct ClauseRunRecord(
    ClauseRunDocument,
    Option<Vec<u8>>,
    Option<FrameWitness>,
    Option<TemporalRecord>,
    Option<OccurrenceKey>,
);

impl ClauseRunRecord {
    /// The compiled package's `{name, lock}` identity, when the run compiled
    /// its unit (FR-267 "Run identity wire").
    #[implements("FR-267-AC-38")]
    pub fn package_id(&self) -> Option<&filament_contract_model::ContractSourceV1> {
        self.0.package_id.as_ref()
    }

    /// The claim occurrence the run drove, when its selection named a state
    /// or temporal clause. A document with a claim also has a
    /// [`Self::package_id`].
    #[implements("FR-267-AC-38")]
    pub fn claim(&self) -> Option<&OccurrenceKey> {
        self.4.as_ref()
    }

    /// The Quire-backed source extraction record, when this run consumed a
    /// Markdown source through extraction.
    #[implements("FR-267-AC-17")]
    pub fn extraction(&self) -> Option<&ExtractionRecord> {
        self.0.extraction.as_ref()
    }

    /// The settlement basis label.
    pub fn basis(&self) -> &'static str {
        self.0.basis.as_str()
    }

    /// The document's four outcome axes (FR-622).
    pub fn axes(&self) -> crate::OutcomeAxes {
        self.0.axes
    }

    /// Whether the document carries a separating witness.
    pub fn has_witness(&self) -> bool {
        self.0.witness.is_some()
    }

    /// The typed separating witness, resolved against the checked package
    /// named by this result. A consumer must supply that trusted package.
    pub fn witness(
        &self,
        package: &fsl_package::CheckedPackage,
    ) -> Result<Option<crate::result::SeparatingWitnessRecord>, crate::result::CauseCodecError>
    {
        match (&self.0.witness, &self.1) {
            (Some(witness), Some(bytes)) => {
                let element = filament_canonical::read(bytes, u64::MAX)?;
                witness.read_state(package, element.root()).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The complete evaluated frame witness, separate from the top-level
    /// FR-351 separating witness.
    pub fn frame_witness(&self) -> Option<&FrameWitness> {
        self.2.as_ref()
    }

    /// The reported disposition stage.
    pub fn stage(&self) -> &'static str {
        self.0.disposition.stage.as_str()
    }

    /// The reported outcome category.
    pub fn category(&self) -> &'static str {
        self.0.disposition.category.as_str()
    }

    /// The truth of a completed Boolean claim, when one exists.
    pub fn truth(&self) -> Option<bool> {
        self.0.disposition.truth
    }

    /// The catalog code of a non-verdict disposition, when it has one.
    pub fn code(&self) -> Option<&str> {
        self.0
            .disposition
            .refusal
            .as_ref()
            .map(|r| r.code.as_str())
            .or(match self.0.disposition.outcome.as_ref() {
                Some(Outcome::Refused { code, .. }) => Some(code.as_str()),
                _ => None,
            })
    }

    /// The catalog cause of a non-verdict disposition, when it has one.
    pub fn cause(&self) -> Option<&str> {
        self.0
            .disposition
            .refusal
            .as_ref()
            .and_then(|r| r.cause.as_deref())
            .or(match self.0.disposition.outcome.as_ref() {
                Some(Outcome::Refused { cause, .. }) => Some(cause.as_str()),
                _ => None,
            })
    }

    /// Structured refusal fields supplied by the underlying stage; a list
    /// member reads as its kinds joined by commas.
    pub fn fields(&self) -> Option<FieldsView<'_>> {
        self.0
            .disposition
            .refusal
            .as_ref()
            .and_then(|r| r.fields.as_ref())
            .map(FieldsView::Refusal)
            .or(match self.0.disposition.outcome.as_ref() {
                Some(Outcome::Refused { fields, .. }) => fields
                    .as_ref()
                    .and_then(serde_json::Value::as_object)
                    .map(FieldsView::Outcome),
                _ => None,
            })
    }

    /// Whether a refused S6a outcome retains its located source region.
    pub fn has_outcome_locus(&self) -> bool {
        matches!(
            self.0.disposition.outcome.as_ref(),
            Some(Outcome::Refused { locus: Some(_), .. })
        )
    }

    /// The typed source locus of a refused S6a outcome, when assigned.
    pub fn outcome_locus(&self) -> Option<&CallLocusRecord> {
        match self.0.disposition.outcome.as_ref() {
            Some(Outcome::Refused { locus, .. }) => locus.as_ref(),
            _ => None,
        }
    }

    /// Whether a refused S6a outcome retains its typed expression location.
    pub fn has_outcome_location(&self) -> bool {
        matches!(
            self.0.disposition.outcome.as_ref(),
            Some(Outcome::Refused {
                location: Some(_),
                ..
            })
        )
    }

    /// The typed expression location of a refused S6a outcome, when assigned.
    pub fn outcome_location(&self) -> Option<&CallLocation> {
        match self.0.disposition.outcome.as_ref() {
            Some(Outcome::Refused { location, .. }) => location.as_deref(),
            _ => None,
        }
    }

    /// The source locus of a pre-evaluation or frame refusal, when assigned.
    pub fn refusal_locus(&self) -> Option<&RefusalLocus> {
        self.0
            .disposition
            .refusal
            .as_ref()
            .and_then(|r| r.locus.as_ref())
    }

    /// The typed `disposition.temporal` member of a `Temporal` selection's
    /// evaluate disposition (FR-267), when present.
    pub fn temporal(&self) -> Option<&TemporalRecord> {
        self.3.as_ref()
    }

    /// The stable identifiers of an internal failure, when present.
    pub fn internal_fault(&self) -> Option<(&str, &str)> {
        self.0
            .disposition
            .internal_fault
            .as_ref()
            .map(|fault| (fault.stage.as_str(), fault.invariant.as_str()))
    }

    /// The S6a outcome, when evaluation returned one.
    #[implements("FR-090-AC-27")]
    pub fn outcome(&self) -> Option<NativeRunOutcome<'_>> {
        self.0
            .disposition
            .outcome
            .as_ref()
            .map(|outcome| match outcome {
                Outcome::Completed {
                    value: OutcomeValue::Boolean { value },
                } => NativeRunOutcome::Boolean(*value),
                Outcome::Completed {
                    value: OutcomeValue::Integer { decimal },
                } => NativeRunOutcome::Integer(decimal),
                Outcome::Refused {
                    code,
                    cause,
                    fields,
                    locus,
                    location,
                } => NativeRunOutcome::Refused {
                    code,
                    cause,
                    fields: fields.as_ref(),
                    locus: locus.as_ref(),
                    location: location.as_deref(),
                },
                Outcome::Undefined { reason } => NativeRunOutcome::Undefined(reason),
                Outcome::Incomplete {
                    limit,
                    value,
                    setting,
                } => NativeRunOutcome::Incomplete {
                    limit,
                    value: value.as_deref(),
                    setting: setting.as_deref(),
                },
                Outcome::FamilyIncomplete {
                    code,
                    cause,
                    fields,
                    occurrence_index,
                    value_path,
                } => NativeRunOutcome::FamilyIncomplete {
                    code,
                    cause,
                    fields: fields.as_ref(),
                    occurrence_index: *occurrence_index,
                    value_path: value_path.as_ref(),
                },
            })
    }

    /// Admission bytes, objects and values consumed, in that order.
    pub fn admission_usage(&self) -> (u64, u64, u64) {
        let usage = &self.0.usage.admission;
        (usage.document_bytes, usage.objects, usage.values)
    }

    /// The number of evaluation meter charges admitted.
    pub fn evaluation_admissions(&self) -> u64 {
        self.0.usage.evaluation_admissions
    }

    /// Evaluation counter names and consumed amounts, in catalog order.
    pub fn evaluation_consumed(&self) -> impl Iterator<Item = (&str, u64)> {
        self.0
            .usage
            .evaluation_consumed
            .iter()
            .map(|counter| (counter.kind.as_str(), counter.consumed))
    }
}

/// The typed S6a outcome retained by a clause-run document.
pub enum NativeRunOutcome<'a> {
    /// A Boolean claim completed with this truth.
    Boolean(bool),
    /// An integer value completed with this canonical decimal spelling.
    Integer(&'a str),
    /// Evaluation refused at its catalogued cause, retaining each assigned
    /// FR-100 member as a typed borrowed value.
    Refused {
        /// The catalog code.
        code: &'a str,
        /// The catalog cause.
        cause: &'a str,
        /// Cause-specific fields, when assigned.
        fields: Option<&'a serde_json::Value>,
        /// The source locus, when assigned.
        locus: Option<&'a CallLocusRecord>,
        /// The expression location, when assigned.
        location: Option<&'a CallLocation>,
    },
    /// The claim was undefined for this reason.
    Undefined(&'a str),
    /// Evaluation stopped at a limit.
    Incomplete {
        /// The limit's name.
        limit: &'a str,
        /// Its configured bound, for a limit a setting raises.
        value: Option<&'a str>,
        /// The setting that raises it, when one does.
        setting: Option<&'a str>,
    },
    /// Evaluation stopped on a semantic family result, retaining its cause.
    FamilyIncomplete {
        /// The family catalog code.
        code: &'a str,
        /// The catalog cause assigned to the code.
        cause: &'a str,
        /// Catalog-defined cause fields.
        fields: Option<&'a serde_json::Value>,
        /// The source occurrence index, when supplied by the cause.
        occurrence_index: Option<usize>,
        /// Exact typed FR-207 source path in its canonical wire form.
        value_path: Option<&'a serde_json::Value>,
    },
}

/// The typed command-error document returned by the strict reader.
pub struct CommandErrorRecord(CommandErrorRead, Document);

impl CommandErrorRecord {
    /// The stage that failed.
    pub fn stage(&self) -> &str {
        &self.0.stage
    }

    /// The catalog code of the command failure.
    pub fn code(&self) -> &str {
        &self.0.code
    }

    /// The catalog cause, where the code has one.
    pub fn cause(&self) -> Option<&str> {
        self.0.cause.as_deref()
    }

    /// The human-readable diagnostic.
    pub fn message(&self) -> &str {
        &self.0.message
    }

    /// The code-specific detail object in the original canonical arena.
    /// A caller can inspect arbitrarily deep details without a JSON parser's
    /// recursive descent limit.
    pub fn details(&self) -> NodeRef<'_> {
        self.1
            .root()
            .get("details")
            .expect("validated command-error document has details")
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CommandErrorRead {
    format: String,
    stage: String,
    code: String,
    #[serde(default, deserialize_with = "present")]
    cause: Option<String>,
    message: String,
    #[serde(rename = "details")]
    _details: Box<RawValue>,
    basis: SettlementBasis,
}

fn read_typed<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, NativeRunReadError> {
    let mut decoder = serde_json::Deserializer::from_slice(bytes);
    serde_path_to_error::deserialize(&mut decoder).map_err(|error| {
        NativeRunReadError::MalformedMember {
            member: error.path().to_string(),
            source: error.into_inner(),
        }
    })
}

/// FR-267 "Run identity wire": the claim `document` binds, refusing a claim
/// of another role, a claim without its package and either member beside a
/// compile-stage disposition.
#[implements("FR-267-AC-40")]
fn validate_run_identity(
    document: &ClauseRunDocument,
) -> Result<Option<OccurrenceKey>, NativeRunReadError> {
    let invalid = |member, reason| NativeRunReadError::Invalid { member, reason };
    if matches!(document.disposition.stage, Stage::Compile) {
        let member = match (&document.package_id, &document.claim) {
            (Some(_), _) => Some("package_id"),
            (None, Some(_)) => Some("claim"),
            (None, None) => None,
        };
        if let Some(member) = member {
            return Err(invalid(
                member,
                "a compile-stage document names no package or claim",
            ));
        }
    }
    let Some(claim) = &document.claim else {
        return Ok(None);
    };
    if document.package_id.is_none() {
        return Err(invalid("claim", "a claim requires its package_id"));
    }
    claim
        .claim_key()
        .map(Some)
        .ok_or_else(|| invalid("claim", "the occurrence role is `claim`"))
}

/// FR-096's kernel rows always carry a located record and these catalog
/// fields. Family causes without a row have no fields; their optional
/// location cannot be inferred from their code alone.
#[ix_trace_rs::string_edge]
fn kernel_fields(code: &str) -> Option<&'static [&'static str]> {
    match code {
        "cardinality_out_of_bound" => Some(&["collection", "bound", "count"]),
        "foreign_reference" => Some(&["required", "supplied"]),
        "inexact_decimal"
        | "inexact_conversion"
        | "decimal_out_of_domain"
        | "division_out_of_domain"
        | "modulo_out_of_domain"
        | "text_length_out_of_domain"
        | "integer_out_of_domain"
        | "rational_out_of_domain"
        | "ieee_rational_out_of_domain" => Some(&["expected"]),
        "ieee_not_exact" => Some(&["expected", "flags"]),
        "ieee_nan_payload_not_representable" => Some(&["expected", "actual"]),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn kernel_causes(code: &str) -> Option<&'static [&'static str]> {
    match code {
        "cardinality_out_of_bound" => Some(&["above-maximum", "below-minimum"]),
        "foreign_reference" => Some(&["foreign-universe"]),
        "inexact_decimal" => Some(&["nonzero-discarded-digit"]),
        "inexact_conversion" => Some(&["inexact-conversion"]),
        "division_out_of_domain" => Some(&["quotient-outside-domain", "remainder-outside-domain"]),
        "ieee_not_exact" => Some(&["rounding-required"]),
        "ieee_nan_payload_not_representable" => Some(&["payload-exceeds-target"]),
        "decimal_out_of_domain"
        | "modulo_out_of_domain"
        | "text_length_out_of_domain"
        | "integer_out_of_domain"
        | "rational_out_of_domain"
        | "ieee_rational_out_of_domain" => Some(&["outside-domain"]),
        _ => None,
    }
}

/// Reuse the native kernel diagnostic owner's closed cause rows.
#[implements("FSpec-FR-331-AC-80")]
pub(crate) fn kernel_diagnostic_pair(code: &str, cause: &str) -> bool {
    kernel_causes(code).is_some_and(|causes| causes.contains(&cause))
}

/// Required catalog-owned kernel payload names, shared by both native readers.
#[implements("FSpec-FR-331-AC-80")]
pub(crate) fn kernel_diagnostic_fields(code: &str) -> Option<&'static [&'static str]> {
    kernel_fields(code)
}

fn validate_refused_outcome(outcome: &Outcome) -> Result<(), NativeRunReadError> {
    let Outcome::Refused {
        code,
        cause,
        fields,
        locus,
        location,
        ..
    } = outcome
    else {
        return Ok(());
    };
    let Some(required) = kernel_fields(code) else {
        return Ok(());
    };
    if !kernel_causes(code).is_some_and(|causes| causes.contains(&cause.as_str())) {
        return Err(NativeRunReadError::Invalid {
            member: "disposition.outcome.cause",
            reason: "kernel refusal cause disagrees with catalog code",
        });
    }
    let Some(fields) = fields.as_ref().and_then(serde_json::Value::as_object) else {
        return Err(NativeRunReadError::Invalid {
            member: "disposition.outcome.fields",
            reason: "kernel refusal needs its catalog fields",
        });
    };
    if fields.len() != required.len()
        || required.iter().any(|key| {
            fields
                .get(*key)
                .and_then(serde_json::Value::as_str)
                .is_none()
        })
    {
        return Err(NativeRunReadError::Invalid {
            member: "disposition.outcome.fields",
            reason: "kernel refusal catalog fields disagree",
        });
    }
    if locus.is_none() {
        return Err(NativeRunReadError::Invalid {
            member: "disposition.outcome.locus",
            reason: "kernel refusal needs its source locus",
        });
    }
    if location.is_none() {
        return Err(NativeRunReadError::Invalid {
            member: "disposition.outcome.location",
            reason: "kernel refusal needs its expression location",
        });
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
fn validate_compile_limit(refusal: &RefusalRecord) -> Result<(), NativeRunReadError> {
    if refusal.code != "stage_limit_exceeded" {
        return Ok(());
    }
    let invalid = || NativeRunReadError::Invalid {
        member: "disposition.refusal.fields",
        reason: "compile limit needs its exact kind, bound, actual and setting",
    };
    let fields = refusal.fields.as_ref().ok_or_else(invalid)?;
    if fields.len() != 4 {
        return Err(invalid());
    }
    let text = |name: &str| fields.get(name).and_then(FieldValue::text);
    let setting = text("setting")
        .and_then(|name| {
            fsl_foundation::Setting::ALL
                .iter()
                .copied()
                .find(|setting| setting.name() == name)
        })
        .ok_or_else(invalid)?;
    let bound = text("bound")
        .and_then(|value| value.parse::<u64>().ok())
        .ok_or_else(invalid)?;
    let actual = text("actual")
        .and_then(|value| value.parse::<u128>().ok())
        .ok_or_else(invalid)?;
    if text("kind") != Some(setting.kind().catalog_cause())
        || refusal.cause.as_deref() != Some(setting.kind().catalog_cause())
        || text("bound") != Some(bound.to_string().as_str())
        || text("actual") != Some(actual.to_string().as_str())
    {
        return Err(invalid());
    }
    Ok(())
}

fn catalog_category(code: &str) -> Option<&'static str> {
    fsl_foundation::diagnostic::catalog_category(code)?;
    Some(
        Code::from_code(code)
            .map_or(
                filament_semantic_value::catalog::Category::Refusal,
                Code::category,
            )
            .as_str(),
    )
}

/// The setting that raises the limit an `incomplete` outcome names (FSpec
/// FR-352 "Members"), or `None` for a limit no setting raises.
fn raising_setting(limit: &str) -> Option<&'static str> {
    let expansion = ModelCheckLimit::MaxCandidates;
    if limit == expansion.as_str() {
        return Some(expansion.setting());
    }
    filament_exact::LimitKind::ALL
        .into_iter()
        .chain([filament_exact::LimitKind::LiveOccurrences])
        .find(|counter| AccountingLimits::limit_field(*counter) == limit)
        .map(AccountingLimits::setting_name)
}

/// An `incomplete` outcome carries `value` and `setting` exactly when its
/// limit is one a setting raises.
#[implements("FR-267-AC-43", "FSpec-FR-352-AC-30")]
fn validate_limit_outcome(outcome: Option<&Outcome>) -> Result<(), NativeRunReadError> {
    let Some(Outcome::Incomplete {
        limit,
        value,
        setting,
    }) = outcome
    else {
        return Ok(());
    };
    let invalid = |member, reason| Err(NativeRunReadError::Invalid { member, reason });
    let expected = raising_setting(limit);
    if setting.as_deref() != expected {
        return invalid(
            "disposition.outcome.setting",
            "setting is the one that raises the limit, absent when none does",
        );
    }
    let canonical = value.as_ref().is_some_and(|value| {
        value
            .parse::<u64>()
            .is_ok_and(|bound| bound.to_string() == *value)
    });
    if value.is_some() != expected.is_some() || (value.is_some() && !canonical) {
        return invalid(
            "disposition.outcome.value",
            "value is the bound as a decimal string, present with setting",
        );
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-941-AC-8")]
fn validate_disposition(value: &Disposition) -> Result<(), NativeRunReadError> {
    let invalid = |member, reason| NativeRunReadError::Invalid { member, reason };
    temporal::refuse_temporal_only_outcome(value.outcome.as_ref())?;
    if let Some(refusal) = &value.refusal {
        if let Some(locus) = &refusal.locus {
            validate_refusal_locus(locus)?;
        }
    }
    if let Some(contract) = &value.operation_contract {
        let declaration = contract.operation.typed();
        let (kind, member) = match contract.kind {
            OperationClause::Requires => (OperationClause::Requires, "pre"),
            OperationClause::Ensures => (OperationClause::Ensures, "post"),
        };
        let expected_member = format!("Operation.{member}[{}]", contract.position);
        let origin_matches = matches!(
            &contract.location.origin,
            CallOrigin::ModelOperationClause {
                operation,
                clause,
                position,
            } if operation == &declaration.node
                && *clause == kind
                && *position == contract.position
                && contract.location.path.is_empty()
        );
        if !matches!(value.stage, Stage::Evaluate)
            || !matches!(value.category, Category::Violation)
            || value.truth != Some(false)
            || value.refusal.is_some()
            || value.internal_fault.is_some()
            || contract.name.is_empty()
            || declaration.package.is_empty()
            || declaration.node.is_empty()
            || !matches!(
                contract.kind,
                OperationClause::Requires | OperationClause::Ensures
            )
            || contract.member != expected_member
            || !origin_matches
            || !matches!(
                value.outcome,
                Some(Outcome::Completed {
                    value: OutcomeValue::Boolean { value: false }
                })
            )
        {
            return Err(invalid(
                "disposition.operation_contract",
                "operation contract violation needs a named false evaluation",
            ));
        }
        let _source_identity = (&contract.artifact, &contract.span);
    }
    match (&value.stage, &value.category) {
        (_, Category::Pending | Category::Indeterminate) => {
            return Err(invalid(
                "disposition.category",
                "pending and indeterminate are temporal rows only",
            ));
        }
        (Stage::Compile | Stage::Select | Stage::Admit, Category::InternalFailure) => {
            if value.internal_fault.is_none()
                || value.refusal.is_some()
                || value.outcome.is_some()
                || value.truth.is_some()
            {
                return Err(invalid(
                    "disposition.internal_fault",
                    "internal failure needs only its typed fault",
                ));
            }
        }
        (Stage::Compile | Stage::Select | Stage::Admit, _) => {
            let refusal = match value.refusal.as_ref() {
                Some(refusal)
                    if value.internal_fault.is_none()
                        && value.outcome.is_none()
                        && value.truth.is_none() =>
                {
                    refusal
                }
                _ => {
                    return Err(invalid(
                        "disposition.refusal",
                        "pre-evaluation result needs one refusal record",
                    ));
                }
            };
            if matches!(value.stage, Stage::Select) {
                if refusal.cause.is_none() {
                    return Err(invalid(
                        "disposition.refusal.cause",
                        "selection refusal needs its cause",
                    ));
                }
                if refusal.fields.is_none() {
                    return Err(invalid(
                        "disposition.refusal.fields",
                        "selection refusal needs its fields",
                    ));
                }
                let valid = matches!(
                    (refusal.code.as_str(), refusal.cause.as_deref()),
                    ("missing_declaration", Some("missing-name"))
                        | ("ill_typed", Some("type-mismatch"))
                ) && refusal
                    .fields
                    .as_ref()
                    .is_some_and(|fields| fields.len() == 1 && fields.contains_key("name"));
                if !valid {
                    return Err(invalid(
                        "disposition.refusal.fields",
                        "selection refusal needs its catalog name field",
                    ));
                }
            }
            if matches!(value.stage, Stage::Compile) {
                validate_compile_limit(refusal)?;
            }
            if catalog_category(&refusal.code) != Some(value.category.as_str()) {
                return Err(invalid(
                    "disposition.category",
                    "category disagrees with refusal catalog code",
                ));
            }
            if refusal.frame_witness.is_some() {
                return Err(invalid(
                    "disposition.refusal.frame_witness",
                    "only an evaluated Frame violation has a frame witness",
                ));
            }
        }
        (Stage::Evaluate, Category::InternalFailure) => {
            if value.internal_fault.is_none()
                || value.refusal.is_some()
                || value.outcome.is_some()
                || value.truth.is_some()
            {
                return Err(invalid(
                    "disposition.internal_fault",
                    "evaluate internal failure needs only its typed fault",
                ));
            }
        }
        (Stage::Evaluate, Category::Success | Category::Violation) => {
            if value.truth.is_none() {
                return Err(invalid(
                    "disposition.truth",
                    "verdict needs its Boolean truth",
                ));
            }
            let completed = match &value.outcome {
                Some(Outcome::Completed {
                    value: OutcomeValue::Boolean { value },
                }) => Some(*value),
                _ => None,
            };
            let undefined = matches!(value.outcome.as_ref(), Some(Outcome::Undefined { .. }))
                && matches!(value.category, Category::Violation)
                && value.truth == Some(false);
            let frame_refusal = value.refusal.as_ref().filter(|_| {
                matches!(value.category, Category::Violation) && value.outcome.is_none()
            });
            let is_frame = frame_refusal.is_some();
            if let Some(refusal) = frame_refusal {
                let witness = match refusal.frame_witness.as_ref() {
                    Some(witness)
                        if refusal.code == "frame_violation"
                            && refusal.cause.as_deref() == Some("unauthorized-change")
                            && refusal.fields.is_none()
                            && refusal.locus.is_none() =>
                    {
                        witness
                    }
                    _ => {
                        return Err(invalid(
                            "disposition.refusal.frame_witness",
                            "Frame violation needs its complete catalog witness",
                        ));
                    }
                };
                if witness.code != refusal.code
                    || witness.cause != refusal.cause.as_deref().unwrap()
                {
                    return Err(invalid(
                        "disposition.refusal.frame_witness",
                        "frame witness code and cause disagree with refusal",
                    ));
                }
                witness.typed()?;
            }
            if value.internal_fault.is_some()
                || (!is_frame && value.refusal.is_some())
                || (!is_frame && !undefined && (completed.is_none() || completed != value.truth))
                || (matches!(value.category, Category::Success) && completed != Some(true))
                || (matches!(value.category, Category::Violation)
                    && !is_frame
                    && !undefined
                    && completed != Some(false))
                || (is_frame && value.truth != Some(false))
            {
                return Err(invalid(
                    "disposition.outcome",
                    "verdict needs its Boolean completion, undefined violation or frame record",
                ));
            }
        }
        (Stage::Evaluate, Category::Undefined) => {
            if !matches!(value.outcome.as_ref(), Some(Outcome::Undefined { .. }))
                || value.internal_fault.is_some()
                || value.refusal.is_some()
                || value.truth.is_some()
            {
                return Err(invalid(
                    "disposition.outcome",
                    "undefined needs its FR-100 reason",
                ));
            }
        }
        (Stage::Evaluate, Category::Refusal | Category::Unsupported) => {
            // FR-645: a trace refusal at `evaluate` is the record itself, with
            // its reason in `fields`.
            let trace_refusal = value.outcome.is_none()
                && value.internal_fault.is_none()
                && value.truth.is_none()
                && value.refusal.as_ref().is_some_and(|refusal| {
                    refusal.code == "invalid_runtime_input"
                        && refusal.cause.as_deref() == Some("invalid-value")
                        && refusal
                            .message
                            .as_deref()
                            .is_some_and(|message| !message.is_empty())
                        && refusal
                            .fields
                            .as_ref()
                            .and_then(|fields| fields.get("reason"))
                            .and_then(FieldValue::text)
                            .is_some_and(|reason| {
                                super::clause::TRACE_REFUSAL_REASONS.contains(&reason)
                            })
                });
            if trace_refusal {
                return Ok(());
            }
            let outcome = match value.outcome.as_ref() {
                Some(outcome @ Outcome::Refused { .. })
                    if value.internal_fault.is_none()
                        && value.refusal.is_none()
                        && value.truth.is_none() =>
                {
                    outcome
                }
                _ => {
                    return Err(invalid(
                        "disposition.outcome",
                        "refusal needs its FR-100 record",
                    ));
                }
            };
            validate_refused_outcome(outcome)?;
            if let Outcome::Refused { code, .. } = outcome {
                if catalog_category(code) != Some(value.category.as_str()) {
                    return Err(invalid(
                        "disposition.category",
                        "category disagrees with outcome catalog code",
                    ));
                }
            }
        }
        (Stage::Evaluate, Category::Incomplete) => {
            if !matches!(
                value.outcome.as_ref(),
                Some(
                    Outcome::Incomplete { .. }
                        | Outcome::Refused { .. }
                        | Outcome::FamilyIncomplete { .. }
                )
            ) || value.internal_fault.is_some()
                || value.refusal.is_some()
                || value.truth.is_some()
            {
                return Err(invalid(
                    "disposition.outcome",
                    "incomplete needs its FR-100 outcome",
                ));
            }
            if let Some(outcome) = value.outcome.as_ref() {
                match outcome {
                    Outcome::Refused { code, .. } => {
                        validate_refused_outcome(outcome)?;
                        if catalog_category(code) != Some(value.category.as_str()) {
                            return Err(invalid(
                                "disposition.category",
                                "category disagrees with outcome catalog code",
                            ));
                        }
                    }
                    Outcome::FamilyIncomplete { code, .. } => {
                        if catalog_category(code) != Some(value.category.as_str()) {
                            return Err(invalid(
                                "disposition.category",
                                "category disagrees with outcome catalog code",
                            ));
                        }
                    }
                    Outcome::Incomplete { .. } => {}
                    _ => {
                        return Err(invalid(
                            "disposition.outcome",
                            "incomplete needs its FR-100 outcome",
                        ));
                    }
                }
            }
        }
        (Stage::Evaluate, Category::Inconclusive) => {
            return Err(invalid(
                "disposition.category",
                "clause run has no inconclusive category",
            ));
        }
    }
    Ok(())
}

fn validate_refusal_locus(value: &RefusalLocus) -> Result<(), NativeRunReadError> {
    let invalid = || NativeRunReadError::Invalid {
        member: "disposition.refusal.locus",
        reason: "a closed refusal locus with an RFC 6901 pointer",
    };
    let valid_identity = |identity: &SourceRef| {
        !identity.authority.trim().is_empty() && !identity.identity.trim().is_empty()
    };
    match value {
        RefusalLocus::Artifact { identity, pointer } => {
            if !valid_identity(identity)
                || pointer
                    .parse::<fsl_foundation::diagnostic::JsonPointer>()
                    .is_err()
            {
                return Err(invalid());
            }
        }
        RefusalLocus::Input {
            operand: _,
            member,
            pointer,
        } => {
            if member.is_none()
                || pointer.is_none()
                || pointer
                    .as_ref()
                    .and_then(Option::as_ref)
                    .is_some_and(|pointer| {
                        pointer
                            .parse::<fsl_foundation::diagnostic::JsonPointer>()
                            .is_err()
                    })
            {
                return Err(invalid());
            }
        }
        RefusalLocus::Document {
            document,
            path,
            pointer,
            object,
            member,
        } => {
            if document.is_none() || path.is_none() || object.is_none() || member.is_none() {
                return Err(invalid());
            }
            if document
                .as_ref()
                .and_then(Option::as_ref)
                .is_some_and(|identity| !valid_identity(identity))
                || pointer
                    .parse::<fsl_foundation::diagnostic::JsonPointer>()
                    .is_err()
            {
                return Err(invalid());
            }
        }
        RefusalLocus::Region { source, .. } => {
            if !valid_identity(source) {
                return Err(invalid());
            }
        }
        RefusalLocus::Located(Located::Native { span, .. }) => {
            if [
                span.start.line,
                span.start.column,
                span.end.line,
                span.end.column,
            ]
            .contains(&0)
            {
                return Err(invalid());
            }
        }
        RefusalLocus::Located(Located::Imported { .. }) | RefusalLocus::Occurrence { .. } => {}
    }
    Ok(())
}

#[cfg(test)]
mod refusal_locus_tests {
    use super::{read_native_run_result, NativeRunResult, RefusalLocus};
    use crate::outcome::{DocumentObjectLocus, OutcomeLocus};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn clause_document(locus: Value) -> Value {
        json!({
            "format": "native-run-result/2",
            "basis": "unavailable",
            "usage": {
                "admission": {"document_bytes": 0, "objects": 0, "values": 0},
                "evaluation_admissions": 0,
                "evaluation_consumed": []
            },
            "axes": {
                "activation": "unavailable",
                "execution": null,
                "truth": null,
                "settlement": "unavailable"
            },
            "disposition": {
                "stage": "admit",
                "category": "refusal",
                "refusal": {
                    "code": "invalid_runtime_input",
                    "cause": "missing-member",
                    "fields": {"member": "version"},
                    "locus": locus
                }
            }
        })
    }

    fn diagnostic_document(locus: Value) -> Value {
        json!({"format":"filament-outcome/1","diagnostics":[{
            "code":"unsupported_projection","cause":"unbounded-extent","details":null,
            "locus":locus,"message":"operation move parameter n: Integer"}]})
    }

    fn imported_locus() -> Value {
        json!({"kind":"located","file":"Invoice.model","sourceIdentity":"ix://example/Invoice:Model_V1",
            "span":{"start":{"line":17,"column":9},"end":{"line":21,"column":14}}})
    }

    #[test]
    #[trace("TC-3081", "FR-267-AC-33")]
    fn imported_loci_and_native_controls_preserve_distinct_wire_forms() {
        use super::{read_outcome_diagnostics, Located, NativeRunLimits};
        for identity in [
            "ix://example/Invoice:Model_V1",
            "ix://example/invoice:model_v1",
        ] {
            let locus = OutcomeLocus::ImportedLocated {
                file: "Invoice.model".to_owned(),
                source_identity: identity.to_owned(),
                span: serde_json::from_value(imported_locus()["span"].clone()).unwrap(),
            };
            let wire = serde_json::to_value(&locus).unwrap();
            assert_eq!(wire["sourceIdentity"], identity);
            assert!(wire["span"]["start"].get("byte").is_none());
            assert!(wire["span"]["end"].get("byte").is_none());
            let NativeRunResult::Clause(record) = read_native_run_result(
                &serde_json::to_vec(&clause_document(wire.clone())).unwrap(),
            )
            .unwrap() else {
                panic!("a clause record")
            };
            assert!(
                matches!(record.refusal_locus(),Some(RefusalLocus::Located(Located::Imported{file,source_identity,span})) if file=="Invoice.model" && source_identity==identity && span.start.line.get()==17 && span.end.line.get()==21 && span.end.column.get()==14)
            );
            let decoded = read_outcome_diagnostics(
                &serde_json::to_vec(&diagnostic_document(wire)).unwrap(),
                NativeRunLimits::UNBOUNDED,
            )
            .unwrap();
            assert!(
                matches!(decoded[0].locus(),Some(RefusalLocus::Located(Located::Imported{source_identity,..})) if source_identity==identity)
            );
        }
        let native = OutcomeLocus::Located {
            file: "unit.native".to_owned(),
            span: fsl_foundation::LocatedSpan {
                start: fsl_foundation::Position {
                    byte: 14,
                    line: 2,
                    column: 3,
                },
                end: fsl_foundation::Position {
                    byte: 18,
                    line: 2,
                    column: 7,
                },
            },
        };
        let wire = serde_json::to_value(native).unwrap();
        assert!(wire.get("sourceIdentity").is_none());
        let NativeRunResult::Clause(record) =
            read_native_run_result(&serde_json::to_vec(&clause_document(wire.clone())).unwrap())
                .unwrap()
        else {
            panic!("a clause record")
        };
        assert!(
            matches!(record.refusal_locus(),Some(RefusalLocus::Located(Located::Native{span,..})) if span.start.byte==14 && span.end.byte==18)
        );
        let decoded = read_outcome_diagnostics(
            &serde_json::to_vec(&diagnostic_document(wire)).unwrap(),
            NativeRunLimits::UNBOUNDED,
        )
        .unwrap();
        assert!(
            matches!(decoded[0].locus(),Some(RefusalLocus::Located(Located::Native{span,..})) if span.start.byte==14)
        );
    }

    #[test]
    #[trace("TC-3081", "FR-267-AC-34")]
    fn imported_loci_refuse_mixed_missing_and_malformed_members() {
        use super::{read_outcome_diagnostics, NativeRunLimits};
        let original = imported_locus();
        let mut mutations = Vec::new();
        for member in ["sourceIdentity", "file", "span"] {
            let mut bad = original.clone();
            bad.as_object_mut().unwrap().remove(member);
            mutations.push(bad);
        }
        for identity in [
            Value::Null,
            json!("urn:example:Invoice"),
            json!("ix://example/Invoice%20Model"),
            json!("ix://example/Invóice"),
        ] {
            let mut bad = original.clone();
            bad["sourceIdentity"] = identity;
            mutations.push(bad);
        }
        for (start, end) in [
            (json!(0), None),
            (json!(0), Some(json!(0))),
            (Value::Null, Some(Value::Null)),
        ] {
            let mut bad = original.clone();
            bad["span"]["start"]["byte"] = start;
            if let Some(end) = end {
                bad["span"]["end"]["byte"] = end;
            }
            mutations.push(bad);
        }
        let mut bad = original.clone();
        bad["source"] = json!({"authority":"program","identity":"unit"});
        mutations.push(bad);
        let mut bad = original.clone();
        bad["extra"] = json!(true);
        mutations.push(bad);
        let mut bad = original.clone();
        bad["span"]["start"]["line"] = json!(0);
        mutations.push(bad);
        for bad in mutations {
            assert!(
                read_native_run_result(&serde_json::to_vec(&clause_document(bad.clone())).unwrap())
                    .is_err(),
                "{bad}"
            );
            assert!(
                read_outcome_diagnostics(
                    &serde_json::to_vec(&diagnostic_document(bad.clone())).unwrap(),
                    NativeRunLimits::UNBOUNDED
                )
                .is_err(),
                "{bad}"
            );
        }
    }

    #[test]
    #[trace("TC-1746", "FR-663-AC-4", "FR-267-AC-34")]
    fn imported_command_details_are_closed_without_native_labels_or_bytes() {
        let locus = imported_locus();
        let details = json!({"path":locus["file"],"sourceIdentity":locus["sourceIdentity"],"span":locus["span"]});
        let document = |details| json!({"format":"native-run-result/2","stage":"check","code":"unsupported_projection","cause":"unbounded-extent","message":"parameter n: Integer","basis":"unavailable","details":details});
        let NativeRunResult::CommandError(record) =
            read_native_run_result(&serde_json::to_vec(&document(details.clone())).unwrap())
                .unwrap()
        else {
            panic!("command error")
        };
        assert!(matches!(
            record.details().get("sourceIdentity").unwrap().node(),
            filament_canonical::Node::String("ix://example/Invoice:Model_V1")
        ));
        let mut mutations = Vec::new();
        for member in ["path", "span", "sourceIdentity"] {
            let mut bad = details.clone();
            bad.as_object_mut().unwrap().remove(member);
            mutations.push(bad);
        }
        let mut bad = details.clone();
        bad["source"] = json!({"authority":"program","identity":"unit"});
        mutations.push(bad);
        let mut bad = details.clone();
        bad["span"]["start"]["byte"] = json!(0);
        bad["span"]["end"]["byte"] = json!(0);
        mutations.push(bad);
        let mut bad = details.clone();
        bad["sourceIdentity"] = Value::Null;
        mutations.push(bad);
        for bad in mutations {
            assert!(
                read_native_run_result(&serde_json::to_vec(&document(bad.clone())).unwrap())
                    .is_err(),
                "{bad}"
            );
        }
    }

    #[test]
    #[trace("TC-3081", "FR-267-AC-33", "FR-267-AC-34")]
    fn outcome_diagnostic_reader_limits_its_claim_and_rejects_invalid_diagnostics() {
        use super::{read_outcome_diagnostics, NativeRunLimits};
        let mut document = diagnostic_document(imported_locus());
        document["result"] = json!("this payload is deliberately outside the diagnostic-only seam");
        let bytes = serde_json::to_vec(&document).unwrap();
        assert_eq!(
            read_outcome_diagnostics(&bytes, NativeRunLimits::UNBOUNDED)
                .unwrap()
                .len(),
            1
        );
        for limits in [
            NativeRunLimits {
                max_input_bytes: 0,
                ..NativeRunLimits::UNBOUNDED
            },
            NativeRunLimits {
                max_working_bytes: 0,
                ..NativeRunLimits::UNBOUNDED
            },
        ] {
            assert!(read_outcome_diagnostics(&bytes, limits).is_err());
        }
        let mut bad = document.clone();
        bad["diagnostics"][0]["unknown"] = json!(true);
        assert!(read_outcome_diagnostics(
            &serde_json::to_vec(&bad).unwrap(),
            NativeRunLimits::UNBOUNDED
        )
        .is_err());
        let mut bad = document;
        bad["format"] = json!("native-run-result/2");
        assert!(read_outcome_diagnostics(
            &serde_json::to_vec(&bad).unwrap(),
            NativeRunLimits::UNBOUNDED
        )
        .is_err());
    }

    #[trace("TC-3081", "FR-267-AC-25", "FR-267-AC-26")]
    #[test]
    fn native_result_reader_accepts_document_locus_and_rejects_missing_nullable_members() {
        let locus = OutcomeLocus::Document {
            document: None,
            path: Some("request.json".to_owned()),
            pointer: "/model/version".to_owned(),
            object: Some(DocumentObjectLocus {
                population: "orders".to_owned(),
                key: "42".to_owned(),
            }),
            member: Some("version".to_owned()),
        };
        let document = clause_document(serde_json::to_value(locus).expect("locus serializes"));
        let bytes = serde_json::to_vec(&document).expect("document serializes");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).expect("reads") else {
            panic!("expected a clause-run record");
        };
        assert!(matches!(
            record.refusal_locus(),
            Some(RefusalLocus::Document {
                document: Some(None),
                path: Some(Some(path)),
                pointer,
                member: Some(Some(member)),
                ..
            }) if path == "request.json" && pointer == "/model/version" && member == "version"
        ));

        let mut malformed = document;
        malformed["disposition"]["refusal"]["locus"]
            .as_object_mut()
            .expect("locus object")
            .remove("member");
        let bytes = serde_json::to_vec(&malformed).expect("document serializes");
        assert!(read_native_run_result(&bytes).is_err());
    }

    #[trace("TC-3081", "FR-267-AC-26")]
    #[test]
    fn native_result_reader_accepts_artifact_identity_and_rejects_digest_shape() {
        let artifact = json!({
            "kind": "artifact",
            "identity": {"authority": "test", "identity": "parent"},
            "pointer": "/declarations/0"
        });
        let bytes = serde_json::to_vec(&clause_document(artifact)).expect("document serializes");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).expect("reads") else {
            panic!("expected a clause-run record");
        };
        assert!(matches!(
            record.refusal_locus(),
            Some(RefusalLocus::Artifact { .. })
        ));

        let legacy = json!({
            "kind": "artifact",
            "domain": "agent-ix",
            "digest": "00",
            "pointer": "/declarations/0"
        });
        let bytes = serde_json::to_vec(&clause_document(legacy)).expect("document serializes");
        assert!(read_native_run_result(&bytes).is_err());
    }

    /// FR-267-AC-29 (TC-3081): input-locus nullable members are required,
    /// pointers are RFC 6901, and the strict reader round-trips both forms.
    #[trace("TC-3081", "FR-267-AC-29")]
    #[test]
    fn native_result_reader_round_trips_input_locus_and_rejects_bad_shapes() {
        let selection = json!({
            "kind": "input",
            "member": "selection.json",
            "operand": "handoff",
            "pointer": null
        });
        let bytes =
            serde_json::to_vec(&clause_document(selection.clone())).expect("document serializes");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).expect("reads") else {
            panic!("expected a clause-run record");
        };
        assert!(matches!(
            record.refusal_locus(),
            Some(RefusalLocus::Input {
                operand,
                member: Some(Some(member)),
                pointer: Some(None),
            }) if operand == "handoff" && member == "selection.json"
        ));

        let absent_member = json!({
            "kind": "input", "member": null, "operand": "handoff", "pointer": null
        });
        let bytes = serde_json::to_vec(&clause_document(absent_member.clone()))
            .expect("document serializes");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).expect("reads") else {
            panic!("expected a clause-run record");
        };
        assert!(matches!(
            record.refusal_locus(),
            Some(RefusalLocus::Input {
                operand,
                member: Some(None),
                pointer: Some(None),
            }) if operand == "handoff"
        ));

        let mut missing_member = selection.clone();
        missing_member.as_object_mut().unwrap().remove("member");
        let mut missing_pointer = selection.clone();
        missing_pointer.as_object_mut().unwrap().remove("pointer");
        let mut null_operand = selection.clone();
        null_operand["operand"] = Value::Null;
        let mut extra_identity = selection.clone();
        extra_identity["identity"] = json!({"authority":"a","identity":"b"});
        let mut invalid_pointer = selection.clone();
        invalid_pointer["pointer"] = json!("selection");
        let mut unknown_kind = selection.clone();
        unknown_kind["kind"] = json!("file");
        for malformed_locus in [
            missing_member,
            missing_pointer,
            null_operand,
            extra_identity,
            invalid_pointer,
            unknown_kind,
        ] {
            let document = clause_document(malformed_locus);
            let bytes = serde_json::to_vec(&document).expect("document serializes");
            assert!(matches!(
                read_native_run_result(&bytes),
                Err(error) if error.to_string().contains("disposition.refusal.locus")
            ));
        }
    }
}

/// Whether `details` holds the `message`, `source`, `span` and `upstream`
/// members a run's edition diagnostic carries beside `phase`, `code` and
/// `path`.
#[implements("FR-267-AC-37")]
fn is_edition_literal_diagnostic(details: &NodeRef<'_>) -> bool {
    let is_string =
        |node: Option<NodeRef<'_>>| node.is_some_and(|node| matches!(node.node(), Node::String(_)));
    let is_closed_object = |node: &NodeRef<'_>, len: usize| matches!(node.node(), Node::Object(members) if members.len() == len);
    let is_position = |node: Option<NodeRef<'_>>| {
        node.is_some_and(|position| {
            is_closed_object(&position, 3)
                && ["byte", "line", "column"].into_iter().all(|name| {
                    matches!(
                        position.get(name).map(|node| node.node()),
                        Some(Node::Number(number)) if number.text().parse::<u64>().is_ok()
                    )
                })
        })
    };
    is_string(details.get("message"))
        && details.get("source").is_some_and(|source| {
            is_closed_object(&source, 2)
                && is_string(source.get("authority"))
                && is_string(source.get("identity"))
        })
        && details.get("span").is_some_and(|span| {
            is_closed_object(&span, 2)
                && is_position(span.get("start"))
                && is_position(span.get("end"))
        })
        && details
            .get("upstream")
            .is_some_and(|upstream| matches!(upstream.node(), Node::Null))
}

/// FR-100's command refusal table fixes these rows' cause and detail shapes.
#[implements("FR-267-AC-35")]
#[implements("FR-267-AC-37")]
#[ix_trace_rs::string_edge]
fn validate_command_details(
    document: &CommandErrorRead,
    details: NodeRef<'_>,
    code: Code,
    budget: &mut WorkingBudget,
) -> Result<(), NativeRunReadError> {
    let invalid = |member, reason| NativeRunReadError::Invalid { member, reason };
    if code == Code::UnsupportedProjection
        && document.stage == "check"
        && document.cause.as_deref() == Some("unbounded-extent")
    {
        if matches!(details.node(), Node::Null) {
            return Ok(());
        }
        // The shallow envelope splices details out. Validate the original
        // retained arena member, rather than its empty placeholder.
        let encoded = budget
            .canonical(&details)
            .map_err(|_| budget.copy_failure("details", "cannot copy imported-source details"))?;
        budget.charge(u64::try_from(encoded.len()).unwrap_or(u64::MAX))?;
        let _: ImportedCommandDetails = serde_json::from_slice(&encoded).map_err(|_| {
            invalid(
                "details",
                "closed imported-source details without bytes or native labels",
            )
        })?;
        return Ok(());
    }
    let Node::Object(members) = details.node() else {
        return Err(invalid("details", "expected an object"));
    };
    let len = members.len();
    let string = |name| match details.get(name).map(|node| node.node()) {
        Some(Node::String(value)) => Some(value),
        _ => None,
    };
    let unsigned = |name| match details.get(name).map(|node| node.node()) {
        Some(Node::Number(value)) => value.text().parse::<u64>().ok(),
        _ => None,
    };
    match code {
        Code::UnknownEdition => {
            if document.stage != "profile"
                || document.cause.as_deref() != Some("unsupported-selection")
            {
                return Err(invalid(
                    "cause",
                    "unknown_edition is unsupported-selection at profile",
                ));
            }
            // Two closed forms: a replay recompile writes `phase`, `code` and
            // `path`; a run writes the whole diagnostic at the edition literal.
            if !(len == 3 || (len == 7 && is_edition_literal_diagnostic(&details)))
                || string("phase") != Some("profile")
                || string("code") != Some("unknown_edition")
                || string("path").is_none()
            {
                return Err(invalid(
                    "details",
                    "unknown_edition needs its profile diagnostic",
                ));
            }
        }
        Code::MissingDeclaration if document.stage == "call" => {
            if document.cause.is_some() {
                return Err(invalid("cause", "call selection refusal has no cause"));
            }
            let function = len == 1 && string("function").is_some();
            let claim = details.get("claim").is_some_and(|claim| {
                let Node::Object(claim_members) = claim.node() else {
                    return false;
                };
                let occurrence_is_valid = claim.get("occurrence").is_some_and(|occurrence| {
                    let Node::Object(members) = occurrence.node() else {
                        return false;
                    };
                    members.len() == 2
                        && occurrence.get("role").is_some_and(
                            |role| matches!(role.node(), Node::String(value) if !value.is_empty()),
                        )
                        && matches!(
                            occurrence.get("ordinal").map(|node| node.node()),
                            Some(Node::Number(number)) if number.text().parse::<u64>().is_ok()
                        )
                });
                claim_members.len() == 2
                    && claim.get("node").is_some_and(is_node_key_wire)
                    && occurrence_is_valid
            });
            if !function && !(len == 1 && claim) {
                return Err(invalid(
                    "details",
                    "call selection needs function or a closed claim",
                ));
            }
        }
        Code::UnsupportedConstruct if document.stage == "call" => {
            if document.cause.is_some() {
                return Err(invalid("cause", "call unsupported construct has no cause"));
            }
            let valid = (len == 1 && string("function").is_some())
                || (len == 1 && unsigned("position").is_some())
                || len == 0;
            if !valid {
                return Err(invalid(
                    "details",
                    "call unsupported construct needs function, position, or empty details",
                ));
            }
        }
        Code::InvalidRuntimeInput if document.stage == "call" => {
            let parameter = string("parameter");
            let position = unsigned("position");
            let argument_causes = [
                "invalid-value",
                "wrong-value-kind",
                "missing-member",
                "unknown-member",
                "duplicate-member",
                "wrong-role-mapping",
            ];
            let has_argument_details = {
                let constraint = string("constraint");
                let keyword = string("keyword");
                let bound = string("bound");
                position.is_some()
                    && string("path").is_some()
                    && ((len == 2 && constraint.is_none() && keyword.is_none() && bound.is_none())
                        || (len == 5
                            && constraint.is_some()
                            && matches!(keyword, Some("min" | "max"))
                            && bound.is_some()))
            };
            let cause = document.cause.as_deref();
            let source_not_supplied =
                cause == Some("missing-member") && len == 1 && string("field") == Some("sources");
            let object_environment = cause == Some("wrong-value-kind")
                && len == 2
                && string("object").is_some()
                && string("field").is_some();
            let argument =
                cause.is_some_and(|cause| argument_causes.contains(&cause)) && has_argument_details;
            let legacy_argument =
                cause.is_none() && len == 1 && (parameter.is_some() ^ position.is_some());
            if !(source_not_supplied || object_environment || argument || legacy_argument) {
                return Err(invalid(
                    "details",
                    "call refusal details do not match their cause",
                ));
            }
        }
        Code::ForeignReference if document.stage == "call" => {
            let Some(cause) = document.cause.as_deref() else {
                return Err(invalid("cause", "foreign_reference needs its cause"));
            };
            let position = unsigned("position");
            let valid_string = |name| string(name).is_some();
            let valid_key = |name| {
                let Some(node) = details.get(name) else {
                    return false;
                };
                let Node::Object(members) = node.node() else {
                    return false;
                };
                members.len() == 2
                    && matches!(
                        node.get("package").map(|value| value.node()),
                        Some(Node::String(_))
                    )
                    && matches!(
                        node.get("node").map(|value| value.node()),
                        Some(Node::String(_))
                    )
            };
            let valid_selection = || {
                let Some(node) = details.get("expected") else {
                    return false;
                };
                let Node::Object(members) = node.node() else {
                    return false;
                };
                members.len() == 1
                    && matches!(
                        node.get("identity").map(|value| value.node()),
                        Some(Node::String(_))
                    )
            };
            match cause {
                "foreign-model-selection" => {
                    let document_offer = valid_string("model_identity");
                    let population_offer = valid_key("population");
                    if len != 3
                        || position.is_none()
                        || document_offer == population_offer
                        || !valid_selection()
                    {
                        return Err(invalid(
                            "details",
                            "foreign-model-selection needs one offered selection and expected model",
                        ));
                    }
                }
                "foreign-type" => {
                    if len != 4
                        || position.is_none()
                        || !valid_string("member")
                        || !valid_key("type")
                    {
                        return Err(invalid(
                            "details",
                            "foreign-type needs position, member and type",
                        ));
                    }
                }
                "foreign-universe" => {
                    if len != 3
                        || position.is_none()
                        || !valid_string("required")
                        || !valid_string("supplied")
                    {
                        return Err(invalid(
                            "details",
                            "foreign-universe needs position, required and supplied",
                        ));
                    }
                }
                _ => return Err(invalid("cause", "unknown foreign_reference cause")),
            }
        }
        Code::RuntimeInvariant if document.stage == "call" => {
            if document.cause.as_deref() != Some("established-invariant-broken") {
                return Err(invalid(
                    "cause",
                    "runtime_invariant needs its catalog cause",
                ));
            }
            if len != 2 || string("stage").is_none() || string("invariant").is_none() {
                return Err(invalid(
                    "details",
                    "runtime_invariant needs stage and invariant",
                ));
            }
        }
        Code::InvalidRequest if document.stage == "request" && document.cause.is_some() => {
            return Err(invalid("cause", "invalid-request has no cause"));
        }
        _ => {}
    }
    Ok(())
}

/// FR-331's claim locus carries a structural NodeKey wire value.
#[implements("FR-267-AC-35")]
fn is_node_key_wire(root: NodeRef<'_>) -> bool {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        let Node::Object(members) = node.node() else {
            return false;
        };
        if members.len() != 3
            || !node.get("package").is_some_and(
                |package| matches!(package.node(), Node::String(value) if !value.is_empty()),
            )
            || !matches!(
                node.get("ordinal").map(|ordinal| ordinal.node()),
                Some(Node::Number(number)) if number.text().parse::<u64>().is_ok()
            )
        {
            return false;
        }
        let Some(path) = node.get("path") else {
            return false;
        };
        let Node::Array(segments) = path.node() else {
            return false;
        };
        let mut found_segment = false;
        for segment in segments {
            found_segment = true;
            match segment.node() {
                Node::String(value) if !value.is_empty() => {}
                Node::Object(_) => pending.push(segment),
                _ => return false,
            }
        }
        if !found_segment {
            return false;
        }
    }
    true
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ImportedCommandDetails {
    #[serde(rename = "path")]
    _path: String,
    #[serde(rename = "span")]
    _span: fsl_foundation::SourceCoordinates,
    #[serde(rename = "sourceIdentity", deserialize_with = "source_identity_uri")]
    _source_identity: String,
}

/// Keep the potentially deep deciding element in the canonical arena while
/// serde reads the fixed-depth `/2` envelope. The original node is validated
/// and retained separately; the placeholder is never exposed to consumers.
struct WitnessSplice<'d> {
    document: &'d Document,
    element: RefCell<Option<NodeRef<'d>>>,
    temporal: RefCell<Option<NodeRef<'d>>>,
}

/// Keep command details in the canonical arena while serde checks the fixed
/// envelope. The retained arena, rather than the placeholder, is public.
struct DetailSplice<'d>(&'d Document);

impl Encode for DetailSplice<'_> {
    #[ix_trace_rs::string_edge]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let root = self.0.root();
        let Node::Object(members) = root.node() else {
            return root.encode_into(writer);
        };
        writer.begin_object()?;
        for (name, member) in members {
            writer.name(name)?;
            if name == "details" {
                writer.begin_object()?;
                writer.end_object()?;
            } else {
                member.encode_into(writer)?;
            }
        }
        writer.end_object()
    }
}

impl Encode for WitnessSplice<'_> {
    #[implements("FR-356-AC-14")]
    #[ix_trace_rs::string_edge]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let root = self.document.root();
        let Node::Object(members) = root.node() else {
            return root.encode_into(writer);
        };
        writer.begin_object()?;
        for (name, member) in members {
            writer.name(name)?;
            if name == "disposition" {
                if let Node::Object(disposition) = member.node() {
                    writer.begin_object()?;
                    for (name, value) in disposition {
                        writer.name(name)?;
                        if name == "temporal" {
                            self.temporal.replace(Some(value));
                            writer.begin_object()?;
                            writer.end_object()?;
                        } else {
                            value.encode_into(writer)?;
                        }
                    }
                    writer.end_object()?;
                } else {
                    member.encode_into(writer)?;
                }
            } else if name == "witness" {
                if let Node::Object(witness) = member.node() {
                    writer.begin_object()?;
                    for (name, value) in witness {
                        writer.name(name)?;
                        if name == "deciding_element" {
                            self.element.replace(Some(value));
                            writer.begin_object()?;
                            writer.name("kind")?;
                            writer.string("boolean")?;
                            writer.name("value")?;
                            writer.bool(true)?;
                            writer.end_object()?;
                        } else {
                            value.encode_into(writer)?;
                        }
                    }
                    writer.end_object()?;
                } else {
                    member.encode_into(writer)?;
                }
            } else {
                member.encode_into(writer)?;
            }
        }
        writer.end_object()
    }
}

/// The clause-run document `bytes` holds, decoded as the one declared type and
/// written again, canonically.
#[cfg(test)]
pub(crate) fn reencode_clause_document(bytes: &[u8]) -> Vec<u8> {
    let document: ClauseRunDocument =
        serde_json::from_slice(bytes).expect("the declared type reads the writer's bytes");
    let json = serde_json::to_vec(&document).expect("the declared type writes");
    let parsed = filament_canonical::read(&json, u64::MAX).expect("canonical read");
    filament_canonical::to_vec(&parsed.root(), Limits::new(u64::MAX)).expect("canonical write")
}

/// Read the exact `/2` identifier before choosing the closed clause-run or
/// command-error shape. No other format is inferred from its payload.
#[ix_trace_rs::string_edge]
pub fn read_native_run_result(bytes: &[u8]) -> Result<NativeRunResult, NativeRunReadError> {
    read_native_run_result_bounded(bytes, NativeRunLimits::UNBOUNDED)
}

/// A strictly decoded diagnostic, without admitting the surrounding outcome payload.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OutcomeDiagnosticRead {
    code: String,
    #[serde(default, deserialize_with = "present")]
    cause: Option<Option<String>>,
    #[serde(default, deserialize_with = "present")]
    locus: Option<Option<RefusalLocus>>,
    message: String,
    #[serde(default, rename = "details", deserialize_with = "present")]
    _details: Option<Option<Box<RawValue>>>,
    #[serde(default, rename = "construct", deserialize_with = "present")]
    _construct: Option<String>,
    #[serde(default, rename = "declaration", deserialize_with = "present")]
    _declaration: Option<String>,
    #[serde(default, rename = "hint", deserialize_with = "present")]
    _hint: Option<String>,
    #[serde(default, rename = "label", deserialize_with = "present")]
    _label: Option<String>,
    #[serde(default, rename = "profile", deserialize_with = "present")]
    _profile: Option<String>,
    #[serde(default, rename = "text", deserialize_with = "present")]
    _text: Option<String>,
}

impl OutcomeDiagnosticRead {
    /// The diagnostic's catalog code, as written.
    pub fn code(&self) -> &str {
        &self.code
    }
    /// The diagnostic's cause, absent when written as null.
    pub fn cause(&self) -> Option<&str> {
        self.cause.as_ref().and_then(Option::as_deref)
    }
    /// The strictly decoded locus, absent when written as null.
    pub fn locus(&self) -> Option<&RefusalLocus> {
        self.locus.as_ref().and_then(Option::as_ref)
    }
    /// The original human-readable message.
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// Read only the diagnostics of `filament-outcome/1`, under explicit input
/// and working-byte bounds. Loci use the same closed decoder as native results.
/// This does not validate or admit items, results, registry or other payloads,
/// and does not construct an admitted [`crate::OutcomeDocument`].
///
/// # Errors
/// Existing codec errors identify malformed format/diagnostic/locus data or
/// an exhausted reader bound. No partial diagnostic list is returned.
#[ix_trace_rs::string_edge]
pub fn read_outcome_diagnostics(
    bytes: &[u8],
    limits: NativeRunLimits,
) -> Result<Vec<OutcomeDiagnosticRead>, NativeRunReadError> {
    let mut budget = WorkingBudget::new(limits.max_working_bytes);
    let tree =
        match filament_canonical::read_with_reservation(bytes, limits.max_input_bytes, &mut budget)
        {
            Err(filament_canonical::ReadError::ReservationDenied { .. }) => {
                return Err(budget.denied());
            }
            other => other?,
        };
    let root = tree.root();
    let format = root
        .get("format")
        .and_then(|node| match node.node() {
            Node::String(value) => Some(value),
            _ => None,
        })
        .unwrap_or("<missing>");
    if format != crate::outcome::OUTCOME_FORMAT {
        return Err(NativeRunReadError::UnsupportedFormat(format.to_owned()));
    }
    let diagnostics = root.get("diagnostics").ok_or(NativeRunReadError::Invalid {
        member: "diagnostics",
        reason: "a diagnostic array is required",
    })?;
    let Node::Array(entries) = diagnostics.node() else {
        return Err(NativeRunReadError::Invalid {
            member: "diagnostics",
            reason: "a diagnostic array is required",
        });
    };
    let count = entries.len();
    budget.charge(
        u64::try_from(entries.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(
                u64::try_from(core::mem::size_of::<OutcomeDiagnosticRead>()).unwrap_or(u64::MAX),
            ),
    )?;
    let mut decoded = Vec::new();
    decoded
        .try_reserve_exact(count)
        .map_err(|_| NativeRunReadError::Allocation {
            member: "diagnostics",
            requested: count,
        })?;
    for (index, entry) in entries.enumerate() {
        let details = entry.get("details");
        if !details.is_some_and(|details| matches!(details.node(), Node::Object(_) | Node::Null)) {
            return Err(NativeRunReadError::Invalid {
                member: "diagnostics.details",
                reason: "an object or null is required",
            });
        }
        let encoded = budget
            .canonical(&entry)
            .map_err(|_| budget.copy_failure("diagnostics", "cannot copy a diagnostic"))?;
        budget.charge(u64::try_from(encoded.len()).unwrap_or(u64::MAX))?;
        let diagnostic: OutcomeDiagnosticRead =
            read_typed(&encoded).map_err(|error| match error {
                NativeRunReadError::MalformedMember { member, source } => {
                    NativeRunReadError::MalformedMember {
                        member: format!("diagnostics[{index}].{member}"),
                        source,
                    }
                }
                other => other,
            })?;
        if diagnostic.cause.is_none() || diagnostic.locus.is_none() || diagnostic._details.is_none()
        {
            return Err(NativeRunReadError::Invalid {
                member: "diagnostics",
                reason: "cause, details and locus must be present, possibly null",
            });
        }
        if let Some(locus) = diagnostic.locus() {
            validate_refusal_locus(locus).map_err(|error| match error {
                NativeRunReadError::Invalid { reason, .. } => NativeRunReadError::Invalid {
                    member: "diagnostics.locus",
                    reason,
                },
                other => other,
            })?;
        }
        decoded.push(diagnostic);
    }
    Ok(decoded)
}

/// FR-535: [`read_native_run_result`] under the caller's encoded-input and
/// working-byte bounds. An over-long input is refused before it is decoded;
/// a growth past the working bound is refused before it happens, with no
/// partial result.
#[implements("FR-267-AC-17", "FR-356-AC-14")]
#[ix_trace_rs::string_edge]
pub fn read_native_run_result_bounded(
    bytes: &[u8],
    limits: NativeRunLimits,
) -> Result<NativeRunResult, NativeRunReadError> {
    let mut budget = WorkingBudget::new(limits.max_working_bytes);
    let tree = label::open_tree(bytes, limits, &mut budget)?;
    let root = tree.root();
    let found = label::root_label(&tree);
    let format = found.as_str();
    if WireFormat::RunResult.admit(format).is_err() {
        return Err(NativeRunReadError::UnsupportedFormat(found));
    }
    // FSpec FR-352: the two record forms are told apart by which of
    // `analysis` and `disposition` is present, never by other content.
    if root.get("analysis").is_some() {
        if root.get("disposition").is_some() {
            return Err(NativeRunReadError::Invalid {
                member: "disposition",
                reason: "a protocol-analysis record carries no disposition",
            });
        }
        budget.charge(u64::try_from(bytes.len()).unwrap_or(u64::MAX))?;
        return ProtocolAnalysisRecord::read(bytes)
            .map(|record| NativeRunResult::ProtocolAnalysis(Box::new(record)));
    }
    let command_shape = root.get("stage").is_some() || root.get("details").is_some();
    if !command_shape
        && (root.get("disposition").is_some()
            || root.get("usage").is_some()
            || root.get("witness").is_some())
    {
        if root.get("disposition").is_none() {
            return Err(NativeRunReadError::Invalid {
                member: "disposition",
                reason: "clause-run document needs its disposition",
            });
        }
        let splice = WitnessSplice {
            document: &tree,
            element: RefCell::new(None),
            temporal: RefCell::new(None),
        };
        let shallow = budget
            .canonical(&splice)
            .map_err(|_| budget.copy_failure("witness", "cannot traverse witness document"))?;
        budget.charge(u64::try_from(shallow.len()).unwrap_or(u64::MAX))?;
        validate_extraction(root.get("extraction"))?;
        let document: ClauseRunDocument = read_typed(&shallow)?;
        if let Some(limits) = &document.limits {
            let value = &limits.max_candidates;
            if !value.parse::<u64>().ok().is_some_and(|count| {
                (1..=9_007_199_254_740_991).contains(&count) && count.to_string() == *value
            }) {
                return Err(NativeRunReadError::Invalid {
                    member: "limits.expansion.max_candidates",
                    reason: "a canonical positive Count string",
                });
            }
        }
        let deciding_element = splice
            .element
            .into_inner()
            .map(|node| {
                crate::result::validate_state_element(node).map_err(NativeRunReadError::Witness)?;
                budget.canonical(&node).map_err(|_| {
                    budget.copy_failure(
                        "witness.deciding_element",
                        "cannot retain canonical deciding element",
                    )
                })
            })
            .transpose()?;
        if let Some(ledger) = &document.ledger {
            let invalid = |_| NativeRunReadError::Invalid {
                member: "ledger",
                reason: "a closed filament.progress-ledger/1 document",
            };
            let bytes = serde_json::to_vec(ledger).map_err(|error| invalid(error.to_string()))?;
            super::clause::read_ledger(&bytes).map_err(|error| invalid(error.to_string()))?;
        }
        if let Some(value) = splice.temporal.into_inner() {
            let record = temporal::decode_native(value, &mut budget)?;
            let counterexample = match &record {
                TemporalRecord::Violated { counterexample, .. }
                | TemporalRecord::Undefined { counterexample, .. } => Some(counterexample),
                _ => None,
            };
            if counterexample.is_some_and(|counterexample| {
                counterexample.is_model() != document.limits.is_some()
            }) {
                return Err(NativeRunReadError::Invalid {
                    member: "disposition.temporal.counterexample.trace",
                    reason: "counterexample arm must match the model limits context",
                });
            }
            temporal::validate_temporal(
                &document.disposition,
                &record,
                &document.basis,
                document.witness.is_some(),
            )?;
            validate_limit_outcome(document.disposition.outcome.as_ref())?;
            let claim = validate_run_identity(&document)?;
            return Ok(NativeRunResult::Clause(Box::new(ClauseRunRecord(
                document,
                deciding_element,
                None,
                Some(record),
                claim,
            ))));
        }
        if document.basis.is_decisive() != document.witness.is_some() {
            return Err(NativeRunReadError::Invalid {
                member: "witness",
                reason: "presence disagrees with basis",
            });
        }
        if let Some(witness) = &document.witness {
            witness.validate_state()?;
        }
        validate_disposition(&document.disposition)?;
        validate_limit_outcome(document.disposition.outcome.as_ref())?;
        let frame_witness = document
            .disposition
            .refusal
            .as_ref()
            .and_then(|refusal| refusal.frame_witness.as_ref())
            .map(FrameWitnessRecord::typed)
            .transpose()?;
        if frame_witness.is_some()
            && (!matches!(document.basis, SettlementBasis::ClosedScope)
                || document.witness.is_some())
        {
            return Err(NativeRunReadError::Invalid {
                member: "basis",
                reason: "frame violation requires closed scope without a separating witness",
            });
        }
        if matches!(
            document.disposition.category,
            Category::Success | Category::Violation
        ) != document.disposition.truth.is_some()
        {
            return Err(NativeRunReadError::Invalid {
                member: "truth",
                reason: "presence disagrees with category",
            });
        }
        let verdict = matches!(
            document.disposition.category,
            Category::Success | Category::Violation
        );
        if (verdict
            && !matches!(
                document.basis,
                SettlementBasis::ClosedScope
                    | SettlementBasis::DecisiveWitness
                    | SettlementBasis::DecisiveCounterexample
            ))
            || (!verdict && !matches!(document.basis, SettlementBasis::Unavailable))
        {
            return Err(NativeRunReadError::Invalid {
                member: "basis",
                reason: "basis disagrees with disposition",
            });
        }
        let claim = validate_run_identity(&document)?;
        Ok(NativeRunResult::Clause(Box::new(ClauseRunRecord(
            document,
            deciding_element,
            frame_witness,
            None,
            claim,
        ))))
    } else {
        let shallow = budget.canonical(&DetailSplice(&tree)).map_err(|_| {
            budget.copy_failure("details", "cannot traverse command-error document")
        })?;
        budget.charge(u64::try_from(shallow.len()).unwrap_or(u64::MAX))?;
        let document: CommandErrorRead = read_typed(&shallow)?;
        if document.format != format {
            return Err(NativeRunReadError::UnsupportedFormat(document.format));
        }
        if !matches!(document.basis, SettlementBasis::Unavailable) {
            return Err(NativeRunReadError::Invalid {
                member: "basis",
                reason: "command errors use unavailable",
            });
        }
        let details = root.get("details").ok_or(NativeRunReadError::Invalid {
            member: "details",
            reason: "expected an object",
        })?;
        let Some(code) = Code::from_code(&document.code) else {
            return Err(NativeRunReadError::Invalid {
                member: "code",
                reason: "unknown catalog code",
            });
        };
        validate_command_details(&document, details, code, &mut budget)?;
        Ok(NativeRunResult::CommandError(Box::new(CommandErrorRecord(
            document, tree,
        ))))
    }
}

#[cfg(test)]
mod family_incomplete_call_wire_tests {
    use super::{
        read_native_run_result, write_clause_run_result, NativeRunOutcome, NativeRunResult,
    };
    use crate::proof_result::SettlementBasis;
    use crate::spine::{
        CallIncomplete, CallOutcome, CallRefusal, ClauseDisposition, ClauseRunReport,
        ClauseRunUsage,
    };
    use filament_exact::{ChargePoint, Incomplete, LimitKind};
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_foundation::semantic_incomplete::SemanticIncomplete;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    fn report(disposition: ClauseDisposition) -> ClauseRunReport {
        ClauseRunReport {
            binding: None,
            disposition,
            usage: ClauseRunUsage::default(),
            basis: SettlementBasis::Unavailable,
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
        }
    }

    #[test]
    #[trace("FR-644-AC-7")]
    fn public_disposition_changes_include_refusal_fields_and_ignore_usage() {
        use crate::spine::IdentityEncodingRefusal as EncodingRefusal;
        use crate::spine::TemporalTraceRefusal;
        use fsl_foundation::diagnostic::LimitExceeded;
        let refused = |bound, actual| {
            report(ClauseDisposition::TemporalRefusal(
                TemporalTraceRefusal::Encoding(EncodingRefusal::Limit(LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    bound,
                    actual,
                ))),
            ))
        };
        let before = refused(9, 10);
        let mut usage_only = refused(9, 10);
        usage_only.usage.trace_positions = 3;
        usage_only.usage.evaluation_admissions = 7;
        assert!(
            super::same_clause_run_disposition(&before, &usage_only, None)
                .expect("valid public reports")
        );
        let changed = refused(10, 11);
        assert!(!super::same_clause_run_disposition(&before, &changed, None)
            .expect("valid public refusal fields"));
        let before_wire: serde_json::Value = serde_json::from_slice(
            &write_clause_run_result(&before).expect("public before report"),
        )
        .expect("native JSON");
        let after_wire: serde_json::Value = serde_json::from_slice(
            &write_clause_run_result(&changed).expect("public after report"),
        )
        .expect("native JSON");
        assert_eq!(
            before_wire["disposition"]["outcome"]["fields"]["bound"],
            "9"
        );
        assert_eq!(
            after_wire["disposition"]["outcome"]["fields"]["bound"],
            "10"
        );
        assert_eq!(
            before_wire["disposition"]["category"],
            after_wire["disposition"]["category"]
        );
    }

    #[test]
    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    fn identity_encoding_refusals_keep_resource_fields_in_native_results() {
        use crate::spine::IdentityEncodingRefusal as EncodingRefusal;
        use crate::spine::TemporalTraceRefusal;
        use fsl_foundation::diagnostic::LimitExceeded;
        let cases = [
            (
                EncodingRefusal::Limit(LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    9,
                    10,
                )),
                "stage_limit_exceeded",
                "input-bytes-exceeded",
                serde_json::json!({"kind":"input-bytes-exceeded", "bound":"9", "actual":"10", "setting":"identity.input_bytes"}),
            ),
            (
                EncodingRefusal::Allocation { requested: 4096 },
                "resource_exhausted",
                "allocation-failed",
                serde_json::json!({"requested":"4096"}),
            ),
        ];
        for (error, code, cause, fields) in cases {
            let bytes = write_clause_run_result(&report(ClauseDisposition::TemporalRefusal(
                TemporalTraceRefusal::Encoding(error),
            )))
            .expect("a resource refusal writes");
            let value: serde_json::Value = serde_json::from_slice(&bytes).expect("native JSON");
            assert_eq!(value["disposition"]["outcome"]["code"], code);
            assert_eq!(value["disposition"]["outcome"]["cause"], cause);
            assert_eq!(value["disposition"]["outcome"]["fields"], fields);
            assert_eq!(value["disposition"]["outcome"]["kind"], "refused");
            assert!(value["disposition"].get("refusal").is_none());
            let read = read_native_run_result(&bytes)
                .expect("the strict native reader accepts the typed resource outcome");
            assert!(matches!(read, NativeRunResult::Clause(_)));
        }
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn call_wire_round_trip_keeps_semantic_cause_distinct_from_meter_limit() {
        let cause = SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        };
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(
            CallOutcome::FamilyIncomplete(cause),
        )))
        .expect("the call writer emits the semantic-incomplete outcome");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes)
            .expect("the strict reader accepts the call writer's semantic-incomplete row")
        else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::FamilyIncomplete {
                code: "unavailable_observation",
                cause: "missing-required-valuation",
                fields: None,
                occurrence_index: Some(2),
                value_path: None,
            })
        ));
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn family_incomplete_keeps_meter_incomplete_and_refusal_siblings_distinct() {
        let incomplete = CallOutcome::Incomplete(CallIncomplete {
            record: Incomplete {
                limit_kind: LimitKind::WorkUnits,
                limit: 1,
                consumed: 1,
                next_charge: filament_exact::Integer::from(1_u64),
                charge_point: ChargePoint::FunctionCall,
            },
            location: None,
        });
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(incomplete)))
            .expect("the meter-incomplete writer remains available");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).unwrap() else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::Incomplete {
                limit: "work_units",
                value: Some("1"),
                setting: Some("accounting.work_units"),
            })
        ));

        let refused = CallOutcome::Refused(CallRefusal::Family {
            code: CatalogCode::new("wrong_snapshot", "wrong-anchor"),
            location: None,
        });
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(refused)))
            .expect("the refusal writer remains available");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).unwrap() else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::Refused {
                code: "wrong_snapshot",
                cause: "wrong-anchor",
                fields: None,
                ..
            })
        ));
    }
}

impl Disposition {
    #[implements("FR-531-AC-69")]
    #[implements("FR-267-AC-14")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn of(
        value: &ClauseDisposition,
        counterexample: Option<&crate::ClauseRunCounterexample>,
        selection: Option<&super::ClauseRunSelection>,
        refused_at: Option<u64>,
        mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    ) -> Result<Self, NativeRunResultError> {
        let mut result = Self::new(value.stage(), Category::of(value.category()), None);
        result.truth = value.truth();
        match value.semantic() {
            ClauseDisposition::ConsumingSlot { .. } => {
                unreachable!("semantic strips slot wrappers")
            }
            ClauseDisposition::UseSource { failure, .. } => {
                let catalog = failure.catalog_code();
                result.refusal = Some(RefusalRecord::new(catalog.code(), Some(catalog.cause())));
            }
            ClauseDisposition::Compile(refusal) => {
                let mut record = RefusalRecord::new(refusal.code().as_str(), refusal.cause());
                record.locus = refusal.region().map(|region| {
                    RefusalLocus::from(crate::outcome::OutcomeLocus::from(&Locus::Region(
                        region.clone(),
                    )))
                });
                let mut source: &super::CompileRefusal = refusal.as_ref();
                while let super::CompileRefusal::Dependency { refusal, .. } = source {
                    source = refusal.as_ref();
                }
                if let Some(fields) = source.fields() {
                    record = record.fields(fields);
                }
                if let super::CompileRefusal::Limit(limit) = source {
                    record.locus = limit
                        .locus()
                        .map(|locus| RefusalLocus::from(crate::outcome::OutcomeLocus::from(locus)));
                }
                result.refusal = Some(record);
            }
            ClauseDisposition::UnknownLanguage { language } => {
                result.refusal = Some(
                    RefusalRecord::new(Code::UnknownLanguage.as_str(), None)
                        .fields(BTreeMap::from([("language", language.clone())])),
                );
            }
            ClauseDisposition::ExtractionClauseCount { actual } => {
                result.refusal = Some(
                    RefusalRecord::new(Code::ExtractionClauseCount.as_str(), None)
                        .fields(BTreeMap::from([("actual", actual.to_string())])),
                );
            }
            ClauseDisposition::MissingName { name } => {
                result.refusal = Some(
                    RefusalRecord::new(Code::MissingDeclaration.as_str(), Some("missing-name"))
                        .fields(BTreeMap::from([("name", name.clone())])),
                );
            }
            ClauseDisposition::NotAPredicate {
                name,
                actual,
                result_type_locus,
            } => {
                let mut refusal =
                    RefusalRecord::new(Code::IllTyped.as_str(), Some("type-mismatch"))
                        .fields(BTreeMap::from([("name", name.clone())]));
                refusal.message = Some(format!(
                    "function `{name}` returns `{actual}`; a claim selection needs a function whose result is `Boolean`"
                ));
                refusal.locus = result_type_locus.as_ref().map(|(file, span)| {
                    RefusalLocus::Located(Located::Native {
                        file: file.clone(),
                        span: RunSpan::from(*span),
                    })
                });
                result.refusal = Some(refusal);
            }
            ClauseDisposition::PackageAdmission(failure) => {
                let (filament_eval::CallAdmissionFailure::Refused(admission)
                | filament_eval::CallAdmissionFailure::Incomplete(admission)) = failure.as_ref();
                let record = &admission.record;
                result.refusal = Some(
                    RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                        .fields(record.fields.clone()),
                );
            }
            ClauseDisposition::Admit(failure) => match failure {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    let refusal =
                        RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                            .fields(record.fields.clone());
                    result.refusal = Some(refusal);
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                }
            },
            ClauseDisposition::SnapshotAdmission {
                failure,
                document,
                path,
            } => match failure {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    let mut refusal =
                        RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                            .fields(record.fields.clone());
                    refusal.locus =
                        crate::outcome::snapshot_admission_locus(record, document, path.as_deref())
                            .map(RefusalLocus::from);
                    result.refusal = Some(refusal);
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                }
            },
            ClauseDisposition::ArgumentRefusal(refusal) => {
                if let super::RunRefusal::Fault(fault) = refusal.as_ref() {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                    return Ok(result);
                }
                let cause = match refusal.as_ref() {
                    super::RunRefusal::SourceEnum(error) => {
                        super::RunRefusal::source_enum_cause(error)
                    }
                    super::RunRefusal::ReferenceCatalog(error) => {
                        super::run_value::catalog_error_cause(error)
                    }
                    super::RunRefusal::Reference(error) => {
                        super::run_value::reference_error_cause(error)
                    }
                    super::RunRefusal::Compile(compile) => compile.cause(),
                    super::RunRefusal::DanglingReference { .. } => {
                        Some("absent-target-in-complete-population")
                    }
                    super::RunRefusal::Fault(_) => None,
                    super::RunRefusal::SourceNotSupplied { .. } => Some("missing-member"),
                    super::RunRefusal::Argument { defect, .. } => Some(defect.cause),
                    super::RunRefusal::UnsupportedParameter { .. }
                    | super::RunRefusal::PackageProjection(_) => Some("unsupported-feature"),
                    super::RunRefusal::MissingDeclaration { .. }
                    | super::RunRefusal::RunTokenExhausted
                    | super::RunRefusal::UnsupportedResult { .. }
                    | super::RunRefusal::UnknownParameter { .. }
                    | super::RunRefusal::DuplicateArgument { .. }
                    | super::RunRefusal::UnboundParameter { .. }
                    | super::RunRefusal::WrongValueKind { .. }
                    | super::RunRefusal::Admission { .. }
                    | super::RunRefusal::UnsupportedHelper(_)
                    | super::RunRefusal::PrepareLimit(_)
                    | super::RunRefusal::RelationshipRequest { .. }
                    | super::RunRefusal::Cancelled(_) => None,
                    super::RunRefusal::Unsupported(entry) => Some(entry.catalog_code().cause()),
                    super::RunRefusal::Supplied(stop) => fsl_eval::value::supplied_stop_cause(stop),
                    super::RunRefusal::ObjectEnvironment(record) => Some(record.catalog.cause()),
                    super::RunRefusal::PopulationIncomplete { .. } => {
                        Some("insufficient-next-charge")
                    }
                    super::RunRefusal::Storage { failure, .. } => membership_failure_cause(failure),
                };
                let mut record = RefusalRecord::new(refusal.code().as_str(), cause);
                match refusal.as_ref() {
                    super::RunRefusal::SourceEnum(error) => {
                        let fields: BTreeMap<&'static str, String> = match error.as_ref() {
                            fsl_package::SourceEnumCatalogError::Native(error) => {
                                let mut fields = BTreeMap::new();
                                if let Some(denied) = error.denied() {
                                    fields.insert("kind", format!("{:?}", denied.kind));
                                    fields.insert("amount", denied.amount.to_string());
                                }
                                if let Some(bound) = error.configured_bound() {
                                    fields.insert("configured_bound", bound.to_string());
                                }
                                if let Some(locus) = error.locus() {
                                    fields.insert("locus", format!("{locus:?}"));
                                }
                                fields
                            }
                            fsl_package::SourceEnumCatalogError::UnsupportedSourceScope(scope) => {
                                BTreeMap::from([
                                    (
                                        "declaration",
                                        serde_json::to_string(scope.declaration()).expect(
                                            "admitted enum declaration metadata serializes",
                                        ),
                                    ),
                                    (
                                        "qualified_declaration",
                                        serde_json::to_string(scope.qualified_declaration())
                                            .expect("qualified enum declaration text serializes"),
                                    ),
                                ])
                            }
                            fsl_package::SourceEnumCatalogError::Allocation
                            | fsl_package::SourceEnumCatalogError::InvalidJoinedInvariant {
                                ..
                            }
                            | fsl_package::SourceEnumCatalogError::ConflictingMember { .. }
                            | fsl_package::SourceEnumCatalogError::MissingNativePermission
                            | fsl_package::SourceEnumCatalogError::MissingIdentityWitness => {
                                BTreeMap::new()
                            }
                        };
                        if !fields.is_empty() {
                            record = record.fields(fields);
                        }
                    }
                    super::RunRefusal::ReferenceCatalog(error) => {
                        if let fsl_package::ReferenceCatalogError::Denied(denial) = error.as_ref() {
                            record = record.fields(BTreeMap::from([
                                ("kind", format!("{:?}", denial.kind)),
                                ("amount", denial.amount.to_string()),
                            ]));
                        }
                    }
                    super::RunRefusal::Reference(error) => {
                        let fields = match error.as_ref() {
                            crate::reference_codec::ReferenceCodecError::Normalization {
                                cause,
                                ..
                            } => {
                                fsl_semantics::model::observation::normalization_limit_record(cause)
                                    .fields
                            }
                            crate::reference_codec::ReferenceCodecError::Native {
                                cause, ..
                            } => match cause {
                                fsl_semantics::model::observation::AdmissionFailure::Refused(
                                    admission,
                                )
                                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(
                                    admission,
                                ) => admission.fields.clone(),
                                fsl_semantics::model::observation::AdmissionFailure::Fault(_) => {
                                    BTreeMap::new()
                                }
                            },
                            crate::reference_codec::ReferenceCodecError::HelperUnavailable {
                                ..
                            }
                            | crate::reference_codec::ReferenceCodecError::IdentityCopy {
                                ..
                            }
                            | crate::reference_codec::ReferenceCodecError::Universe { .. }
                            | crate::reference_codec::ReferenceCodecError::Transition { .. }
                            | crate::reference_codec::ReferenceCodecError::Refused { .. }
                            | crate::reference_codec::ReferenceCodecError::Key { .. } => {
                                BTreeMap::new()
                            }
                        };
                        let mut fields = fields;
                        if let Some((helper, tracking)) =
                            super::run_value::reference_helper_details(error)
                        {
                            fields.insert("helper", helper.to_owned());
                            fields.insert("tracking", tracking.to_owned());
                        }
                        fields.insert(
                            "path",
                            super::run_value::reference_error_pointer(error).to_owned(),
                        );
                        record = record.fields(fields);
                    }
                    super::RunRefusal::Compile(compile) => {
                        record.locus = compile.region().map(|region| {
                            RefusalLocus::from(crate::outcome::OutcomeLocus::from(&Locus::Region(
                                region.clone(),
                            )))
                        });
                    }
                    super::RunRefusal::MissingDeclaration { function }
                    | super::RunRefusal::UnsupportedResult { function } => {
                        record = record.fields(BTreeMap::from([("function", function.clone())]));
                    }
                    super::RunRefusal::UnknownParameter { parameter }
                    | super::RunRefusal::DuplicateArgument { parameter }
                    | super::RunRefusal::UnboundParameter { parameter } => {
                        record = record.fields(BTreeMap::from([("parameter", parameter.clone())]));
                    }
                    super::RunRefusal::Argument { position, defect } => {
                        let mut fields = BTreeMap::from([
                            ("position", position.to_string()),
                            ("path", defect.path.clone()),
                        ]);
                        if let Some(violated) = &defect.unit_bound {
                            fields.insert("constraint", violated.constraint.clone());
                            fields.insert("keyword", violated.keyword.to_owned());
                            fields.insert("bound", violated.bound.clone());
                        }
                        record = record.fields(fields);
                    }
                    super::RunRefusal::WrongValueKind { position }
                    | super::RunRefusal::UnsupportedParameter { position } => {
                        record =
                            record.fields(BTreeMap::from([("position", position.to_string())]));
                    }
                    super::RunRefusal::Admission { position, refusal } => {
                        let mut fields = BTreeMap::from([("position", position.to_string())]);
                        match &refusal.cause {
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignModelSelection {
                                actual,
                                expected,
                            } => match actual {
                                fsl_semantics::model::refusal::OfferedSelection::Document(
                                    model_identity,
                                ) => {
                                    fields.insert("model_identity", model_identity.clone());
                                    fields.insert("expected", format_model_selection(expected));
                                }
                                fsl_semantics::model::refusal::OfferedSelection::Population(
                                    population,
                                ) => {
                                    fields.insert("population", format_declaration_key(population));
                                    fields.insert("expected", format_model_selection(expected));
                                }
                            },
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignType {
                                member,
                                type_name,
                            } => {
                                fields.insert("member", member.clone());
                                fields.insert("type", format_declaration_key(type_name));
                            }
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignUniverse {
                                actual,
                                expected,
                            } => {
                                fields.insert(
                                    "required",
                                    expected.root_type().to_string(),
                                );
                                fields.insert("supplied", actual.to_string());
                            }
                            _ => {}
                        }
                        record = record.fields(fields);
                    }
                    super::RunRefusal::DanglingReference { position }
                    | super::RunRefusal::Storage { position, .. } => {
                        record =
                            record.fields(BTreeMap::from([("position", position.to_string())]));
                    }
                    super::RunRefusal::ObjectEnvironment(admission) => {
                        record = record.fields(admission.fields.clone());
                    }
                    super::RunRefusal::PopulationIncomplete {
                        position,
                        incomplete,
                    } => {
                        record = record.fields(BTreeMap::from([
                            ("position", position.to_string()),
                            ("limit_kind", incomplete.limit_kind.as_str().to_owned()),
                            ("limit", incomplete.limit.to_string()),
                            ("setting", incomplete.limit_kind.setting().name().to_owned()),
                            ("consumed", incomplete.consumed.to_string()),
                            ("next_charge", incomplete.next_charge.to_string()),
                            ("charge_point", incomplete.charge_point.as_str().to_owned()),
                        ]));
                    }
                    super::RunRefusal::SourceNotSupplied { .. } => {
                        record = record.fields(BTreeMap::from([("field", "sources".to_owned())]));
                    }
                    super::RunRefusal::RelationshipRequest { member } => {
                        record = record.fields(BTreeMap::from([("path", member.clone())]));
                    }
                    super::RunRefusal::PackageProjection(view) => {
                        let mut fields = BTreeMap::from([
                            ("package", view.package().to_owned()),
                            ("reason", view.reason().name()),
                        ]);
                        if let Some(key) = view.locus().key() {
                            fields.insert("node", key.to_string());
                        }
                        record = record.fields(fields);
                    }
                    super::RunRefusal::Unsupported(entry) => {
                        let payload = entry.payload();
                        let mut fields = BTreeMap::from([("backend", payload.backend.to_owned())]);
                        if let Some(construct) = payload.construct {
                            fields.insert("construct", construct.to_owned());
                        }
                        if let Some(name) = payload.construct_name {
                            fields.insert("construct_name", name);
                        }
                        if let Some(location) = payload.location {
                            // The wire's own location form, as compact JSON.
                            if let Ok(text) = serde_json::to_string(&CallLocation::from(location)) {
                                fields.insert("location", text);
                            }
                        }
                        record = record.fields(fields);
                    }
                    super::RunRefusal::PrepareLimit(limit) => {
                        record = record.fields(BTreeMap::from([
                            ("setting", limit.setting.name().to_owned()),
                            ("bound", limit.bound.to_string()),
                            ("actual", limit.actual.to_string()),
                        ]));
                    }
                    super::RunRefusal::Fault(_)
                    | super::RunRefusal::RunTokenExhausted
                    | super::RunRefusal::Cancelled(_)
                    | super::RunRefusal::Supplied(_)
                    | super::RunRefusal::UnsupportedHelper(_) => {}
                }
                result.refusal = Some(record);
            }
            ClauseDisposition::Evaluate(outcome) => match outcome {
                CallOutcome::Completed(CallValue::Boolean(value)) => {
                    result.outcome = Some(Outcome::Completed {
                        value: OutcomeValue::Boolean { value: *value },
                    });
                }
                CallOutcome::Completed(CallValue::Integer(value)) => {
                    result.outcome = Some(Outcome::Completed {
                        value: OutcomeValue::Integer {
                            decimal: value.to_string(),
                        },
                    });
                }
                CallOutcome::Completed(CallValue::Reference(_) | CallValue::Written(_)) => {
                    result.category = Category::InternalFailure;
                    result.internal_fault = Some(InternalFault::new(
                        "native-result",
                        "clause-completes-reference",
                    ));
                }
                CallOutcome::Refused(refusal) => {
                    result.outcome = Some(match refusal {
                        CallRefusal::Record {
                            code,
                            fields,
                            locus,
                            location,
                        } => Outcome::Refused {
                            code: code.code().to_owned(),
                            cause: code.cause().to_owned(),
                            fields: Some(wire::text_fields(fields)),
                            locus: locus.as_ref().map(|locus| CallLocusRecord {
                                file: locus.file.clone(),
                                span: RunSpan::from(locus.span),
                            }),
                            location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                        },
                        CallRefusal::Family { code, location } => Outcome::Refused {
                            code: code.code().to_owned(),
                            cause: code.cause().to_owned(),
                            fields: None,
                            locus: None,
                            location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                        },
                    });
                }
                CallOutcome::Undefined { reason, .. } => {
                    result.outcome = Some(Outcome::undefined(reason));
                }
                CallOutcome::Incomplete(incomplete) => {
                    result.outcome = Some(Outcome::metered(&incomplete.record));
                }
                CallOutcome::FamilyIncomplete(cause) => {
                    let fields = cause
                        .projected_fields()
                        .map_err(NativeRunResultError::IncompleteProjection)?
                        .map(|fields| {
                            let owner = output_owner
                                .as_deref_mut()
                                .ok_or(crate::CauseCodecError::OutputAdmissionUnavailable)?;
                            crate::projected_fields_json(fields, owner)
                        })
                        .transpose()
                        .map_err(NativeRunResultError::Witness)?;
                    let value_path = cause
                        .source_value_path()
                        .map(|path| {
                            crate::runtime_value_path_json(path, output_owner.as_deref_mut())
                        })
                        .transpose()?;
                    result.outcome = Some(Outcome::FamilyIncomplete {
                        code: cause.code.clone(),
                        cause: cause.cause.clone(),
                        fields,
                        occurrence_index: cause.occurrence_index,
                        value_path,
                    });
                }
                CallOutcome::RelationshipIncomplete(_) => {
                    result.outcome = Some(Outcome::incomplete("relationship-correlation"));
                }
                CallOutcome::RelationshipLimit(limit) => {
                    result.outcome = Some(Outcome::incomplete(limit));
                }
            },
            ClauseDisposition::FrameViolation(witness) => {
                let mut record = RefusalRecord::new(witness.code.as_str(), Some(witness.cause));
                record.frame_witness = Some(FrameWitnessRecord::from(witness.as_ref()));
                result.refusal = Some(record);
            }
            ClauseDisposition::OperationContractViolation(witness) => {
                result.outcome = Some(Outcome::Completed {
                    value: OutcomeValue::Boolean { value: false },
                });
                result.operation_contract = Some(OperationContract::from(witness));
            }
            ClauseDisposition::EvaluateFault(fault) => {
                result.internal_fault = Some(InternalFault::new(fault.stage(), fault.invariant()));
            }
            // A valuation is read by the TL cross-evaluation (FR-931), never
            // written as a clause-run result.
            ClauseDisposition::TemporalValuation(_) => {
                result.internal_fault = Some(InternalFault::new(
                    "clause-run",
                    "a-valuation-is-not-a-clause-run-result",
                ));
            }
            ClauseDisposition::Temporal(verdict) => {
                let (wire, outcome) =
                    temporal::verdict_wire(verdict, counterexample, output_owner.as_deref_mut())?;
                // FR-267: an `Undefined` that is a violation does not hold.
                if matches!(wire, temporal::TemporalWire::Undefined { .. }) {
                    result.truth = Some(false);
                }
                result.temporal = Some(serde_json::to_value(wire)?);
                result.outcome = outcome;
            }
            ClauseDisposition::TemporalRefusal(
                super::TemporalTraceRefusal::NativeConstruction(
                    super::NativeConstructionFailure::Allocation {
                        requested,
                        location,
                    },
                ),
            ) => {
                let fields = BTreeMap::from([("requested", requested.to_string())]);
                let code = fsl_foundation::diagnostic::ALLOCATION_FAILED;
                result.outcome = Some(Outcome::Refused {
                    code: code.code().to_owned(),
                    cause: code.cause().to_owned(),
                    fields: Some(wire::text_fields(&fields)),
                    locus: None,
                    location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                });
            }
            ClauseDisposition::TemporalRefusal(refusal) => match temporal::refusal_wire(refusal) {
                Some((wire, outcome)) => {
                    result.temporal = Some(serde_json::to_value(wire)?);
                    result.outcome = Some(outcome);
                }
                None => {
                    if let super::TemporalTraceRefusal::Encoding(error) = refusal {
                        use filament_semantic_value::catalog::CatalogCoded;
                        let catalog = refusal.catalog_code();
                        let fields = match error {
                            super::IdentityEncodingRefusal::Limit(limit) => {
                                limit.catalog_fields().unwrap_or_default()
                            }
                            super::IdentityEncodingRefusal::Allocation { requested } => {
                                BTreeMap::from([("requested", requested.to_string())])
                            }
                            super::IdentityEncodingRefusal::NoEncoding(reason) => {
                                BTreeMap::from([("reason", reason.clone())])
                            }
                        };
                        result.outcome = Some(Outcome::refused(
                            catalog.code(),
                            catalog.cause(),
                            Some(&fields),
                        ));
                    }
                    if let super::TemporalTraceRefusal::Fault(fault) = refusal {
                        result.internal_fault =
                            Some(InternalFault::new(fault.stage(), fault.invariant()));
                    }
                }
            },
            ClauseDisposition::TraceRefused(refusal) => {
                let mut fields = BTreeMap::from([
                    (
                        "reason".to_owned(),
                        FieldValue::Text(refusal.reason.to_owned()),
                    ),
                    (
                        "profile".to_owned(),
                        FieldValue::Text(refusal.profile.to_owned()),
                    ),
                ]);
                if !refusal.expected.is_empty() {
                    fields.insert(
                        "expected".to_owned(),
                        FieldValue::List(
                            refusal
                                .expected
                                .iter()
                                .map(|kind| (*kind).to_owned())
                                .collect(),
                        ),
                    );
                }
                if let Some(supplied) = refusal.supplied {
                    fields.insert("supplied".to_owned(), FieldValue::Text(supplied.to_owned()));
                }
                if let Some(position) = refusal.position {
                    fields.insert(
                        "position".to_owned(),
                        FieldValue::Text(position.to_string()),
                    );
                }
                if let Some(pointer) =
                    selection.and_then(|selection| selection.request_pointer(refusal.reason))
                {
                    fields.insert("request_pointer".to_owned(), FieldValue::Text(pointer));
                }
                let mut record =
                    RefusalRecord::new(Code::InvalidRuntimeInput.as_str(), Some("invalid-value"));
                record.fields = Some(fields);
                record.message = Some(refusal.message.clone());
                record.locus = refusal.locus.as_ref().map(|region| {
                    RefusalLocus::from(crate::outcome::OutcomeLocus::from(&Locus::Region(
                        region.clone(),
                    )))
                });
                result.refusal = Some(record);
            }
            ClauseDisposition::ProgressContradiction(refusal) => {
                let (wire, outcome) = temporal::contradiction_wire(refusal);
                result.temporal = Some(serde_json::to_value(wire)?);
                result.outcome = Some(outcome);
            }
        }
        // FR-267-AC-14: a refused `holds` condition is a temporal row with
        // its position; the same refusal record remains in `outcome`.
        if let (Some(position), ClauseDisposition::Evaluate(CallOutcome::Refused(_))) =
            (refused_at, value)
        {
            result.temporal = Some(serde_json::to_value(
                temporal::TemporalWire::ConditionRefused { position },
            )?);
        }
        Ok(result)
    }
}

fn format_declaration_key(key: &filament_checked::key::DeclarationKey) -> String {
    format!("{}/{}", key.package, key.node)
}

fn format_model_selection(
    selection: &filament_checked::model::domain_package::DomainPackageRef,
) -> String {
    selection.identity.clone()
}

pub(crate) use temporal::ReasonWire;

/// The members of FR-283's record a monitor item carries besides its label
/// and cause (FR-286 "Monitor documents from clause runs"), each written by
/// the one `native-run-result/2` writer.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct ItemRecord {
    /// The trace position of a violation, an undefined evaluation, an
    /// insufficient-data outcome, or the position an indeterminate reason
    /// names.
    pub position: Option<u64>,
    /// FR-283's `TemporalCounterexample` of a violation or an undefined
    /// evaluation.
    pub counterexample: Option<serde_json::Value>,
    /// The report's FSpec FR-351 separating witness, when it holds one.
    pub witness: Option<serde_json::Value>,
    /// FR-283's `decisive` of a temporal violation, a sibling of
    /// `counterexample`.
    pub decisive: Option<serde_json::Value>,
    /// The values an insufficient-data window held.
    pub count: Option<u64>,
    /// The window's `min_count`.
    pub min_count: Option<u64>,
}

pub(crate) fn item_record(report: &ClauseRunReport) -> Result<ItemRecord, NativeRunResultError> {
    use super::{TemporalIndeterminateReason as Reason, TemporalUndefinedCause, TemporalVerdict};
    let witness = match &report.disposition {
        ClauseDisposition::FrameViolation(frame_witness) => {
            let mut witness =
                serde_json::to_value(FrameWitnessRecord::from(frame_witness.as_ref()))?;
            if let Some((before, after)) = &report.frame_field_values {
                witness["before"] = serde_json::Value::String(before.clone());
                witness["after"] = serde_json::Value::String(after.clone());
            }
            Some(witness)
        }
        _ => report
            .state_clause_counterexample
            .as_ref()
            .and_then(|counterexample| counterexample.witness.as_ref())
            .or(report.witness.as_ref())
            .map(|witness| RecordWire::of(witness).and_then(|wire| Ok(serde_json::to_value(wire)?)))
            .transpose()?,
    };
    let base = ItemRecord {
        witness,
        ..ItemRecord::default()
    };
    let ClauseDisposition::Temporal(verdict) = &report.disposition else {
        return Ok(base);
    };
    // FR-266: only a violated temporal run settles a separating witness; a
    // held, pending or undefined verdict has no record to write.
    let base = if matches!(verdict, TemporalVerdict::Violated { .. }) {
        base
    } else {
        ItemRecord {
            witness: None,
            ..base
        }
    };
    let counterexample = temporal::item_counterexample(verdict, report.counterexample.as_ref())?;
    Ok(match verdict {
        TemporalVerdict::Violated { at } => ItemRecord {
            position: Some(*at),
            counterexample,
            decisive: report
                .decisive
                .as_ref()
                .map(|decisive| {
                    crate::result::DecisiveWire::of(decisive)
                        .and_then(|wire| Ok(serde_json::to_value(wire)?))
                })
                .transpose()?,
            ..base
        },
        TemporalVerdict::Undefined {
            at,
            cause:
                TemporalUndefinedCause::InsufficientData {
                    count, min_count, ..
                },
        } => ItemRecord {
            position: Some(*at),
            count: Some(*count),
            min_count: Some(*min_count),
            ..base
        },
        TemporalVerdict::Undefined { at, .. } => ItemRecord {
            position: Some(*at),
            counterexample,
            ..base
        },
        TemporalVerdict::SharedWindowUndefined(evaluation) => {
            let fsl_eval::temporal::WindowVerdict::Undefined(undefined) = &evaluation.verdict
            else {
                return Err(NativeRunResultError::Counterexample);
            };
            ItemRecord {
                position: Some(undefined.at.index()),
                counterexample,
                ..base
            }
        }
        TemporalVerdict::Indeterminate {
            reason:
                Reason::MissingValuation { position, .. }
                | Reason::ConflictingValuation { position, .. },
            ..
        } => ItemRecord {
            position: Some(*position),
            ..base
        },
        TemporalVerdict::Indeterminate {
            reason: Reason::IncompleteInput | Reason::MissingHistory | Reason::StraddlesBound,
            ..
        }
        | TemporalVerdict::Inactive
        | TemporalVerdict::Holds
        | TemporalVerdict::Pending
        | TemporalVerdict::PendingWindow { .. }
        | TemporalVerdict::PendingNextEvent { .. }
        | TemporalVerdict::MissingFairnessPremise { .. }
        | TemporalVerdict::Incomplete(_)
        | TemporalVerdict::FamilyIncomplete(_)
        | TemporalVerdict::SharedFamilyIncomplete(_)
        | TemporalVerdict::SharedWindowFamilyIncomplete(_)
        | TemporalVerdict::Cancelled(_)
        | TemporalVerdict::ActivationIncomplete { .. }
        | TemporalVerdict::WindowLimitReached { .. }
        | TemporalVerdict::ProgressLimitReached(_)
        | TemporalVerdict::ExpansionLimitReached(_) => base,
    })
}

/// FSpec FR-352's `disposition` object for the temporal evaluator's `result`
/// over a behaviour that is not a set of observed documents (FR-941): the
/// row's `category`, `truth`, `basis` and `outcome`, and `temporal` with its
/// `kind`. A violated or undefined row carries `counterexample`, already
/// spelled by the caller, whose `trace_position` is the row's `position`.
///
/// # Errors
///
/// [`NativeRunResultError::Counterexample`] when a violated or undefined row
/// has no counterexample, or the refusal is an internal fault, which has no
/// `temporal` member.
#[implements("FR-941-AC-8")]
fn validate_disposition(value: &Disposition) -> Result<(), NativeRunReadError> {
    let invalid = |member, reason| NativeRunReadError::Invalid { member, reason };
    temporal::refuse_temporal_only_outcome(value.outcome.as_ref())?;
    if let Some(refusal) = &value.refusal {
        if let Some(locus) = &refusal.locus {
            validate_refusal_locus(locus)?;
        }
    }
    if let Some(contract) = &value.operation_contract {
        let declaration = contract.operation.typed();
        let (kind, member) = match contract.kind {
            OperationClause::Requires => (OperationClause::Requires, "pre"),
            OperationClause::Ensures => (OperationClause::Ensures, "post"),
        };
        let expected_member = format!("Operation.{member}[{}]", contract.position);
        let origin_matches = matches!(
            &contract.location.origin,
            CallOrigin::ModelOperationClause {
                operation,
                clause,
                position,
            } if operation == &declaration.node
                && *clause == kind
                && *position == contract.position
                && contract.location.path.is_empty()
        );
        if !matches!(value.stage, Stage::Evaluate)
            || !matches!(value.category, Category::Violation)
            || value.truth != Some(false)
            || value.refusal.is_some()
            || value.internal_fault.is_some()
            || contract.name.is_empty()
            || declaration.package.is_empty()
            || declaration.node.is_empty()
            || !matches!(
                contract.kind,
                OperationClause::Requires | OperationClause::Ensures
            )
            || contract.member != expected_member
            || !origin_matches
            || !matches!(
                value.outcome,
                Some(Outcome::Completed {
                    value: OutcomeValue::Boolean { value: false }
                })
            )
        {
            return Err(invalid(
                "disposition.operation_contract",
                "operation contract violation needs a named false evaluation",
            ));
        }
        let _source_identity = (&contract.artifact, &contract.span);
    }
    match (&value.stage, &value.category) {
        (_, Category::Pending | Category::Indeterminate) => {
            return Err(invalid(
                "disposition.category",
                "pending and indeterminate are temporal rows only",
            ));
        }
        (Stage::Compile | Stage::Select | Stage::Admit, Category::InternalFailure) => {
            if value.internal_fault.is_none()
                || value.refusal.is_some()
                || value.outcome.is_some()
                || value.truth.is_some()
            {
                return Err(invalid(
                    "disposition.internal_fault",
                    "internal failure needs only its typed fault",
                ));
            }
        }
        (Stage::Compile | Stage::Select | Stage::Admit, _) => {
            let refusal = match value.refusal.as_ref() {
                Some(refusal)
                    if value.internal_fault.is_none()
                        && value.outcome.is_none()
                        && value.truth.is_none() =>
                {
                    refusal
                }
                _ => {
                    return Err(invalid(
                        "disposition.refusal",
                        "pre-evaluation result needs one refusal record",
                    ));
                }
            };
            if matches!(value.stage, Stage::Select) {
                if refusal.cause.is_none() {
                    return Err(invalid(
                        "disposition.refusal.cause",
                        "selection refusal needs its cause",
                    ));
                }
                if refusal.fields.is_none() {
                    return Err(invalid(
                        "disposition.refusal.fields",
                        "selection refusal needs its fields",
                    ));
                }
                let valid = matches!(
                    (refusal.code.as_str(), refusal.cause.as_deref()),
                    ("missing_declaration", Some("missing-name"))
                        | ("ill_typed", Some("type-mismatch"))
                ) && refusal
                    .fields
                    .as_ref()
                    .is_some_and(|fields| fields.len() == 1 && fields.contains_key("name"));
                if !valid {
                    return Err(invalid(
                        "disposition.refusal.fields",
                        "selection refusal needs its catalog name field",
                    ));
                }
            }
            if matches!(value.stage, Stage::Compile) {
                validate_compile_limit(refusal)?;
            }
            if catalog_category(&refusal.code) != Some(value.category.as_str()) {
                return Err(invalid(
                    "disposition.category",
                    "category disagrees with refusal catalog code",
                ));
            }
            if refusal.frame_witness.is_some() {
                return Err(invalid(
                    "disposition.refusal.frame_witness",
                    "only an evaluated Frame violation has a frame witness",
                ));
            }
        }
        (Stage::Evaluate, Category::InternalFailure) => {
            if value.internal_fault.is_none()
                || value.refusal.is_some()
                || value.outcome.is_some()
                || value.truth.is_some()
            {
                return Err(invalid(
                    "disposition.internal_fault",
                    "evaluate internal failure needs only its typed fault",
                ));
            }
        }
        (Stage::Evaluate, Category::Success | Category::Violation) => {
            if value.truth.is_none() {
                return Err(invalid(
                    "disposition.truth",
                    "verdict needs its Boolean truth",
                ));
            }
            let completed = match &value.outcome {
                Some(Outcome::Completed {
                    value: OutcomeValue::Boolean { value },
                }) => Some(*value),
                _ => None,
            };
            let undefined = matches!(value.outcome.as_ref(), Some(Outcome::Undefined { .. }))
                && matches!(value.category, Category::Violation)
                && value.truth == Some(false);
            let frame_refusal = value.refusal.as_ref().filter(|_| {
                matches!(value.category, Category::Violation) && value.outcome.is_none()
            });
            let is_frame = frame_refusal.is_some();
            if let Some(refusal) = frame_refusal {
                let witness = match refusal.frame_witness.as_ref() {
                    Some(witness)
                        if refusal.code == "frame_violation"
                            && refusal.cause.as_deref() == Some("unauthorized-change")
                            && refusal.fields.is_none()
                            && refusal.locus.is_none() =>
                    {
                        witness
                    }
                    _ => {
                        return Err(invalid(
                            "disposition.refusal.frame_witness",
                            "Frame violation needs its complete catalog witness",
                        ));
                    }
                };
                if witness.code != refusal.code
                    || witness.cause != refusal.cause.as_deref().unwrap()
                {
                    return Err(invalid(
                        "disposition.refusal.frame_witness",
                        "frame witness code and cause disagree with refusal",
                    ));
                }
                witness.typed()?;
            }
            if value.internal_fault.is_some()
                || (!is_frame && value.refusal.is_some())
                || (!is_frame && !undefined && (completed.is_none() || completed != value.truth))
                || (matches!(value.category, Category::Success) && completed != Some(true))
                || (matches!(value.category, Category::Violation)
                    && !is_frame
                    && !undefined
                    && completed != Some(false))
                || (is_frame && value.truth != Some(false))
            {
                return Err(invalid(
                    "disposition.outcome",
                    "verdict needs its Boolean completion, undefined violation or frame record",
                ));
            }
        }
        (Stage::Evaluate, Category::Undefined) => {
            if !matches!(value.outcome.as_ref(), Some(Outcome::Undefined { .. }))
                || value.internal_fault.is_some()
                || value.refusal.is_some()
                || value.truth.is_some()
            {
                return Err(invalid(
                    "disposition.outcome",
                    "undefined needs its FR-100 reason",
                ));
            }
        }
        (Stage::Evaluate, Category::Refusal | Category::Unsupported) => {
            // FR-645: a trace refusal at `evaluate` is the record itself, with
            // its reason in `fields`.
            let trace_refusal = value.outcome.is_none()
                && value.internal_fault.is_none()
                && value.truth.is_none()
                && value.refusal.as_ref().is_some_and(|refusal| {
                    refusal.code == "invalid_runtime_input"
                        && refusal.cause.as_deref() == Some("invalid-value")
                        && refusal
                            .message
                            .as_deref()
                            .is_some_and(|message| !message.is_empty())
                        && refusal
                            .fields
                            .as_ref()
                            .and_then(|fields| fields.get("reason"))
                            .and_then(FieldValue::text)
                            .is_some_and(|reason| {
                                super::clause::TRACE_REFUSAL_REASONS.contains(&reason)
                            })
                });
            if trace_refusal {
                return Ok(());
            }
            let outcome = match value.outcome.as_ref() {
                Some(outcome @ Outcome::Refused { .. })
                    if value.internal_fault.is_none()
                        && value.refusal.is_none()
                        && value.truth.is_none() =>
                {
                    outcome
                }
                _ => {
                    return Err(invalid(
                        "disposition.outcome",
                        "refusal needs its FR-100 record",
                    ));
                }
            };
            validate_refused_outcome(outcome)?;
            if let Outcome::Refused { code, .. } = outcome {
                if catalog_category(code) != Some(value.category.as_str()) {
                    return Err(invalid(
                        "disposition.category",
                        "category disagrees with outcome catalog code",
                    ));
                }
            }
        }
        (Stage::Evaluate, Category::Incomplete) => {
            if !matches!(
                value.outcome.as_ref(),
                Some(
                    Outcome::Incomplete { .. }
                        | Outcome::Refused { .. }
                        | Outcome::FamilyIncomplete { .. }
                )
            ) || value.internal_fault.is_some()
                || value.refusal.is_some()
                || value.truth.is_some()
            {
                return Err(invalid(
                    "disposition.outcome",
                    "incomplete needs its FR-100 outcome",
                ));
            }
            if let Some(outcome) = value.outcome.as_ref() {
                match outcome {
                    Outcome::Refused { code, .. } => {
                        validate_refused_outcome(outcome)?;
                        if catalog_category(code) != Some(value.category.as_str()) {
                            return Err(invalid(
                                "disposition.category",
                                "category disagrees with outcome catalog code",
                            ));
                        }
                    }
                    Outcome::FamilyIncomplete { code, .. } => {
                        if catalog_category(code) != Some(value.category.as_str()) {
                            return Err(invalid(
                                "disposition.category",
                                "category disagrees with outcome catalog code",
                            ));
                        }
                    }
                    Outcome::Incomplete { .. } => {}
                    _ => {
                        return Err(invalid(
                            "disposition.outcome",
                            "incomplete needs its FR-100 outcome",
                        ));
                    }
                }
            }
        }
        (Stage::Evaluate, Category::Inconclusive) => {
            return Err(invalid(
                "disposition.category",
                "clause run has no inconclusive category",
            ));
        }
    }
    Ok(())
}

fn validate_refusal_locus(value: &RefusalLocus) -> Result<(), NativeRunReadError> {
    let invalid = || NativeRunReadError::Invalid {
        member: "disposition.refusal.locus",
        reason: "a closed refusal locus with an RFC 6901 pointer",
    };
    let valid_identity = |identity: &SourceRef| {
        !identity.authority.trim().is_empty() && !identity.identity.trim().is_empty()
    };
    match value {
        RefusalLocus::Artifact { identity, pointer } => {
            if !valid_identity(identity)
                || pointer
                    .parse::<fsl_foundation::diagnostic::JsonPointer>()
                    .is_err()
            {
                return Err(invalid());
            }
        }
        RefusalLocus::Input {
            operand: _,
            member,
            pointer,
        } => {
            if member.is_none()
                || pointer.is_none()
                || pointer
                    .as_ref()
                    .and_then(Option::as_ref)
                    .is_some_and(|pointer| {
                        pointer
                            .parse::<fsl_foundation::diagnostic::JsonPointer>()
                            .is_err()
                    })
            {
                return Err(invalid());
            }
        }
        RefusalLocus::Document {
            document,
            path,
            pointer,
            object,
            member,
        } => {
            if document.is_none() || path.is_none() || object.is_none() || member.is_none() {
                return Err(invalid());
            }
            if document
                .as_ref()
                .and_then(Option::as_ref)
                .is_some_and(|identity| !valid_identity(identity))
                || pointer
                    .parse::<fsl_foundation::diagnostic::JsonPointer>()
                    .is_err()
            {
                return Err(invalid());
            }
        }
        RefusalLocus::Region { source, .. } => {
            if !valid_identity(source) {
                return Err(invalid());
            }
        }
        RefusalLocus::Located(Located::Native { span, .. }) => {
            if [
                span.start.line,
                span.start.column,
                span.end.line,
                span.end.column,
            ]
            .contains(&0)
            {
                return Err(invalid());
            }
        }
        RefusalLocus::Located(Located::Imported { .. }) | RefusalLocus::Occurrence { .. } => {}
    }
    Ok(())
}

#[cfg(test)]
mod refusal_locus_tests {
    use super::{read_native_run_result, NativeRunResult, RefusalLocus};
    use crate::outcome::{DocumentObjectLocus, OutcomeLocus};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn clause_document(locus: Value) -> Value {
        json!({
            "format": "native-run-result/2",
            "basis": "unavailable",
            "usage": {
                "admission": {"document_bytes": 0, "objects": 0, "values": 0},
                "evaluation_admissions": 0,
                "evaluation_consumed": []
            },
            "axes": {
                "activation": "unavailable",
                "execution": null,
                "truth": null,
                "settlement": "unavailable"
            },
            "disposition": {
                "stage": "admit",
                "category": "refusal",
                "refusal": {
                    "code": "invalid_runtime_input",
                    "cause": "missing-member",
                    "fields": {"member": "version"},
                    "locus": locus
                }
            }
        })
    }

    fn diagnostic_document(locus: Value) -> Value {
        json!({"format":"filament-outcome/1","diagnostics":[{
            "code":"unsupported_projection","cause":"unbounded-extent","details":null,
            "locus":locus,"message":"operation move parameter n: Integer"}]})
    }

    fn imported_locus() -> Value {
        json!({"kind":"located","file":"Invoice.model","sourceIdentity":"ix://example/Invoice:Model_V1",
            "span":{"start":{"line":17,"column":9},"end":{"line":21,"column":14}}})
    }

    #[test]
    #[trace("TC-3081", "FR-267-AC-33")]
    fn imported_loci_and_native_controls_preserve_distinct_wire_forms() {
        use super::{read_outcome_diagnostics, Located, NativeRunLimits};
        for identity in [
            "ix://example/Invoice:Model_V1",
            "ix://example/invoice:model_v1",
        ] {
            let locus = OutcomeLocus::ImportedLocated {
                file: "Invoice.model".to_owned(),
                source_identity: identity.to_owned(),
                span: serde_json::from_value(imported_locus()["span"].clone()).unwrap(),
            };
            let wire = serde_json::to_value(&locus).unwrap();
            assert_eq!(wire["sourceIdentity"], identity);
            assert!(wire["span"]["start"].get("byte").is_none());
            assert!(wire["span"]["end"].get("byte").is_none());
            let NativeRunResult::Clause(record) = read_native_run_result(
                &serde_json::to_vec(&clause_document(wire.clone())).unwrap(),
            )
            .unwrap() else {
                panic!("a clause record")
            };
            assert!(
                matches!(record.refusal_locus(),Some(RefusalLocus::Located(Located::Imported{file,source_identity,span})) if file=="Invoice.model" && source_identity==identity && span.start.line.get()==17 && span.end.line.get()==21 && span.end.column.get()==14)
            );
            let decoded = read_outcome_diagnostics(
                &serde_json::to_vec(&diagnostic_document(wire)).unwrap(),
                NativeRunLimits::UNBOUNDED,
            )
            .unwrap();
            assert!(
                matches!(decoded[0].locus(),Some(RefusalLocus::Located(Located::Imported{source_identity,..})) if source_identity==identity)
            );
        }
        let native = OutcomeLocus::Located {
            file: "unit.native".to_owned(),
            span: fsl_foundation::LocatedSpan {
                start: fsl_foundation::Position {
                    byte: 14,
                    line: 2,
                    column: 3,
                },
                end: fsl_foundation::Position {
                    byte: 18,
                    line: 2,
                    column: 7,
                },
            },
        };
        let wire = serde_json::to_value(native).unwrap();
        assert!(wire.get("sourceIdentity").is_none());
        let NativeRunResult::Clause(record) =
            read_native_run_result(&serde_json::to_vec(&clause_document(wire.clone())).unwrap())
                .unwrap()
        else {
            panic!("a clause record")
        };
        assert!(
            matches!(record.refusal_locus(),Some(RefusalLocus::Located(Located::Native{span,..})) if span.start.byte==14 && span.end.byte==18)
        );
        let decoded = read_outcome_diagnostics(
            &serde_json::to_vec(&diagnostic_document(wire)).unwrap(),
            NativeRunLimits::UNBOUNDED,
        )
        .unwrap();
        assert!(
            matches!(decoded[0].locus(),Some(RefusalLocus::Located(Located::Native{span,..})) if span.start.byte==14)
        );
    }

    #[test]
    #[trace("TC-3081", "FR-267-AC-34")]
    fn imported_loci_refuse_mixed_missing_and_malformed_members() {
        use super::{read_outcome_diagnostics, NativeRunLimits};
        let original = imported_locus();
        let mut mutations = Vec::new();
        for member in ["sourceIdentity", "file", "span"] {
            let mut bad = original.clone();
            bad.as_object_mut().unwrap().remove(member);
            mutations.push(bad);
        }
        for identity in [
            Value::Null,
            json!("urn:example:Invoice"),
            json!("ix://example/Invoice%20Model"),
            json!("ix://example/Invóice"),
        ] {
            let mut bad = original.clone();
            bad["sourceIdentity"] = identity;
            mutations.push(bad);
        }
        for (start, end) in [
            (json!(0), None),
            (json!(0), Some(json!(0))),
            (Value::Null, Some(Value::Null)),
        ] {
            let mut bad = original.clone();
            bad["span"]["start"]["byte"] = start;
            if let Some(end) = end {
                bad["span"]["end"]["byte"] = end;
            }
            mutations.push(bad);
        }
        let mut bad = original.clone();
        bad["source"] = json!({"authority":"program","identity":"unit"});
        mutations.push(bad);
        let mut bad = original.clone();
        bad["extra"] = json!(true);
        mutations.push(bad);
        let mut bad = original.clone();
        bad["span"]["start"]["line"] = json!(0);
        mutations.push(bad);
        for bad in mutations {
            assert!(
                read_native_run_result(&serde_json::to_vec(&clause_document(bad.clone())).unwrap())
                    .is_err(),
                "{bad}"
            );
            assert!(
                read_outcome_diagnostics(
                    &serde_json::to_vec(&diagnostic_document(bad.clone())).unwrap(),
                    NativeRunLimits::UNBOUNDED
                )
                .is_err(),
                "{bad}"
            );
        }
    }

    #[test]
    #[trace("TC-1746", "FR-663-AC-4", "FR-267-AC-34")]
    fn imported_command_details_are_closed_without_native_labels_or_bytes() {
        let locus = imported_locus();
        let details = json!({"path":locus["file"],"sourceIdentity":locus["sourceIdentity"],"span":locus["span"]});
        let document = |details| json!({"format":"native-run-result/2","stage":"check","code":"unsupported_projection","cause":"unbounded-extent","message":"parameter n: Integer","basis":"unavailable","details":details});
        let NativeRunResult::CommandError(record) =
            read_native_run_result(&serde_json::to_vec(&document(details.clone())).unwrap())
                .unwrap()
        else {
            panic!("command error")
        };
        assert!(matches!(
            record.details().get("sourceIdentity").unwrap().node(),
            filament_canonical::Node::String("ix://example/Invoice:Model_V1")
        ));
        let mut mutations = Vec::new();
        for member in ["path", "span", "sourceIdentity"] {
            let mut bad = details.clone();
            bad.as_object_mut().unwrap().remove(member);
            mutations.push(bad);
        }
        let mut bad = details.clone();
        bad["source"] = json!({"authority":"program","identity":"unit"});
        mutations.push(bad);
        let mut bad = details.clone();
        bad["span"]["start"]["byte"] = json!(0);
        bad["span"]["end"]["byte"] = json!(0);
        mutations.push(bad);
        let mut bad = details.clone();
        bad["sourceIdentity"] = Value::Null;
        mutations.push(bad);
        for bad in mutations {
            assert!(
                read_native_run_result(&serde_json::to_vec(&document(bad.clone())).unwrap())
                    .is_err(),
                "{bad}"
            );
        }
    }

    #[test]
    #[trace("TC-3081", "FR-267-AC-33", "FR-267-AC-34")]
    fn outcome_diagnostic_reader_limits_its_claim_and_rejects_invalid_diagnostics() {
        use super::{read_outcome_diagnostics, NativeRunLimits};
        let mut document = diagnostic_document(imported_locus());
        document["result"] = json!("this payload is deliberately outside the diagnostic-only seam");
        let bytes = serde_json::to_vec(&document).unwrap();
        assert_eq!(
            read_outcome_diagnostics(&bytes, NativeRunLimits::UNBOUNDED)
                .unwrap()
                .len(),
            1
        );
        for limits in [
            NativeRunLimits {
                max_input_bytes: 0,
                ..NativeRunLimits::UNBOUNDED
            },
            NativeRunLimits {
                max_working_bytes: 0,
                ..NativeRunLimits::UNBOUNDED
            },
        ] {
            assert!(read_outcome_diagnostics(&bytes, limits).is_err());
        }
        let mut bad = document.clone();
        bad["diagnostics"][0]["unknown"] = json!(true);
        assert!(read_outcome_diagnostics(
            &serde_json::to_vec(&bad).unwrap(),
            NativeRunLimits::UNBOUNDED
        )
        .is_err());
        let mut bad = document;
        bad["format"] = json!("native-run-result/2");
        assert!(read_outcome_diagnostics(
            &serde_json::to_vec(&bad).unwrap(),
            NativeRunLimits::UNBOUNDED
        )
        .is_err());
    }

    #[trace("TC-3081", "FR-267-AC-25", "FR-267-AC-26")]
    #[test]
    fn native_result_reader_accepts_document_locus_and_rejects_missing_nullable_members() {
        let locus = OutcomeLocus::Document {
            document: None,
            path: Some("request.json".to_owned()),
            pointer: "/model/version".to_owned(),
            object: Some(DocumentObjectLocus {
                population: "orders".to_owned(),
                key: "42".to_owned(),
            }),
            member: Some("version".to_owned()),
        };
        let document = clause_document(serde_json::to_value(locus).expect("locus serializes"));
        let bytes = serde_json::to_vec(&document).expect("document serializes");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).expect("reads") else {
            panic!("expected a clause-run record");
        };
        assert!(matches!(
            record.refusal_locus(),
            Some(RefusalLocus::Document {
                document: Some(None),
                path: Some(Some(path)),
                pointer,
                member: Some(Some(member)),
                ..
            }) if path == "request.json" && pointer == "/model/version" && member == "version"
        ));

        let mut malformed = document;
        malformed["disposition"]["refusal"]["locus"]
            .as_object_mut()
            .expect("locus object")
            .remove("member");
        let bytes = serde_json::to_vec(&malformed).expect("document serializes");
        assert!(read_native_run_result(&bytes).is_err());
    }

    #[trace("TC-3081", "FR-267-AC-26")]
    #[test]
    fn native_result_reader_accepts_artifact_identity_and_rejects_digest_shape() {
        let artifact = json!({
            "kind": "artifact",
            "identity": {"authority": "test", "identity": "parent"},
            "pointer": "/declarations/0"
        });
        let bytes = serde_json::to_vec(&clause_document(artifact)).expect("document serializes");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).expect("reads") else {
            panic!("expected a clause-run record");
        };
        assert!(matches!(
            record.refusal_locus(),
            Some(RefusalLocus::Artifact { .. })
        ));

        let legacy = json!({
            "kind": "artifact",
            "domain": "agent-ix",
            "digest": "00",
            "pointer": "/declarations/0"
        });
        let bytes = serde_json::to_vec(&clause_document(legacy)).expect("document serializes");
        assert!(read_native_run_result(&bytes).is_err());
    }

    /// FR-267-AC-29 (TC-3081): input-locus nullable members are required,
    /// pointers are RFC 6901, and the strict reader round-trips both forms.
    #[trace("TC-3081", "FR-267-AC-29")]
    #[test]
    fn native_result_reader_round_trips_input_locus_and_rejects_bad_shapes() {
        let selection = json!({
            "kind": "input",
            "member": "selection.json",
            "operand": "handoff",
            "pointer": null
        });
        let bytes =
            serde_json::to_vec(&clause_document(selection.clone())).expect("document serializes");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).expect("reads") else {
            panic!("expected a clause-run record");
        };
        assert!(matches!(
            record.refusal_locus(),
            Some(RefusalLocus::Input {
                operand,
                member: Some(Some(member)),
                pointer: Some(None),
            }) if operand == "handoff" && member == "selection.json"
        ));

        let absent_member = json!({
            "kind": "input", "member": null, "operand": "handoff", "pointer": null
        });
        let bytes = serde_json::to_vec(&clause_document(absent_member.clone()))
            .expect("document serializes");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).expect("reads") else {
            panic!("expected a clause-run record");
        };
        assert!(matches!(
            record.refusal_locus(),
            Some(RefusalLocus::Input {
                operand,
                member: Some(None),
                pointer: Some(None),
            }) if operand == "handoff"
        ));

        let mut missing_member = selection.clone();
        missing_member.as_object_mut().unwrap().remove("member");
        let mut missing_pointer = selection.clone();
        missing_pointer.as_object_mut().unwrap().remove("pointer");
        let mut null_operand = selection.clone();
        null_operand["operand"] = Value::Null;
        let mut extra_identity = selection.clone();
        extra_identity["identity"] = json!({"authority":"a","identity":"b"});
        let mut invalid_pointer = selection.clone();
        invalid_pointer["pointer"] = json!("selection");
        let mut unknown_kind = selection.clone();
        unknown_kind["kind"] = json!("file");
        for malformed_locus in [
            missing_member,
            missing_pointer,
            null_operand,
            extra_identity,
            invalid_pointer,
            unknown_kind,
        ] {
            let document = clause_document(malformed_locus);
            let bytes = serde_json::to_vec(&document).expect("document serializes");
            assert!(matches!(
                read_native_run_result(&bytes),
                Err(error) if error.to_string().contains("disposition.refusal.locus")
            ));
        }
    }
}

/// Whether `details` holds the `message`, `source`, `span` and `upstream`
/// members a run's edition diagnostic carries beside `phase`, `code` and
/// `path`.
#[implements("FR-267-AC-37")]
fn is_edition_literal_diagnostic(details: &NodeRef<'_>) -> bool {
    let is_string =
        |node: Option<NodeRef<'_>>| node.is_some_and(|node| matches!(node.node(), Node::String(_)));
    let is_closed_object = |node: &NodeRef<'_>, len: usize| matches!(node.node(), Node::Object(members) if members.len() == len);
    let is_position = |node: Option<NodeRef<'_>>| {
        node.is_some_and(|position| {
            is_closed_object(&position, 3)
                && ["byte", "line", "column"].into_iter().all(|name| {
                    matches!(
                        position.get(name).map(|node| node.node()),
                        Some(Node::Number(number)) if number.text().parse::<u64>().is_ok()
                    )
                })
        })
    };
    is_string(details.get("message"))
        && details.get("source").is_some_and(|source| {
            is_closed_object(&source, 2)
                && is_string(source.get("authority"))
                && is_string(source.get("identity"))
        })
        && details.get("span").is_some_and(|span| {
            is_closed_object(&span, 2)
                && is_position(span.get("start"))
                && is_position(span.get("end"))
        })
        && details
            .get("upstream")
            .is_some_and(|upstream| matches!(upstream.node(), Node::Null))
}

/// FR-100's command refusal table fixes these rows' cause and detail shapes.
#[implements("FR-267-AC-35")]
#[implements("FR-267-AC-37")]
#[ix_trace_rs::string_edge]
fn validate_command_details(
    document: &CommandErrorRead,
    details: NodeRef<'_>,
    code: Code,
    budget: &mut WorkingBudget,
) -> Result<(), NativeRunReadError> {
    let invalid = |member, reason| NativeRunReadError::Invalid { member, reason };
    if code == Code::UnsupportedProjection
        && document.stage == "check"
        && document.cause.as_deref() == Some("unbounded-extent")
    {
        if matches!(details.node(), Node::Null) {
            return Ok(());
        }
        // The shallow envelope splices details out. Validate the original
        // retained arena member, rather than its empty placeholder.
        let encoded = budget
            .canonical(&details)
            .map_err(|_| budget.copy_failure("details", "cannot copy imported-source details"))?;
        budget.charge(u64::try_from(encoded.len()).unwrap_or(u64::MAX))?;
        let _: ImportedCommandDetails = serde_json::from_slice(&encoded).map_err(|_| {
            invalid(
                "details",
                "closed imported-source details without bytes or native labels",
            )
        })?;
        return Ok(());
    }
    let Node::Object(members) = details.node() else {
        return Err(invalid("details", "expected an object"));
    };
    let len = members.len();
    let string = |name| match details.get(name).map(|node| node.node()) {
        Some(Node::String(value)) => Some(value),
        _ => None,
    };
    let unsigned = |name| match details.get(name).map(|node| node.node()) {
        Some(Node::Number(value)) => value.text().parse::<u64>().ok(),
        _ => None,
    };
    match code {
        Code::UnknownEdition => {
            if document.stage != "profile"
                || document.cause.as_deref() != Some("unsupported-selection")
            {
                return Err(invalid(
                    "cause",
                    "unknown_edition is unsupported-selection at profile",
                ));
            }
            // Two closed forms: a replay recompile writes `phase`, `code` and
            // `path`; a run writes the whole diagnostic at the edition literal.
            if !(len == 3 || (len == 7 && is_edition_literal_diagnostic(&details)))
                || string("phase") != Some("profile")
                || string("code") != Some("unknown_edition")
                || string("path").is_none()
            {
                return Err(invalid(
                    "details",
                    "unknown_edition needs its profile diagnostic",
                ));
            }
        }
        Code::MissingDeclaration if document.stage == "call" => {
            if document.cause.is_some() {
                return Err(invalid("cause", "call selection refusal has no cause"));
            }
            let function = len == 1 && string("function").is_some();
            let claim = details.get("claim").is_some_and(|claim| {
                let Node::Object(claim_members) = claim.node() else {
                    return false;
                };
                let occurrence_is_valid = claim.get("occurrence").is_some_and(|occurrence| {
                    let Node::Object(members) = occurrence.node() else {
                        return false;
                    };
                    members.len() == 2
                        && occurrence.get("role").is_some_and(
                            |role| matches!(role.node(), Node::String(value) if !value.is_empty()),
                        )
                        && matches!(
                            occurrence.get("ordinal").map(|node| node.node()),
                            Some(Node::Number(number)) if number.text().parse::<u64>().is_ok()
                        )
                });
                claim_members.len() == 2
                    && claim.get("node").is_some_and(is_node_key_wire)
                    && occurrence_is_valid
            });
            if !function && !(len == 1 && claim) {
                return Err(invalid(
                    "details",
                    "call selection needs function or a closed claim",
                ));
            }
        }
        Code::UnsupportedConstruct if document.stage == "call" => {
            if document.cause.is_some() {
                return Err(invalid("cause", "call unsupported construct has no cause"));
            }
            let valid = (len == 1 && string("function").is_some())
                || (len == 1 && unsigned("position").is_some())
                || len == 0;
            if !valid {
                return Err(invalid(
                    "details",
                    "call unsupported construct needs function, position, or empty details",
                ));
            }
        }
        Code::InvalidRuntimeInput if document.stage == "call" => {
            let parameter = string("parameter");
            let position = unsigned("position");
            let argument_causes = [
                "invalid-value",
                "wrong-value-kind",
                "missing-member",
                "unknown-member",
                "duplicate-member",
                "wrong-role-mapping",
            ];
            let has_argument_details = {
                let constraint = string("constraint");
                let keyword = string("keyword");
                let bound = string("bound");
                position.is_some()
                    && string("path").is_some()
                    && ((len == 2 && constraint.is_none() && keyword.is_none() && bound.is_none())
                        || (len == 5
                            && constraint.is_some()
                            && matches!(keyword, Some("min" | "max"))
                            && bound.is_some()))
            };
            let cause = document.cause.as_deref();
            let source_not_supplied =
                cause == Some("missing-member") && len == 1 && string("field") == Some("sources");
            let object_environment = cause == Some("wrong-value-kind")
                && len == 2
                && string("object").is_some()
                && string("field").is_some();
            let argument =
                cause.is_some_and(|cause| argument_causes.contains(&cause)) && has_argument_details;
            let legacy_argument =
                cause.is_none() && len == 1 && (parameter.is_some() ^ position.is_some());
            if !(source_not_supplied || object_environment || argument || legacy_argument) {
                return Err(invalid(
                    "details",
                    "call refusal details do not match their cause",
                ));
            }
        }
        Code::ForeignReference if document.stage == "call" => {
            let Some(cause) = document.cause.as_deref() else {
                return Err(invalid("cause", "foreign_reference needs its cause"));
            };
            let position = unsigned("position");
            let valid_string = |name| string(name).is_some();
            let valid_key = |name| {
                let Some(node) = details.get(name) else {
                    return false;
                };
                let Node::Object(members) = node.node() else {
                    return false;
                };
                members.len() == 2
                    && matches!(
                        node.get("package").map(|value| value.node()),
                        Some(Node::String(_))
                    )
                    && matches!(
                        node.get("node").map(|value| value.node()),
                        Some(Node::String(_))
                    )
            };
            let valid_selection = || {
                let Some(node) = details.get("expected") else {
                    return false;
                };
                let Node::Object(members) = node.node() else {
                    return false;
                };
                members.len() == 1
                    && matches!(
                        node.get("identity").map(|value| value.node()),
                        Some(Node::String(_))
                    )
            };
            match cause {
                "foreign-model-selection" => {
                    let document_offer = valid_string("model_identity");
                    let population_offer = valid_key("population");
                    if len != 3
                        || position.is_none()
                        || document_offer == population_offer
                        || !valid_selection()
                    {
                        return Err(invalid(
                            "details",
                            "foreign-model-selection needs one offered selection and expected model",
                        ));
                    }
                }
                "foreign-type" => {
                    if len != 4
                        || position.is_none()
                        || !valid_string("member")
                        || !valid_key("type")
                    {
                        return Err(invalid(
                            "details",
                            "foreign-type needs position, member and type",
                        ));
                    }
                }
                "foreign-universe" => {
                    if len != 3
                        || position.is_none()
                        || !valid_string("required")
                        || !valid_string("supplied")
                    {
                        return Err(invalid(
                            "details",
                            "foreign-universe needs position, required and supplied",
                        ));
                    }
                }
                _ => return Err(invalid("cause", "unknown foreign_reference cause")),
            }
        }
        Code::RuntimeInvariant if document.stage == "call" => {
            if document.cause.as_deref() != Some("established-invariant-broken") {
                return Err(invalid(
                    "cause",
                    "runtime_invariant needs its catalog cause",
                ));
            }
            if len != 2 || string("stage").is_none() || string("invariant").is_none() {
                return Err(invalid(
                    "details",
                    "runtime_invariant needs stage and invariant",
                ));
            }
        }
        Code::InvalidRequest if document.stage == "request" && document.cause.is_some() => {
            return Err(invalid("cause", "invalid-request has no cause"));
        }
        _ => {}
    }
    Ok(())
}

/// FR-331's claim locus carries a structural NodeKey wire value.
#[implements("FR-267-AC-35")]
fn is_node_key_wire(root: NodeRef<'_>) -> bool {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        let Node::Object(members) = node.node() else {
            return false;
        };
        if members.len() != 3
            || !node.get("package").is_some_and(
                |package| matches!(package.node(), Node::String(value) if !value.is_empty()),
            )
            || !matches!(
                node.get("ordinal").map(|ordinal| ordinal.node()),
                Some(Node::Number(number)) if number.text().parse::<u64>().is_ok()
            )
        {
            return false;
        }
        let Some(path) = node.get("path") else {
            return false;
        };
        let Node::Array(segments) = path.node() else {
            return false;
        };
        let mut found_segment = false;
        for segment in segments {
            found_segment = true;
            match segment.node() {
                Node::String(value) if !value.is_empty() => {}
                Node::Object(_) => pending.push(segment),
                _ => return false,
            }
        }
        if !found_segment {
            return false;
        }
    }
    true
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ImportedCommandDetails {
    #[serde(rename = "path")]
    _path: String,
    #[serde(rename = "span")]
    _span: fsl_foundation::SourceCoordinates,
    #[serde(rename = "sourceIdentity", deserialize_with = "source_identity_uri")]
    _source_identity: String,
}

/// Keep the potentially deep deciding element in the canonical arena while
/// serde reads the fixed-depth `/2` envelope. The original node is validated
/// and retained separately; the placeholder is never exposed to consumers.
struct WitnessSplice<'d> {
    document: &'d Document,
    element: RefCell<Option<NodeRef<'d>>>,
    temporal: RefCell<Option<NodeRef<'d>>>,
}

/// Keep command details in the canonical arena while serde checks the fixed
/// envelope. The retained arena, rather than the placeholder, is public.
struct DetailSplice<'d>(&'d Document);

impl Encode for DetailSplice<'_> {
    #[ix_trace_rs::string_edge]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let root = self.0.root();
        let Node::Object(members) = root.node() else {
            return root.encode_into(writer);
        };
        writer.begin_object()?;
        for (name, member) in members {
            writer.name(name)?;
            if name == "details" {
                writer.begin_object()?;
                writer.end_object()?;
            } else {
                member.encode_into(writer)?;
            }
        }
        writer.end_object()
    }
}

impl Encode for WitnessSplice<'_> {
    #[implements("FR-356-AC-14")]
    #[ix_trace_rs::string_edge]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let root = self.document.root();
        let Node::Object(members) = root.node() else {
            return root.encode_into(writer);
        };
        writer.begin_object()?;
        for (name, member) in members {
            writer.name(name)?;
            if name == "disposition" {
                if let Node::Object(disposition) = member.node() {
                    writer.begin_object()?;
                    for (name, value) in disposition {
                        writer.name(name)?;
                        if name == "temporal" {
                            self.temporal.replace(Some(value));
                            writer.begin_object()?;
                            writer.end_object()?;
                        } else {
                            value.encode_into(writer)?;
                        }
                    }
                    writer.end_object()?;
                } else {
                    member.encode_into(writer)?;
                }
            } else if name == "witness" {
                if let Node::Object(witness) = member.node() {
                    writer.begin_object()?;
                    for (name, value) in witness {
                        writer.name(name)?;
                        if name == "deciding_element" {
                            self.element.replace(Some(value));
                            writer.begin_object()?;
                            writer.name("kind")?;
                            writer.string("boolean")?;
                            writer.name("value")?;
                            writer.bool(true)?;
                            writer.end_object()?;
                        } else {
                            value.encode_into(writer)?;
                        }
                    }
                    writer.end_object()?;
                } else {
                    member.encode_into(writer)?;
                }
            } else {
                member.encode_into(writer)?;
            }
        }
        writer.end_object()
    }
}

/// The clause-run document `bytes` holds, decoded as the one declared type and
/// written again, canonically.
#[cfg(test)]
pub(crate) fn reencode_clause_document(bytes: &[u8]) -> Vec<u8> {
    let document: ClauseRunDocument =
        serde_json::from_slice(bytes).expect("the declared type reads the writer's bytes");
    let json = serde_json::to_vec(&document).expect("the declared type writes");
    let parsed = filament_canonical::read(&json, u64::MAX).expect("canonical read");
    filament_canonical::to_vec(&parsed.root(), Limits::new(u64::MAX)).expect("canonical write")
}

/// Read the exact `/2` identifier before choosing the closed clause-run or
/// command-error shape. No other format is inferred from its payload.
#[ix_trace_rs::string_edge]
pub fn read_native_run_result(bytes: &[u8]) -> Result<NativeRunResult, NativeRunReadError> {
    read_native_run_result_bounded(bytes, NativeRunLimits::UNBOUNDED)
}

/// A strictly decoded diagnostic, without admitting the surrounding outcome payload.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OutcomeDiagnosticRead {
    code: String,
    #[serde(default, deserialize_with = "present")]
    cause: Option<Option<String>>,
    #[serde(default, deserialize_with = "present")]
    locus: Option<Option<RefusalLocus>>,
    message: String,
    #[serde(default, rename = "details", deserialize_with = "present")]
    _details: Option<Option<Box<RawValue>>>,
    #[serde(default, rename = "construct", deserialize_with = "present")]
    _construct: Option<String>,
    #[serde(default, rename = "declaration", deserialize_with = "present")]
    _declaration: Option<String>,
    #[serde(default, rename = "hint", deserialize_with = "present")]
    _hint: Option<String>,
    #[serde(default, rename = "label", deserialize_with = "present")]
    _label: Option<String>,
    #[serde(default, rename = "profile", deserialize_with = "present")]
    _profile: Option<String>,
    #[serde(default, rename = "text", deserialize_with = "present")]
    _text: Option<String>,
}

impl OutcomeDiagnosticRead {
    /// The diagnostic's catalog code, as written.
    pub fn code(&self) -> &str {
        &self.code
    }
    /// The diagnostic's cause, absent when written as null.
    pub fn cause(&self) -> Option<&str> {
        self.cause.as_ref().and_then(Option::as_deref)
    }
    /// The strictly decoded locus, absent when written as null.
    pub fn locus(&self) -> Option<&RefusalLocus> {
        self.locus.as_ref().and_then(Option::as_ref)
    }
    /// The original human-readable message.
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// Read only the diagnostics of `filament-outcome/1`, under explicit input
/// and working-byte bounds. Loci use the same closed decoder as native results.
/// This does not validate or admit items, results, registry or other payloads,
/// and does not construct an admitted [`crate::OutcomeDocument`].
///
/// # Errors
/// Existing codec errors identify malformed format/diagnostic/locus data or
/// an exhausted reader bound. No partial diagnostic list is returned.
#[ix_trace_rs::string_edge]
pub fn read_outcome_diagnostics(
    bytes: &[u8],
    limits: NativeRunLimits,
) -> Result<Vec<OutcomeDiagnosticRead>, NativeRunReadError> {
    let mut budget = WorkingBudget::new(limits.max_working_bytes);
    let tree =
        match filament_canonical::read_with_reservation(bytes, limits.max_input_bytes, &mut budget)
        {
            Err(filament_canonical::ReadError::ReservationDenied { .. }) => {
                return Err(budget.denied());
            }
            other => other?,
        };
    let root = tree.root();
    let format = root
        .get("format")
        .and_then(|node| match node.node() {
            Node::String(value) => Some(value),
            _ => None,
        })
        .unwrap_or("<missing>");
    if format != crate::outcome::OUTCOME_FORMAT {
        return Err(NativeRunReadError::UnsupportedFormat(format.to_owned()));
    }
    let diagnostics = root.get("diagnostics").ok_or(NativeRunReadError::Invalid {
        member: "diagnostics",
        reason: "a diagnostic array is required",
    })?;
    let Node::Array(entries) = diagnostics.node() else {
        return Err(NativeRunReadError::Invalid {
            member: "diagnostics",
            reason: "a diagnostic array is required",
        });
    };
    let count = entries.len();
    budget.charge(
        u64::try_from(entries.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(
                u64::try_from(core::mem::size_of::<OutcomeDiagnosticRead>()).unwrap_or(u64::MAX),
            ),
    )?;
    let mut decoded = Vec::new();
    decoded
        .try_reserve_exact(count)
        .map_err(|_| NativeRunReadError::Allocation {
            member: "diagnostics",
            requested: count,
        })?;
    for (index, entry) in entries.enumerate() {
        let details = entry.get("details");
        if !details.is_some_and(|details| matches!(details.node(), Node::Object(_) | Node::Null)) {
            return Err(NativeRunReadError::Invalid {
                member: "diagnostics.details",
                reason: "an object or null is required",
            });
        }
        let encoded = budget
            .canonical(&entry)
            .map_err(|_| budget.copy_failure("diagnostics", "cannot copy a diagnostic"))?;
        budget.charge(u64::try_from(encoded.len()).unwrap_or(u64::MAX))?;
        let diagnostic: OutcomeDiagnosticRead =
            read_typed(&encoded).map_err(|error| match error {
                NativeRunReadError::MalformedMember { member, source } => {
                    NativeRunReadError::MalformedMember {
                        member: format!("diagnostics[{index}].{member}"),
                        source,
                    }
                }
                other => other,
            })?;
        if diagnostic.cause.is_none() || diagnostic.locus.is_none() || diagnostic._details.is_none()
        {
            return Err(NativeRunReadError::Invalid {
                member: "diagnostics",
                reason: "cause, details and locus must be present, possibly null",
            });
        }
        if let Some(locus) = diagnostic.locus() {
            validate_refusal_locus(locus).map_err(|error| match error {
                NativeRunReadError::Invalid { reason, .. } => NativeRunReadError::Invalid {
                    member: "diagnostics.locus",
                    reason,
                },
                other => other,
            })?;
        }
        decoded.push(diagnostic);
    }
    Ok(decoded)
}

/// FR-535: [`read_native_run_result`] under the caller's encoded-input and
/// working-byte bounds. An over-long input is refused before it is decoded;
/// a growth past the working bound is refused before it happens, with no
/// partial result.
#[implements("FR-267-AC-17", "FR-356-AC-14")]
#[ix_trace_rs::string_edge]
pub fn read_native_run_result_bounded(
    bytes: &[u8],
    limits: NativeRunLimits,
) -> Result<NativeRunResult, NativeRunReadError> {
    let mut budget = WorkingBudget::new(limits.max_working_bytes);
    let tree = label::open_tree(bytes, limits, &mut budget)?;
    let root = tree.root();
    let found = label::root_label(&tree);
    let format = found.as_str();
    if WireFormat::RunResult.admit(format).is_err() {
        return Err(NativeRunReadError::UnsupportedFormat(found));
    }
    // FSpec FR-352: the two record forms are told apart by which of
    // `analysis` and `disposition` is present, never by other content.
    if root.get("analysis").is_some() {
        if root.get("disposition").is_some() {
            return Err(NativeRunReadError::Invalid {
                member: "disposition",
                reason: "a protocol-analysis record carries no disposition",
            });
        }
        budget.charge(u64::try_from(bytes.len()).unwrap_or(u64::MAX))?;
        return ProtocolAnalysisRecord::read(bytes)
            .map(|record| NativeRunResult::ProtocolAnalysis(Box::new(record)));
    }
    let command_shape = root.get("stage").is_some() || root.get("details").is_some();
    if !command_shape
        && (root.get("disposition").is_some()
            || root.get("usage").is_some()
            || root.get("witness").is_some())
    {
        if root.get("disposition").is_none() {
            return Err(NativeRunReadError::Invalid {
                member: "disposition",
                reason: "clause-run document needs its disposition",
            });
        }
        let splice = WitnessSplice {
            document: &tree,
            element: RefCell::new(None),
            temporal: RefCell::new(None),
        };
        let shallow = budget
            .canonical(&splice)
            .map_err(|_| budget.copy_failure("witness", "cannot traverse witness document"))?;
        budget.charge(u64::try_from(shallow.len()).unwrap_or(u64::MAX))?;
        validate_extraction(root.get("extraction"))?;
        let document: ClauseRunDocument = read_typed(&shallow)?;
        if let Some(limits) = &document.limits {
            let value = &limits.max_candidates;
            if !value.parse::<u64>().ok().is_some_and(|count| {
                (1..=9_007_199_254_740_991).contains(&count) && count.to_string() == *value
            }) {
                return Err(NativeRunReadError::Invalid {
                    member: "limits.expansion.max_candidates",
                    reason: "a canonical positive Count string",
                });
            }
        }
        let deciding_element = splice
            .element
            .into_inner()
            .map(|node| {
                crate::result::validate_state_element(node).map_err(NativeRunReadError::Witness)?;
                budget.canonical(&node).map_err(|_| {
                    budget.copy_failure(
                        "witness.deciding_element",
                        "cannot retain canonical deciding element",
                    )
                })
            })
            .transpose()?;
        if let Some(ledger) = &document.ledger {
            let invalid = |_| NativeRunReadError::Invalid {
                member: "ledger",
                reason: "a closed filament.progress-ledger/1 document",
            };
            let bytes = serde_json::to_vec(ledger).map_err(|error| invalid(error.to_string()))?;
            super::clause::read_ledger(&bytes).map_err(|error| invalid(error.to_string()))?;
        }
        if let Some(value) = splice.temporal.into_inner() {
            let record = temporal::decode_native(value, &mut budget)?;
            let counterexample = match &record {
                TemporalRecord::Violated { counterexample, .. }
                | TemporalRecord::Undefined { counterexample, .. } => Some(counterexample),
                _ => None,
            };
            if counterexample.is_some_and(|counterexample| {
                counterexample.is_model() != document.limits.is_some()
            }) {
                return Err(NativeRunReadError::Invalid {
                    member: "disposition.temporal.counterexample.trace",
                    reason: "counterexample arm must match the model limits context",
                });
            }
            temporal::validate_temporal(
                &document.disposition,
                &record,
                &document.basis,
                document.witness.is_some(),
            )?;
            validate_limit_outcome(document.disposition.outcome.as_ref())?;
            let claim = validate_run_identity(&document)?;
            return Ok(NativeRunResult::Clause(Box::new(ClauseRunRecord(
                document,
                deciding_element,
                None,
                Some(record),
                claim,
            ))));
        }
        if document.basis.is_decisive() != document.witness.is_some() {
            return Err(NativeRunReadError::Invalid {
                member: "witness",
                reason: "presence disagrees with basis",
            });
        }
        if let Some(witness) = &document.witness {
            witness.validate_state()?;
        }
        validate_disposition(&document.disposition)?;
        validate_limit_outcome(document.disposition.outcome.as_ref())?;
        let frame_witness = document
            .disposition
            .refusal
            .as_ref()
            .and_then(|refusal| refusal.frame_witness.as_ref())
            .map(FrameWitnessRecord::typed)
            .transpose()?;
        if frame_witness.is_some()
            && (!matches!(document.basis, SettlementBasis::ClosedScope)
                || document.witness.is_some())
        {
            return Err(NativeRunReadError::Invalid {
                member: "basis",
                reason: "frame violation requires closed scope without a separating witness",
            });
        }
        if matches!(
            document.disposition.category,
            Category::Success | Category::Violation
        ) != document.disposition.truth.is_some()
        {
            return Err(NativeRunReadError::Invalid {
                member: "truth",
                reason: "presence disagrees with category",
            });
        }
        let verdict = matches!(
            document.disposition.category,
            Category::Success | Category::Violation
        );
        if (verdict
            && !matches!(
                document.basis,
                SettlementBasis::ClosedScope
                    | SettlementBasis::DecisiveWitness
                    | SettlementBasis::DecisiveCounterexample
            ))
            || (!verdict && !matches!(document.basis, SettlementBasis::Unavailable))
        {
            return Err(NativeRunReadError::Invalid {
                member: "basis",
                reason: "basis disagrees with disposition",
            });
        }
        let claim = validate_run_identity(&document)?;
        Ok(NativeRunResult::Clause(Box::new(ClauseRunRecord(
            document,
            deciding_element,
            frame_witness,
            None,
            claim,
        ))))
    } else {
        let shallow = budget.canonical(&DetailSplice(&tree)).map_err(|_| {
            budget.copy_failure("details", "cannot traverse command-error document")
        })?;
        budget.charge(u64::try_from(shallow.len()).unwrap_or(u64::MAX))?;
        let document: CommandErrorRead = read_typed(&shallow)?;
        if document.format != format {
            return Err(NativeRunReadError::UnsupportedFormat(document.format));
        }
        if !matches!(document.basis, SettlementBasis::Unavailable) {
            return Err(NativeRunReadError::Invalid {
                member: "basis",
                reason: "command errors use unavailable",
            });
        }
        let details = root.get("details").ok_or(NativeRunReadError::Invalid {
            member: "details",
            reason: "expected an object",
        })?;
        let Some(code) = Code::from_code(&document.code) else {
            return Err(NativeRunReadError::Invalid {
                member: "code",
                reason: "unknown catalog code",
            });
        };
        validate_command_details(&document, details, code, &mut budget)?;
        Ok(NativeRunResult::CommandError(Box::new(CommandErrorRecord(
            document, tree,
        ))))
    }
}

#[cfg(test)]
mod family_incomplete_call_wire_tests {
    use super::{
        read_native_run_result, write_clause_run_result, NativeRunOutcome, NativeRunResult,
    };
    use crate::proof_result::SettlementBasis;
    use crate::spine::{
        CallIncomplete, CallOutcome, CallRefusal, ClauseDisposition, ClauseRunReport,
        ClauseRunUsage,
    };
    use filament_exact::{ChargePoint, Incomplete, LimitKind};
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_foundation::semantic_incomplete::SemanticIncomplete;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    fn report(disposition: ClauseDisposition) -> ClauseRunReport {
        ClauseRunReport {
            binding: None,
            disposition,
            usage: ClauseRunUsage::default(),
            basis: SettlementBasis::Unavailable,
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
        }
    }

    #[test]
    #[trace("FR-644-AC-7")]
    fn public_disposition_changes_include_refusal_fields_and_ignore_usage() {
        use crate::spine::IdentityEncodingRefusal as EncodingRefusal;
        use crate::spine::TemporalTraceRefusal;
        use fsl_foundation::diagnostic::LimitExceeded;
        let refused = |bound, actual| {
            report(ClauseDisposition::TemporalRefusal(
                TemporalTraceRefusal::Encoding(EncodingRefusal::Limit(LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    bound,
                    actual,
                ))),
            ))
        };
        let before = refused(9, 10);
        let mut usage_only = refused(9, 10);
        usage_only.usage.trace_positions = 3;
        usage_only.usage.evaluation_admissions = 7;
        assert!(
            super::same_clause_run_disposition(&before, &usage_only, None)
                .expect("valid public reports")
        );
        let changed = refused(10, 11);
        assert!(!super::same_clause_run_disposition(&before, &changed, None)
            .expect("valid public refusal fields"));
        let before_wire: serde_json::Value = serde_json::from_slice(
            &write_clause_run_result(&before).expect("public before report"),
        )
        .expect("native JSON");
        let after_wire: serde_json::Value = serde_json::from_slice(
            &write_clause_run_result(&changed).expect("public after report"),
        )
        .expect("native JSON");
        assert_eq!(
            before_wire["disposition"]["outcome"]["fields"]["bound"],
            "9"
        );
        assert_eq!(
            after_wire["disposition"]["outcome"]["fields"]["bound"],
            "10"
        );
        assert_eq!(
            before_wire["disposition"]["category"],
            after_wire["disposition"]["category"]
        );
    }

    #[test]
    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    fn identity_encoding_refusals_keep_resource_fields_in_native_results() {
        use crate::spine::IdentityEncodingRefusal as EncodingRefusal;
        use crate::spine::TemporalTraceRefusal;
        use fsl_foundation::diagnostic::LimitExceeded;
        let cases = [
            (
                EncodingRefusal::Limit(LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    9,
                    10,
                )),
                "stage_limit_exceeded",
                "input-bytes-exceeded",
                serde_json::json!({"kind":"input-bytes-exceeded", "bound":"9", "actual":"10", "setting":"identity.input_bytes"}),
            ),
            (
                EncodingRefusal::Allocation { requested: 4096 },
                "resource_exhausted",
                "allocation-failed",
                serde_json::json!({"requested":"4096"}),
            ),
        ];
        for (error, code, cause, fields) in cases {
            let bytes = write_clause_run_result(&report(ClauseDisposition::TemporalRefusal(
                TemporalTraceRefusal::Encoding(error),
            )))
            .expect("a resource refusal writes");
            let value: serde_json::Value = serde_json::from_slice(&bytes).expect("native JSON");
            assert_eq!(value["disposition"]["outcome"]["code"], code);
            assert_eq!(value["disposition"]["outcome"]["cause"], cause);
            assert_eq!(value["disposition"]["outcome"]["fields"], fields);
            assert_eq!(value["disposition"]["outcome"]["kind"], "refused");
            assert!(value["disposition"].get("refusal").is_none());
            let read = read_native_run_result(&bytes)
                .expect("the strict native reader accepts the typed resource outcome");
            assert!(matches!(read, NativeRunResult::Clause(_)));
        }
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn call_wire_round_trip_keeps_semantic_cause_distinct_from_meter_limit() {
        let cause = SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        };
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(
            CallOutcome::FamilyIncomplete(cause),
        )))
        .expect("the call writer emits the semantic-incomplete outcome");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes)
            .expect("the strict reader accepts the call writer's semantic-incomplete row")
        else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::FamilyIncomplete {
                code: "unavailable_observation",
                cause: "missing-required-valuation",
                fields: None,
                occurrence_index: Some(2),
                value_path: None,
            })
        ));
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn family_incomplete_keeps_meter_incomplete_and_refusal_siblings_distinct() {
        let incomplete = CallOutcome::Incomplete(CallIncomplete {
            record: Incomplete {
                limit_kind: LimitKind::WorkUnits,
                limit: 1,
                consumed: 1,
                next_charge: filament_exact::Integer::from(1_u64),
                charge_point: ChargePoint::FunctionCall,
            },
            location: None,
        });
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(incomplete)))
            .expect("the meter-incomplete writer remains available");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).unwrap() else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::Incomplete {
                limit: "work_units",
                value: Some("1"),
                setting: Some("accounting.work_units"),
            })
        ));

        let refused = CallOutcome::Refused(CallRefusal::Family {
            code: CatalogCode::new("wrong_snapshot", "wrong-anchor"),
            location: None,
        });
        let bytes = write_clause_run_result(&report(ClauseDisposition::Evaluate(refused)))
            .expect("the refusal writer remains available");
        let NativeRunResult::Clause(record) = read_native_run_result(&bytes).unwrap() else {
            panic!("a clause result")
        };
        assert!(matches!(
            record.outcome(),
            Some(NativeRunOutcome::Refused {
                code: "wrong_snapshot",
                cause: "wrong-anchor",
                fields: None,
                ..
            })
        ));
    }
}

impl Disposition {
    #[implements("FR-531-AC-69")]
    #[implements("FR-267-AC-14")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn of(
        value: &ClauseDisposition,
        counterexample: Option<&crate::ClauseRunCounterexample>,
        selection: Option<&super::ClauseRunSelection>,
        refused_at: Option<u64>,
        mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    ) -> Result<Self, NativeRunResultError> {
        let mut result = Self::new(value.stage(), Category::of(value.category()), None);
        result.truth = value.truth();
        match value.semantic() {
            ClauseDisposition::ConsumingSlot { .. } => {
                unreachable!("semantic strips slot wrappers")
            }
            ClauseDisposition::UseSource { failure, .. } => {
                let catalog = failure.catalog_code();
                result.refusal = Some(RefusalRecord::new(catalog.code(), Some(catalog.cause())));
            }
            ClauseDisposition::Compile(refusal) => {
                let mut record = RefusalRecord::new(refusal.code().as_str(), refusal.cause());
                record.locus = refusal.region().map(|region| {
                    RefusalLocus::from(crate::outcome::OutcomeLocus::from(&Locus::Region(
                        region.clone(),
                    )))
                });
                let mut source: &super::CompileRefusal = refusal.as_ref();
                while let super::CompileRefusal::Dependency { refusal, .. } = source {
                    source = refusal.as_ref();
                }
                if let Some(fields) = source.fields() {
                    record = record.fields(fields);
                }
                if let super::CompileRefusal::Limit(limit) = source {
                    record.locus = limit
                        .locus()
                        .map(|locus| RefusalLocus::from(crate::outcome::OutcomeLocus::from(locus)));
                }
                result.refusal = Some(record);
            }
            ClauseDisposition::UnknownLanguage { language } => {
                result.refusal = Some(
                    RefusalRecord::new(Code::UnknownLanguage.as_str(), None)
                        .fields(BTreeMap::from([("language", language.clone())])),
                );
            }
            ClauseDisposition::ExtractionClauseCount { actual } => {
                result.refusal = Some(
                    RefusalRecord::new(Code::ExtractionClauseCount.as_str(), None)
                        .fields(BTreeMap::from([("actual", actual.to_string())])),
                );
            }
            ClauseDisposition::MissingName { name } => {
                result.refusal = Some(
                    RefusalRecord::new(Code::MissingDeclaration.as_str(), Some("missing-name"))
                        .fields(BTreeMap::from([("name", name.clone())])),
                );
            }
            ClauseDisposition::NotAPredicate {
                name,
                actual,
                result_type_locus,
            } => {
                let mut refusal =
                    RefusalRecord::new(Code::IllTyped.as_str(), Some("type-mismatch"))
                        .fields(BTreeMap::from([("name", name.clone())]));
                refusal.message = Some(format!(
                    "function `{name}` returns `{actual}`; a claim selection needs a function whose result is `Boolean`"
                ));
                refusal.locus = result_type_locus.as_ref().map(|(file, span)| {
                    RefusalLocus::Located(Located::Native {
                        file: file.clone(),
                        span: RunSpan::from(*span),
                    })
                });
                result.refusal = Some(refusal);
            }
            ClauseDisposition::PackageAdmission(failure) => {
                let (filament_eval::CallAdmissionFailure::Refused(admission)
                | filament_eval::CallAdmissionFailure::Incomplete(admission)) = failure.as_ref();
                let record = &admission.record;
                result.refusal = Some(
                    RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                        .fields(record.fields.clone()),
                );
            }
            ClauseDisposition::Admit(failure) => match failure {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    let refusal =
                        RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                            .fields(record.fields.clone());
                    result.refusal = Some(refusal);
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                }
            },
            ClauseDisposition::SnapshotAdmission {
                failure,
                document,
                path,
            } => match failure {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    let mut refusal =
                        RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                            .fields(record.fields.clone());
                    refusal.locus =
                        crate::outcome::snapshot_admission_locus(record, document, path.as_deref())
                            .map(RefusalLocus::from);
                    result.refusal = Some(refusal);
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                }
            },
            ClauseDisposition::ArgumentRefusal(refusal) => {
                if let super::RunRefusal::Fault(fault) = refusal.as_ref() {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                    return Ok(result);
                }
                let cause = match refusal.as_ref() {
                    super::RunRefusal::SourceEnum(error) => {
                        super::RunRefusal::source_enum_cause(error)
                    }
                    super::RunRefusal::ReferenceCatalog(error) => {
                        super::run_value::catalog_error_cause(error)
                    }
                    super::RunRefusal::Reference(error) => {
                        super::run_value::reference_error_cause(error)
                    }
                    super::RunRefusal::Compile(compile) => compile.cause(),
                    super::RunRefusal::DanglingReference { .. } => {
                        Some("absent-target-in-complete-population")
                    }
                    super::RunRefusal::Fault(_) => None,
                    super::RunRefusal::SourceNotSupplied { .. } => Some("missing-member"),
                    super::RunRefusal::Argument { defect, .. } => Some(defect.cause),
                    super::RunRefusal::UnsupportedParameter { .. }
                    | super::RunRefusal::PackageProjection(_) => Some("unsupported-feature"),
                    super::RunRefusal::MissingDeclaration { .. }
                    | super::RunRefusal::RunTokenExhausted
                    | super::RunRefusal::UnsupportedResult { .. }
                    | super::RunRefusal::UnknownParameter { .. }
                    | super::RunRefusal::DuplicateArgument { .. }
                    | super::RunRefusal::UnboundParameter { .. }
                    | super::RunRefusal::WrongValueKind { .. }
                    | super::RunRefusal::Admission { .. }
                    | super::RunRefusal::UnsupportedHelper(_)
                    | super::RunRefusal::PrepareLimit(_)
                    | super::RunRefusal::RelationshipRequest { .. }
                    | super::RunRefusal::Cancelled(_) => None,
                    super::RunRefusal::Unsupported(entry) => Some(entry.catalog_code().cause()),
                    super::RunRefusal::Supplied(stop) => fsl_eval::value::supplied_stop_cause(stop),
                    super::RunRefusal::ObjectEnvironment(record) => Some(record.catalog.cause()),
                    super::RunRefusal::PopulationIncomplete { .. } => {
                        Some("insufficient-next-charge")
                    }
                    super::RunRefusal::Storage { failure, .. } => membership_failure_cause(failure),
                };
                let mut record = RefusalRecord::new(refusal.code().as_str(), cause);
                match refusal.as_ref() {
                    super::RunRefusal::SourceEnum(error) => {
                        let fields: BTreeMap<&'static str, String> = match error.as_ref() {
                            fsl_package::SourceEnumCatalogError::Native(error) => {
                                let mut fields = BTreeMap::new();
                                if let Some(denied) = error.denied() {
                                    fields.insert("kind", format!("{:?}", denied.kind));
                                    fields.insert("amount", denied.amount.to_string());
                                }
                                if let Some(bound) = error.configured_bound() {
                                    fields.insert("configured_bound", bound.to_string());
                                }
                                if let Some(locus) = error.locus() {
                                    fields.insert("locus", format!("{locus:?}"));
                                }
                                fields
                            }
                            fsl_package::SourceEnumCatalogError::UnsupportedSourceScope(scope) => {
                                BTreeMap::from([
                                    (
                                        "declaration",
                                        serde_json::to_string(scope.declaration()).expect(
                                            "admitted enum declaration metadata serializes",
                                        ),
                                    ),
                                    (
                                        "qualified_declaration",
                                        serde_json::to_string(scope.qualified_declaration())
                                            .expect("qualified enum declaration text serializes"),
                                    ),
                                ])
                            }
                            fsl_package::SourceEnumCatalogError::Allocation
                            | fsl_package::SourceEnumCatalogError::InvalidJoinedInvariant {
                                ..
                            }
                            | fsl_package::SourceEnumCatalogError::ConflictingMember { .. }
                            | fsl_package::SourceEnumCatalogError::MissingNativePermission
                            | fsl_package::SourceEnumCatalogError::MissingIdentityWitness => {
                                BTreeMap::new()
                            }
                        };
                        if !fields.is_empty() {
                            record = record.fields(fields);
                        }
                    }
                    super::RunRefusal::ReferenceCatalog(error) => {
                        if let fsl_package::ReferenceCatalogError::Denied(denial) = error.as_ref() {
                            record = record.fields(BTreeMap::from([
                                ("kind", format!("{:?}", denial.kind)),
                                ("amount", denial.amount.to_string()),
                            ]));
                        }
                    }
                    super::RunRefusal::Reference(error) => {
                        let fields = match error.as_ref() {
                            crate::reference_codec::ReferenceCodecError::Normalization {
                                cause,
                                ..
                            } => {
                                fsl_semantics::model::observation::normalization_limit_record(cause)
                                    .fields
                            }
                            crate::reference_codec::ReferenceCodecError::Native {
                                cause, ..
                            } => match cause {
                                fsl_semantics::model::observation::AdmissionFailure::Refused(
                                    admission,
                                )
                                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(
                                    admission,
                                ) => admission.fields.clone(),
                                fsl_semantics::model::observation::AdmissionFailure::Fault(_) => {
                                    BTreeMap::new()
                                }
                            },
                            crate::reference_codec::ReferenceCodecError::HelperUnavailable {
                                ..
                            }
                            | crate::reference_codec::ReferenceCodecError::IdentityCopy {
                                ..
                            }
                            | crate::reference_codec::ReferenceCodecError::Universe { .. }
                            | crate::reference_codec::ReferenceCodecError::Transition { .. }
                            | crate::reference_codec::ReferenceCodecError::Refused { .. }
                            | crate::reference_codec::ReferenceCodecError::Key { .. } => {
                                BTreeMap::new()
                            }
                        };
                        let mut fields = fields;
                        if let Some((helper, tracking)) =
                            super::run_value::reference_helper_details(error)
                        {
                            fields.insert("helper", helper.to_owned());
                            fields.insert("tracking", tracking.to_owned());
                        }
                        fields.insert(
                            "path",
                            super::run_value::reference_error_pointer(error).to_owned(),
                        );
                        record = record.fields(fields);
                    }
                    super::RunRefusal::Compile(compile) => {
                        record.locus = compile.region().map(|region| {
                            RefusalLocus::from(crate::outcome::OutcomeLocus::from(&Locus::Region(
                                region.clone(),
                            )))
                        });
                    }
                    super::RunRefusal::MissingDeclaration { function }
                    | super::RunRefusal::UnsupportedResult { function } => {
                        record = record.fields(BTreeMap::from([("function", function.clone())]));
                    }
                    super::RunRefusal::UnknownParameter { parameter }
                    | super::RunRefusal::DuplicateArgument { parameter }
                    | super::RunRefusal::UnboundParameter { parameter } => {
                        record = record.fields(BTreeMap::from([("parameter", parameter.clone())]));
                    }
                    super::RunRefusal::Argument { position, defect } => {
                        let mut fields = BTreeMap::from([
                            ("position", position.to_string()),
                            ("path", defect.path.clone()),
                        ]);
                        if let Some(violated) = &defect.unit_bound {
                            fields.insert("constraint", violated.constraint.clone());
                            fields.insert("keyword", violated.keyword.to_owned());
                            fields.insert("bound", violated.bound.clone());
                        }
                        record = record.fields(fields);
                    }
                    super::RunRefusal::WrongValueKind { position }
                    | super::RunRefusal::UnsupportedParameter { position } => {
                        record =
                            record.fields(BTreeMap::from([("position", position.to_string())]));
                    }
                    super::RunRefusal::Admission { position, refusal } => {
                        let mut fields = BTreeMap::from([("position", position.to_string())]);
                        match &refusal.cause {
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignModelSelection {
                                actual,
                                expected,
                            } => match actual {
                                fsl_semantics::model::refusal::OfferedSelection::Document(
                                    model_identity,
                                ) => {
                                    fields.insert("model_identity", model_identity.clone());
                                    fields.insert("expected", format_model_selection(expected));
                                }
                                fsl_semantics::model::refusal::OfferedSelection::Population(
                                    population,
                                ) => {
                                    fields.insert("population", format_declaration_key(population));
                                    fields.insert("expected", format_model_selection(expected));
                                }
                            },
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignType {
                                member,
                                type_name,
                            } => {
                                fields.insert("member", member.clone());
                                fields.insert("type", format_declaration_key(type_name));
                            }
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignUniverse {
                                actual,
                                expected,
                            } => {
                                fields.insert(
                                    "required",
                                    expected.root_type().to_string(),
                                );
                                fields.insert("supplied", actual.to_string());
                            }
                            _ => {}
                        }
                        record = record.fields(fields);
                    }
                    super::RunRefusal::DanglingReference { position }
                    | super::RunRefusal::Storage { position, .. } => {
                        record =
                            record.fields(BTreeMap::from([("position", position.to_string())]));
                    }
                    super::RunRefusal::ObjectEnvironment(admission) => {
                        record = record.fields(admission.fields.clone());
                    }
                    super::RunRefusal::PopulationIncomplete {
                        position,
                        incomplete,
                    } => {
                        record = record.fields(BTreeMap::from([
                            ("position", position.to_string()),
                            ("limit_kind", incomplete.limit_kind.as_str().to_owned()),
                            ("limit", incomplete.limit.to_string()),
                            ("setting", incomplete.limit_kind.setting().name().to_owned()),
                            ("consumed", incomplete.consumed.to_string()),
                            ("next_charge", incomplete.next_charge.to_string()),
                            ("charge_point", incomplete.charge_point.as_str().to_owned()),
                        ]));
                    }
                    super::RunRefusal::SourceNotSupplied { .. } => {
                        record = record.fields(BTreeMap::from([("field", "sources".to_owned())]));
                    }
                    super::RunRefusal::RelationshipRequest { member } => {
                        record = record.fields(BTreeMap::from([("path", member.clone())]));
                    }
                    super::RunRefusal::PackageProjection(view) => {
                        let mut fields = BTreeMap::from([
                            ("package", view.package().to_owned()),
                            ("reason", view.reason().name()),
                        ]);
                        if let Some(key) = view.locus().key() {
                            fields.insert("node", key.to_string());
                        }
                        record = record.fields(fields);
                    }
                    super::RunRefusal::Unsupported(entry) => {
                        let payload = entry.payload();
                        let mut fields = BTreeMap::from([("backend", payload.backend.to_owned())]);
                        if let Some(construct) = payload.construct {
                            fields.insert("construct", construct.to_owned());
                        }
                        if let Some(name) = payload.construct_name {
                            fields.insert("construct_name", name);
                        }
                        if let Some(location) = payload.location {
                            // The wire's own location form, as compact JSON.
                            if let Ok(text) = serde_json::to_string(&CallLocation::from(location)) {
                                fields.insert("location", text);
                            }
                        }
                        record = record.fields(fields);
                    }
                    super::RunRefusal::PrepareLimit(limit) => {
                        record = record.fields(BTreeMap::from([
                            ("setting", limit.setting.name().to_owned()),
                            ("bound", limit.bound.to_string()),
                            ("actual", limit.actual.to_string()),
                        ]));
                    }
                    super::RunRefusal::Fault(_)
                    | super::RunRefusal::RunTokenExhausted
                    | super::RunRefusal::Cancelled(_)
                    | super::RunRefusal::Supplied(_)
                    | super::RunRefusal::UnsupportedHelper(_) => {}
                }
                result.refusal = Some(record);
            }
            ClauseDisposition::Evaluate(outcome) => match outcome {
                CallOutcome::Completed(CallValue::Boolean(value)) => {
                    result.outcome = Some(Outcome::Completed {
                        value: OutcomeValue::Boolean { value: *value },
                    });
                }
                CallOutcome::Completed(CallValue::Integer(value)) => {
                    result.outcome = Some(Outcome::Completed {
                        value: OutcomeValue::Integer {
                            decimal: value.to_string(),
                        },
                    });
                }
                CallOutcome::Completed(CallValue::Reference(_) | CallValue::Written(_)) => {
                    result.category = Category::InternalFailure;
                    result.internal_fault = Some(InternalFault::new(
                        "native-result",
                        "clause-completes-reference",
                    ));
                }
                CallOutcome::Refused(refusal) => {
                    result.outcome = Some(match refusal {
                        CallRefusal::Record {
                            code,
                            fields,
                            locus,
                            location,
                        } => Outcome::Refused {
                            code: code.code().to_owned(),
                            cause: code.cause().to_owned(),
                            fields: Some(wire::text_fields(fields)),
                            locus: locus.as_ref().map(|locus| CallLocusRecord {
                                file: locus.file.clone(),
                                span: RunSpan::from(locus.span),
                            }),
                            location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                        },
                        CallRefusal::Family { code, location } => Outcome::Refused {
                            code: code.code().to_owned(),
                            cause: code.cause().to_owned(),
                            fields: None,
                            locus: None,
                            location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                        },
                    });
                }
                CallOutcome::Undefined { reason, .. } => {
                    result.outcome = Some(Outcome::undefined(reason));
                }
                CallOutcome::Incomplete(incomplete) => {
                    result.outcome = Some(Outcome::metered(&incomplete.record));
                }
                CallOutcome::FamilyIncomplete(cause) => {
                    let fields = cause
                        .projected_fields()
                        .map_err(NativeRunResultError::IncompleteProjection)?
                        .map(|fields| {
                            let owner = output_owner
                                .as_deref_mut()
                                .ok_or(crate::CauseCodecError::OutputAdmissionUnavailable)?;
                            crate::projected_fields_json(fields, owner)
                        })
                        .transpose()
                        .map_err(NativeRunResultError::Witness)?;
                    let value_path = cause
                        .source_value_path()
                        .map(|path| {
                            crate::runtime_value_path_json(path, output_owner.as_deref_mut())
                        })
                        .transpose()?;
                    result.outcome = Some(Outcome::FamilyIncomplete {
                        code: cause.code.clone(),
                        cause: cause.cause.clone(),
                        fields,
                        occurrence_index: cause.occurrence_index,
                        value_path,
                    });
                }
                CallOutcome::RelationshipIncomplete(_) => {
                    result.outcome = Some(Outcome::incomplete("relationship-correlation"));
                }
                CallOutcome::RelationshipLimit(limit) => {
                    result.outcome = Some(Outcome::incomplete(limit));
                }
            },
            ClauseDisposition::FrameViolation(witness) => {
                let mut record = RefusalRecord::new(witness.code.as_str(), Some(witness.cause));
                record.frame_witness = Some(FrameWitnessRecord::from(witness.as_ref()));
                result.refusal = Some(record);
            }
            ClauseDisposition::OperationContractViolation(witness) => {
                result.outcome = Some(Outcome::Completed {
                    value: OutcomeValue::Boolean { value: false },
                });
                result.operation_contract = Some(OperationContract::from(witness));
            }
            ClauseDisposition::EvaluateFault(fault) => {
                result.internal_fault = Some(InternalFault::new(fault.stage(), fault.invariant()));
            }
            // A valuation is read by the TL cross-evaluation (FR-931), never
            // written as a clause-run result.
            ClauseDisposition::TemporalValuation(_) => {
                result.internal_fault = Some(InternalFault::new(
                    "clause-run",
                    "a-valuation-is-not-a-clause-run-result",
                ));
            }
            ClauseDisposition::Temporal(verdict) => {
                let (wire, outcome) =
                    temporal::verdict_wire(verdict, counterexample, output_owner.as_deref_mut())?;
                // FR-267: an `Undefined` that is a violation does not hold.
                if matches!(wire, temporal::TemporalWire::Undefined { .. }) {
                    result.truth = Some(false);
                }
                result.temporal = Some(serde_json::to_value(wire)?);
                result.outcome = outcome;
            }
            ClauseDisposition::TemporalRefusal(
                super::TemporalTraceRefusal::NativeConstruction(
                    super::NativeConstructionFailure::Allocation {
                        requested,
                        location,
                    },
                ),
            ) => {
                let fields = BTreeMap::from([("requested", requested.to_string())]);
                let code = fsl_foundation::diagnostic::ALLOCATION_FAILED;
                result.outcome = Some(Outcome::Refused {
                    code: code.code().to_owned(),
                    cause: code.cause().to_owned(),
                    fields: Some(wire::text_fields(&fields)),
                    locus: None,
                    location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                });
            }
            ClauseDisposition::TemporalRefusal(refusal) => match temporal::refusal_wire(refusal) {
                Some((wire, outcome)) => {
                    result.temporal = Some(serde_json::to_value(wire)?);
                    result.outcome = Some(outcome);
                }
                None => {
                    if let super::TemporalTraceRefusal::Encoding(error) = refusal {
                        use filament_semantic_value::catalog::CatalogCoded;
                        let catalog = refusal.catalog_code();
                        let fields = match error {
                            super::IdentityEncodingRefusal::Limit(limit) => {
                                limit.catalog_fields().unwrap_or_default()
                            }
                            super::IdentityEncodingRefusal::Allocation { requested } => {
                                BTreeMap::from([("requested", requested.to_string())])
                            }
                            super::IdentityEncodingRefusal::NoEncoding(reason) => {
                                BTreeMap::from([("reason", reason.clone())])
                            }
                        };
                        result.outcome = Some(Outcome::refused(
                            catalog.code(),
                            catalog.cause(),
                            Some(&fields),
                        ));
                    }
                    if let super::TemporalTraceRefusal::Fault(fault) = refusal {
                        result.internal_fault =
                            Some(InternalFault::new(fault.stage(), fault.invariant()));
                    }
                }
            },
            ClauseDisposition::TraceRefused(refusal) => {
                let mut fields = BTreeMap::from([
                    (
                        "reason".to_owned(),
                        FieldValue::Text(refusal.reason.to_owned()),
                    ),
                    (
                        "profile".to_owned(),
                        FieldValue::Text(refusal.profile.to_owned()),
                    ),
                ]);
                if !refusal.expected.is_empty() {
                    fields.insert(
                        "expected".to_owned(),
                        FieldValue::List(
                            refusal
                                .expected
                                .iter()
                                .map(|kind| (*kind).to_owned())
                                .collect(),
                        ),
                    );
                }
                if let Some(supplied) = refusal.supplied {
                    fields.insert("supplied".to_owned(), FieldValue::Text(supplied.to_owned()));
                }
                if let Some(position) = refusal.position {
                    fields.insert(
                        "position".to_owned(),
                        FieldValue::Text(position.to_string()),
                    );
                }
                if let Some(pointer) =
                    selection.and_then(|selection| selection.request_pointer(refusal.reason))
                {
                    fields.insert("request_pointer".to_owned(), FieldValue::Text(pointer));
                }
                let mut record =
                    RefusalRecord::new(Code::InvalidRuntimeInput.as_str(), Some("invalid-value"));
                record.fields = Some(fields);
                record.message = Some(refusal.message.clone());
                record.locus = refusal.locus.as_ref().map(|region| {
                    RefusalLocus::from(crate::outcome::OutcomeLocus::from(&Locus::Region(
                        region.clone(),
                    )))
                });
                result.refusal = Some(record);
            }
            ClauseDisposition::ProgressContradiction(refusal) => {
                let (wire, outcome) = temporal::contradiction_wire(refusal);
                result.temporal = Some(serde_json::to_value(wire)?);
                result.outcome = Some(outcome);
            }
        }
        // FR-267-AC-14: a refused `holds` condition is a temporal row with
        // its position; the same refusal record remains in `outcome`.
        if let (Some(position), ClauseDisposition::Evaluate(CallOutcome::Refused(_))) =
            (refused_at, value)
        {
            result.temporal = Some(serde_json::to_value(
                temporal::TemporalWire::ConditionRefused { position },
            )?);
        }
        Ok(result)
    }
}

fn format_declaration_key(key: &filament_checked::key::DeclarationKey) -> String {
    format!("{}/{}", key.package, key.node)
}

fn format_model_selection(
    selection: &filament_checked::model::domain_package::DomainPackageRef,
) -> String {
    selection.identity.clone()
}

pub(crate) use temporal::ReasonWire;

/// The members of FR-283's record a monitor item carries besides its label
/// and cause (FR-286 "Monitor documents from clause runs"), each written by
/// the one `native-run-result/2` writer.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct ItemRecord {
    /// The trace position of a violation, an undefined evaluation, an
    /// insufficient-data outcome, or the position an indeterminate reason
    /// names.
    pub position: Option<u64>,
    /// FR-283's `TemporalCounterexample` of a violation or an undefined
    /// evaluation.
    pub counterexample: Option<serde_json::Value>,
    /// The report's FSpec FR-351 separating witness, when it holds one.
    pub witness: Option<serde_json::Value>,
    /// FR-283's `decisive` of a temporal violation, a sibling of
    /// `counterexample`.
    pub decisive: Option<serde_json::Value>,
    /// The values an insufficient-data window held.
    pub count: Option<u64>,
    /// The window's `min_count`.
    pub min_count: Option<u64>,
}

pub(crate) fn item_record(report: &ClauseRunReport) -> Result<ItemRecord, NativeRunResultError> {
    use super::{TemporalIndeterminateReason as Reason, TemporalUndefinedCause, TemporalVerdict};
    let witness = match &report.disposition {
        ClauseDisposition::FrameViolation(frame_witness) => {
            let mut witness =
                serde_json::to_value(FrameWitnessRecord::from(frame_witness.as_ref()))?;
            if let Some((before, after)) = &report.frame_field_values {
                witness["before"] = serde_json::Value::String(before.clone());
                witness["after"] = serde_json::Value::String(after.clone());
            }
            Some(witness)
        }
        _ => report
            .state_clause_counterexample
            .as_ref()
            .and_then(|counterexample| counterexample.witness.as_ref())
            .or(report.witness.as_ref())
            .map(|witness| RecordWire::of(witness).and_then(|wire| Ok(serde_json::to_value(wire)?)))
            .transpose()?,
    };
    let base = ItemRecord {
        witness,
        ..ItemRecord::default()
    };
    let ClauseDisposition::Temporal(verdict) = &report.disposition else {
        return Ok(base);
    };
    // FR-266: only a violated temporal run settles a separating witness; a
    // held, pending or undefined verdict has no record to write.
    let base = if matches!(verdict, TemporalVerdict::Violated { .. }) {
        base
    } else {
        ItemRecord {
            witness: None,
            ..base
        }
    };
    let counterexample = temporal::item_counterexample(verdict, report.counterexample.as_ref())?;
    Ok(match verdict {
        TemporalVerdict::Violated { at } => ItemRecord {
            position: Some(*at),
            counterexample,
            decisive: report
                .decisive
                .as_ref()
                .map(|decisive| {
                    crate::result::DecisiveWire::of(decisive)
                        .and_then(|wire| Ok(serde_json::to_value(wire)?))
                })
                .transpose()?,
            ..base
        },
        TemporalVerdict::Undefined {
            at,
            cause:
                TemporalUndefinedCause::InsufficientData {
                    count, min_count, ..
                },
        } => ItemRecord {
            position: Some(*at),
            count: Some(*count),
            min_count: Some(*min_count),
            ..base
        },
        TemporalVerdict::Undefined { at, .. } => ItemRecord {
            position: Some(*at),
            counterexample,
            ..base
        },
        TemporalVerdict::Indeterminate {
            reason:
                Reason::MissingValuation { position, .. }
                | Reason::ConflictingValuation { position, .. },
            ..
        } => ItemRecord {
            position: Some(*position),
            ..base
        },
        TemporalVerdict::Indeterminate {
            reason: Reason::IncompleteInput | Reason::MissingHistory | Reason::StraddlesBound,
            ..
        }
        | TemporalVerdict::Inactive
        | TemporalVerdict::Holds
        | TemporalVerdict::Pending
        | TemporalVerdict::PendingWindow { .. }
        | TemporalVerdict::PendingNextEvent { .. }
        | TemporalVerdict::MissingFairnessPremise { .. }
        | TemporalVerdict::Incomplete(_)
        | TemporalVerdict::FamilyIncomplete(_)
        | TemporalVerdict::Cancelled(_)
        | TemporalVerdict::ActivationIncomplete { .. }
        | TemporalVerdict::WindowLimitReached { .. }
        | TemporalVerdict::ProgressLimitReached(_)
        | TemporalVerdict::ExpansionLimitReached(_) => base,
    })
}

/// FSpec FR-352's `disposition` object for the temporal evaluator's `result`
/// over a behaviour that is not a set of observed documents (FR-941): the
/// row's `category`, `truth`, `basis` and `outcome`, and `temporal` with its
/// `kind`. A violated or undefined row carries `counterexample`, already
/// spelled by the caller, whose `trace_position` is the row's `position`.
///
/// # Errors
///
/// [`NativeRunResultError::Counterexample`] when a violated or undefined row
/// has no counterexample, or the refusal is an internal fault, which has no
/// `temporal` member.
#[implements("FR-941-AC-8")]
pub fn temporal_disposition_json(
    result: Result<
        crate::spine_eval_api::SpineEvalTemporalOutcome,
        crate::spine_eval_api::SpineEvalTemporalRefusal,
    >,
    counterexample: Option<serde_json::Value>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<serde_json::Value, NativeRunResultError> {
    use super::{TemporalUndefinedCause, TemporalVerdict};
    let (category, basis, truth, outcome, temporal) = match result {
        Ok(evaluated) => {
            let verdict = super::clause::verdict(evaluated);
            let category = verdict.category();
            let basis = verdict.basis().as_str();
            match &verdict {
                TemporalVerdict::Violated { at } => {
                    let found = counterexample.ok_or(NativeRunResultError::Counterexample)?;
                    (
                        category,
                        basis,
                        Some(false),
                        None,
                        serde_json::json!({
                            "kind": "violated", "position": at, "counterexample": found,
                        }),
                    )
                }
                TemporalVerdict::Undefined { at, cause }
                    if !matches!(cause, TemporalUndefinedCause::InsufficientData { .. }) =>
                {
                    let found = counterexample.ok_or(NativeRunResultError::Counterexample)?;
                    (
                        category,
                        basis,
                        Some(false),
                        Some(Outcome::undefined(cause.reason())),
                        serde_json::json!({
                            "kind": "undefined", "position": at, "counterexample": found,
                        }),
                    )
                }
                _ => {
                    let (wire, outcome) =
                        temporal::verdict_wire(&verdict, None, Some(output_owner))?;
                    (
                        category,
                        basis,
                        matches!(verdict, TemporalVerdict::Holds).then_some(true),
                        outcome,
                        serde_json::to_value(wire)?,
                    )
                }
            }
        }
        Err(refused) => {
            let refusal = super::clause::trace_refusal(refused);
            let category = Code::from_code(refusal.catalog_code().code()).map_or(
                filament_semantic_value::catalog::Category::InternalFailure,
                |code| code.category(),
            );
            let (wire, outcome) =
                temporal::refusal_wire(&refusal).ok_or(NativeRunResultError::Counterexample)?;
            (
                category,
                "unavailable",
                None,
                Some(outcome),
                serde_json::to_value(wire)?,
            )
        }
    };
    // The member list is the declared `Disposition`'s; `basis` is the
    // analyze item's own member, read back into its `axes.settlement`.
    let mut disposition = Disposition::new(
        super::ClauseRunStage::Evaluate,
        Category::of(category),
        None,
    );
    disposition.truth = truth;
    disposition.outcome = outcome;
    disposition.temporal = Some(temporal);
    let mut disposition = serde_json::to_value(&disposition)?;
    disposition["basis"] = serde_json::json!(basis);
    Ok(disposition)
}

/// One value-invariant item's result (FR-652).
#[derive(Clone, Debug)]
pub enum ItemRunOutcome {
    /// The invariant was evaluated: `true` holds, `false` is violated.
    Settled(bool),
    /// The item was refused or incomplete at admission, with its catalog
    /// `code`, `cause` and text `fields`. The category is the catalog's for
    /// `code`, never a caller's choice.
    Unadmitted {
        /// The catalog code.
        code: String,
        /// The catalog cause.
        cause: String,
        /// The record's text fields.
        fields: BTreeMap<&'static str, String>,
    },
    /// An FSL internal fault, retaining its source through native-result
    /// construction while projecting only its stable identity to the wire.
    InternalFault(fsl_foundation::diagnostic::FaultEnvelope),
}

impl TryFrom<crate::admitted::AdmittedRefusal> for ItemRunOutcome {
    type Error = crate::admitted::AdmittedRefusal;

    #[implements("FR-090-AC-28")]
    fn try_from(refusal: crate::admitted::AdmittedRefusal) -> Result<Self, Self::Error> {
        match refusal {
            crate::admitted::AdmittedRefusal::Fault(fault) => Ok(Self::InternalFault(fault)),
            other => Err(other),
        }
    }
}

// Keep full native results and embedded item dispositions on one mapping.
#[implements("FR-267-AC-41", "FR-100-AC-26", "FR-941-AC-8")]
fn item_run_parts(
    outcome: &ItemRunOutcome,
) -> Result<(Disposition, SettlementBasis, crate::OutcomeAxes), NativeRunResultError> {
    use crate::{ActivationAxis, ExecutionAxis, OutcomeAxes, TruthAxis};
    let (disposition, basis, axes) = match outcome {
        ItemRunOutcome::Settled(holds) => {
            let mut disposition = Disposition::new(
                super::ClauseRunStage::Evaluate,
                if *holds {
                    Category::Success
                } else {
                    Category::Violation
                },
                None,
            );
            disposition.truth = Some(*holds);
            disposition.outcome = Some(Outcome::Completed {
                value: OutcomeValue::Boolean { value: *holds },
            });
            (
                disposition,
                SettlementBasis::ClosedScope,
                OutcomeAxes {
                    activation: ActivationAxis::Active,
                    execution: Some(ExecutionAxis::Completed),
                    truth: Some(if *holds {
                        TruthAxis::True
                    } else {
                        TruthAxis::False
                    }),
                    settlement: Some(SettlementBasis::ClosedScope),
                },
            )
        }
        ItemRunOutcome::Unadmitted {
            code,
            cause,
            fields,
        } => {
            if fsl_foundation::diagnostic::catalog_category(code).is_none() {
                return Err(NativeRunResultError::UnknownCatalogCode(code.clone()));
            }
            let category = Code::from_code(code).map_or(
                filament_semantic_value::catalog::Category::Refusal,
                Code::category,
            );
            let mut disposition =
                Disposition::new(super::ClauseRunStage::Admit, Category::of(category), None);
            disposition.refusal =
                Some(RefusalRecord::new(code, Some(cause)).fields(fields.clone()));
            (
                disposition,
                SettlementBasis::Unavailable,
                OutcomeAxes {
                    activation: ActivationAxis::Unavailable,
                    execution: None,
                    truth: None,
                    settlement: Some(SettlementBasis::Unavailable),
                },
            )
        }
        ItemRunOutcome::InternalFault(fault) => (
            Disposition::new(
                super::ClauseRunStage::Admit,
                Category::InternalFailure,
                Some(fault),
            ),
            SettlementBasis::Unavailable,
            OutcomeAxes {
                activation: ActivationAxis::Unavailable,
                execution: None,
                truth: None,
                settlement: Some(SettlementBasis::Unavailable),
            },
        ),
    };
    Ok((disposition, basis, axes))
}

/// The generic item disposition and analysis settlement basis, written with
/// the same declared type as a complete native result. No temporal row is added.
///
/// # Errors
/// Returns a catalog, disposition-validation or serialization error.
#[implements("FR-941-AC-8")]
pub fn item_run_disposition_value(
    outcome: &ItemRunOutcome,
) -> Result<serde_json::Value, NativeRunResultError> {
    let (disposition, basis, _) = item_run_parts(outcome)?;
    validate_disposition(&disposition)?;
    let mut value = serde_json::to_value(disposition)?;
    value["basis"] = serde_json::to_value(basis)?;
    Ok(value)
}

/// The generic violation of an undefined protocol expression. The original
/// typed cause supplies the reason; no temporal evaluation is manufactured.
///
/// # Errors
/// Returns a disposition-validation error for a temporal-only reason, or a
/// serialization error.
#[implements("FR-941-AC-8")]
pub fn undefined_item_disposition_value(
    cause: &fsl_eval::temporal::UndefinedCause,
) -> Result<serde_json::Value, NativeRunResultError> {
    let mut disposition =
        Disposition::new(super::ClauseRunStage::Evaluate, Category::Violation, None);
    disposition.truth = Some(false);
    disposition.outcome = Some(Outcome::undefined(crate::undefined_reason(cause)));
    validate_disposition(&disposition)?;
    let mut value = serde_json::to_value(disposition)?;
    value["basis"] = serde_json::to_value(SettlementBasis::DecisiveCounterexample)?;
    Ok(value)
}

/// FR-652, FSpec FR-352: the `native-run-result/2` clause-run document of one
/// value-invariant item, written through the one declared document type.
/// `usage` is the admission consumed.
///
/// # Errors
///
/// [`NativeRunResultError`] when the declared document does not encode.
#[implements("FR-267-AC-41", "FR-100-AC-26")]
pub fn item_run_result_value(
    outcome: &ItemRunOutcome,
    usage: &fsl_semantics::model::observation::AdmissionUsage,
    package_id: Option<&filament_contract_model::ContractSourceV1>,
) -> Result<serde_json::Value, NativeRunResultError> {
    let (disposition, basis, axes) = item_run_parts(outcome)?;
    let document = ClauseRunDocument {
        format: RunResultFormat::new(),
        disposition,
        usage: Usage {
            admission: AdmissionUsage {
                document_bytes: usage.document_bytes,
                objects: usage.objects,
                values: usage.values,
            },
            evaluation_admissions: 0,
            evaluation_consumed: Vec::new(),
        },
        basis,
        package_id: package_id.cloned(),
        claim: None,
        witness: None,
        extraction: None,
        ledger: None,
        limits: None,
        axes,
        support: None,
        late: None,
        admitted_late: None,
        result_identity: None,
        input_identity: None,
        relation: None,
        lineage: None,
        evidence_ledger: None,
    };
    Ok(serde_json::to_value(&document)?)
}

/// Compare the published disposition and basis of two reports through the native writer.
/// Usage and unpublished retained state do not determine whether the public disposition changed.
///
/// # Errors
/// Returns the same report/selection and projection errors as the native clause writer.
#[implements("FR-644-AC-7")]
pub fn same_clause_run_disposition(
    before: &ClauseRunReport,
    after: &ClauseRunReport,
    selection: Option<&super::ClauseRunSelection>,
) -> Result<bool, NativeRunResultError> {
    check_report(before, selection)?;
    check_report(after, selection)?;
    Ok(before.basis == after.basis
        && Disposition::of(
            &before.disposition,
            before.counterexample.as_ref(),
            selection,
            before.refused_at,
            None,
        )? == Disposition::of(
            &after.disposition,
            after.counterexample.as_ref(),
            selection,
            after.refused_at,
            None,
        )?)
}

/// Serialize one FR-109 report as RFC 8785 `native-run-result/2` bytes.
/// A carried model witness requires [`write_clause_run_result_for`] with its
/// actual model selection; this entry refuses rather than guessing its limits.
pub fn write_clause_run_result(report: &ClauseRunReport) -> Result<Vec<u8>, NativeRunResultError> {
    write_clause_run_result_for(report, None)
}

/// [`write_clause_run_result`] for a report of the request whose selection is
/// `selection`: a trace refusal also names the request member it is about
/// (FR-645 `request_pointer`).
pub fn write_clause_run_result_for(
    report: &ClauseRunReport,
    selection: Option<&super::ClauseRunSelection>,
) -> Result<Vec<u8>, NativeRunResultError> {
    write_clause_run_result_for_with_extraction(report, selection, None)
}

/// [`write_clause_run_result_for`] with the source extraction record required
/// for a command run that selected a Markdown clause through Quire.
#[implements("FR-267-AC-17")]
pub fn write_clause_run_result_for_with_extraction(
    report: &ClauseRunReport,
    selection: Option<&super::ClauseRunSelection>,
    extraction: Option<ExtractionRecord>,
) -> Result<Vec<u8>, NativeRunResultError> {
    check_report(report, selection)?;
    write_document(report, selection, extraction, None)
}

/// Write a clause result at its originating request's funded output boundary.
///
/// The caller supplies the request-scoped owner shared with field projection;
/// this function charges canonical path and document bytes to that same owner.
pub fn write_clause_run_result_for_with_admission(
    report: &ClauseRunReport,
    selection: Option<&super::ClauseRunSelection>,
    extraction: Option<ExtractionRecord>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<u8>, NativeRunResultError> {
    check_report(report, selection)?;
    write_document(report, selection, extraction, Some(output_owner))
}

/// The refusals every writer applies before it writes a clause run: a model
/// counterexample without its model selection, and a basis that does not
/// match the witness or the disposition.
#[implements("FR-267-AC-1")]
fn check_report(
    report: &ClauseRunReport,
    selection: Option<&super::ClauseRunSelection>,
) -> Result<(), NativeRunResultError> {
    if matches!(
        report.counterexample,
        Some(crate::ClauseRunCounterexample::Model(_))
    ) && !matches!(
        selection,
        Some(super::ClauseRunSelection::Temporal {
            trace: super::TraceInput::Model { .. },
            ..
        })
    ) {
        return Err(NativeRunResultError::ModelSelectionRequired);
    }
    if report.basis.is_decisive() != report.witness.is_some() {
        return Err(NativeRunResultError::BasisWitness);
    }
    if let ClauseDisposition::Temporal(verdict) = &report.disposition {
        if report.basis != verdict.basis() {
            return Err(NativeRunResultError::TemporalBasis);
        }
    } else if !verdict_basis(report) {
        return Err(NativeRunResultError::BasisDisposition);
    }
    Ok(())
}

/// FR-266: a verdict has a decisive or closed settlement, a non-verdict
/// `unavailable`.
fn verdict_basis(report: &ClauseRunReport) -> bool {
    let verdict = matches!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Success
            | filament_semantic_value::catalog::Category::Violation
    );
    if verdict {
        matches!(
            report.basis,
            crate::proof_result::SettlementBasis::ClosedScope
                | crate::proof_result::SettlementBasis::DecisiveWitness
                | crate::proof_result::SettlementBasis::DecisiveCounterexample
        )
    } else {
        matches!(
            report.basis,
            crate::proof_result::SettlementBasis::Unavailable
        )
    }
}

#[implements("FR-267-AC-1", "FR-267-AC-38", "FR-267-AC-39")]
#[implements("FR-090-AC-27")]
fn write_document(
    report: &ClauseRunReport,
    selection: Option<&super::ClauseRunSelection>,
    extraction: Option<ExtractionRecord>,
    mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> Result<Vec<u8>, NativeRunResultError> {
    let witness = report.witness.as_ref().map(RecordWire::of).transpose()?;
    let ledger = report
        .ledger
        .as_ref()
        .map(super::clause::write_ledger)
        .transpose()?;
    let window = report.finite_window.as_ref();
    // FR-526: the result's place in its correction chain, settled from the
    // selection when the report does not already carry it.
    let correction = match selection {
        Some(selection) => {
            super::clause::run_correction(report, selection, output_owner.as_deref_mut())?
        }
        None => window
            .and_then(|window| window.correction())
            .map(std::borrow::Cow::Borrowed),
    };
    let correction = correction.as_deref();
    // FR-267 "Run identity wire": a compile-stage disposition names neither
    // a package nor a claim.
    let binding = report
        .binding
        .as_deref()
        .filter(|_| !matches!(report.disposition.stage(), super::ClauseRunStage::Compile));
    let document = ClauseRunDocument {
        format: RunResultFormat::new(),
        disposition: Disposition::of(
            &report.disposition,
            report.counterexample.as_ref(),
            selection,
            report.refused_at,
            output_owner.as_deref_mut(),
        )?,
        usage: Usage {
            admission: AdmissionUsage {
                document_bytes: report.usage.admission_consumed.document_bytes,
                objects: report.usage.admission_consumed.objects,
                values: report.usage.admission_consumed.values,
            },
            evaluation_admissions: report.usage.evaluation_admissions,
            evaluation_consumed: report
                .usage
                .evaluation_consumed
                .iter()
                .map(|(kind, consumed)| CounterUsage {
                    kind: kind.as_str().to_owned(),
                    consumed: *consumed,
                })
                .collect(),
        },
        basis: report.basis,
        package_id: binding.map(|binding| binding.package_id.clone()),
        claim: binding
            .and_then(|binding| binding.claim.as_ref())
            .map(crate::outcome::WireLocus::of),
        witness,
        extraction,
        ledger,
        limits: run_limits(selection),
        axes: report.axes(),
        support: window
            .map(|window| -> Result<Vec<SupportWire>, NativeRunResultError> {
                match window {
                    super::FiniteWindowReportView::Owned(window) => Ok(window
                        .support
                        .iter()
                        .map(|pair| SupportWire {
                            position: pair.position,
                            atom: pair.atom.clone(),
                        })
                        .collect()),
                    super::FiniteWindowReportView::Shared(window) => {
                        let owner = output_owner
                            .as_deref_mut()
                            .ok_or(crate::CauseCodecError::OutputAdmissionUnavailable)?;
                        let bytes = window
                            .evaluation
                            .support
                            .len()
                            .checked_mul(std::mem::size_of::<SupportWire>())
                            .ok_or(crate::CauseCodecError::PathAdmissionSizeOverflow)?;
                        owner
                            .admit_output_materialization(bytes)
                            .map_err(crate::CauseCodecError::OutputAdmission)?;
                        let mut support = Vec::with_capacity(window.evaluation.support.len());
                        for pair in &window.evaluation.support {
                            owner
                                .admit_work(1)
                                .map_err(crate::CauseCodecError::OutputAdmission)?;
                            let atom = window
                                .atom_names
                                .get(&fsl_semantics::check::FormulaNodeId::from_arena_index(
                                    pair.atom.index(),
                                ))
                                .ok_or(NativeRunResultError::Counterexample)?;
                            owner
                                .admit_output_materialization(atom.len())
                                .map_err(crate::CauseCodecError::OutputAdmission)?;
                            support.push(SupportWire {
                                position: pair.position.index(),
                                atom: atom.clone(),
                            });
                        }
                        Ok(support)
                    }
                }
            })
            .transpose()?,
        late: window.and_then(|window| window.late()).map(|late| {
            late.iter()
                .map(|entry| LateWire {
                    position: entry.position,
                    observation: entry.observation.clone(),
                    stamp: entry.stamp,
                    arrival: entry.arrival,
                    anchors: entry.anchors.clone(),
                })
                .collect()
        }),
        admitted_late: window
            .filter(|window| {
                window.correction().is_some_and(|correction| {
                    matches!(correction.relation, super::RunRelation::Superseding(_))
                }) || !window.admitted_late().is_empty()
            })
            .map(|window| {
                window
                    .admitted_late()
                    .iter()
                    .map(|entry| AdmittedWire {
                        position: entry.position,
                        observation: entry.observation.clone(),
                    })
                    .collect()
            }),
        result_identity: correction.map(|correction| correction.result_identity.clone()),
        input_identity: correction.map(|correction| correction.input_identity.clone()),
        relation: correction.map(|correction| correction.relation.wire()),
        lineage: correction.map(|correction| correction.lineage),
        evidence_ledger: correction.map(|correction| correction.ledger.clone()),
    };
    let json = serde_json::to_vec(&document)?;
    if let Some(owner) = output_owner.as_deref_mut() {
        owner
            .admit_output_bytes(json.len())
            .map_err(crate::CauseCodecError::OutputAdmission)
            .map_err(NativeRunResultError::Witness)?;
    }
    let parsed = filament_canonical::read(&json, u64::MAX)?;
    let canonical =
        filament_canonical::to_vec(&parsed.root(), filament_canonical::Limits::new(u64::MAX))?;
    if let Some(owner) = output_owner.as_deref_mut() {
        owner
            .admit_output_bytes(canonical.len())
            .map_err(crate::CauseCodecError::OutputAdmission)
            .map_err(NativeRunResultError::Witness)?;
    }
    Ok(canonical)
}

/// FR-641-AC-8: the limits member of a run over `selection`: a `model`
/// trace's effective `expansion.max_candidates`, and nothing for any other
/// trace or selection.
fn run_limits(selection: Option<&super::ClauseRunSelection>) -> Option<ModelLimits> {
    match selection? {
        super::ClauseRunSelection::Temporal {
            trace: super::TraceInput::Model { max_candidates, .. },
            ..
        } => Some(ModelLimits {
            max_candidates: max_candidates.to_string(),
        }),
        _ => None,
    }
}

#[cfg(test)]
mod qsl_3117_deciding_run {
    use super::{read_native_run_result, NativeRunReadError};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn valid_extraction_outcome() -> Value {
        json!({
            "availability": {"state": "available", "lossy": false},
            "clause_text": {},
            "diagnostics": []
        })
    }

    /// The strict-reader decision case from QSL-3117: an empty map must be
    /// refused with its member path, rather than admitted as a valid extraction.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_rejects_empty_map_segments() {
        let mut result: Value = serde_json::from_str(include_str!(
            "../../../tests/fixtures/native-run-result-decisive.json"
        ))
        .unwrap();
        result["extraction"] = json!({
            "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
            "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
            "binding": {"clause": "check", "package": "fixture/package"},
            "outcome": valid_extraction_outcome(),
            "map": {"region": {"start": 0, "end": 0}, "segments": []}
        });

        let encoded = serde_json::to_vec(&result).unwrap();
        let read = read_native_run_result(&encoded);
        let observed = match &read {
            Ok(_) => "reader accepted map.segments: []",
            Err(_) => "reader refused but did not report the required member path",
        };
        assert!(
            match &read {
                Err(NativeRunReadError::Invalid { member, .. })
                    if *member == "extraction.map.segments" =>
                    true,
                Err(NativeRunReadError::MalformedMember { member, .. })
                    if member == "extraction.map.segments" =>
                    true,
                _ => false,
            },
            "strict extraction reader must refuse `map.segments: []` and name `extraction.map.segments`; {observed}"
        );
    }

    /// FR-267-AC-17: malformed extraction members report the first exact path.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_names_malformed_extraction_members() {
        let cases = [
            ("extraction.source", json!({"source": null})),
            ("extraction.map", json!({"map": null})),
            ("extraction.binding", json!({"binding": null})),
            ("extraction.body.identity", json!({"body": {"identity": 1}})),
            (
                "extraction.map.segments",
                json!({"map": {"region": {"start": 0, "end": 0}, "segments": []}}),
            ),
        ];
        for (expected, malformed) in cases {
            let mut document: Value = serde_json::from_str(include_str!(
                "../../../tests/fixtures/native-run-result-decisive.json"
            ))
            .unwrap();
            let mut extraction = json!({
                "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
                "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
                "binding": {"clause": "check", "package": "fixture/package"},
                "outcome": valid_extraction_outcome(),
                "map": {"region": {"start": 0, "end": 0}, "segments": [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]}
            });
            if malformed.get("source").is_some() {
                extraction["source"] = malformed["source"].clone();
            } else if malformed.get("body").is_some() {
                extraction["body"]["identity"] = malformed["body"]["identity"].clone();
            } else {
                for (key, value) in malformed.as_object().unwrap() {
                    extraction[key] = value.clone();
                }
            }
            document["extraction"] = extraction;
            let result = read_native_run_result(&serde_json::to_vec(&document).unwrap());
            let observed = match &result {
                Err(NativeRunReadError::Invalid { member, .. }) => *member,
                Err(NativeRunReadError::MalformedMember { member, .. }) => member.as_str(),
                Ok(_) => "accepted",
                Err(_) => "refused without a member path",
            };
            assert!(
                matches!(&result, Err(NativeRunReadError::Invalid { member, .. }) if *member == expected)
                    || matches!(&result, Err(NativeRunReadError::MalformedMember { member, .. }) if member == expected),
                "expected refusal naming {expected}, got {observed}"
            );
        }
    }

    /// FR-267-AC-17: a missing required map names `extraction.map`.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_names_missing_extraction_map() {
        let mut document: Value = serde_json::from_str(include_str!(
            "../../../tests/fixtures/native-run-result-decisive.json"
        ))
        .unwrap();
        let mut extraction = json!({
            "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
            "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
            "binding": {"clause": "check", "package": "fixture/package"},
            "outcome": valid_extraction_outcome(),
            "map": {"region": {"start": 0, "end": 0}, "segments": [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]}
        });
        extraction.as_object_mut().unwrap().remove("map");
        document["extraction"] = extraction;

        let result = read_native_run_result(&serde_json::to_vec(&document).unwrap());
        assert!(
            matches!(
                result,
                Err(NativeRunReadError::Invalid {
                    member: "extraction.map",
                    ..
                })
            ) || matches!(result, Err(NativeRunReadError::MalformedMember { member, .. }) if member == "extraction.map"),
            "missing extraction.map must be reported at that member"
        );
    }

    /// FR-267-AC-17: an empty original-regions array is refused at its path.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_rejects_empty_extraction_original_regions() {
        let mut document: Value = serde_json::from_str(include_str!(
            "../../../tests/fixtures/native-run-result-decisive.json"
        ))
        .unwrap();
        document["extraction"] = json!({
            "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
            "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
            "binding": {"clause": "check", "package": "fixture/package"},
            "outcome": valid_extraction_outcome(),
            "map": {"region": {"start": 0, "end": 0}, "segments": [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]},
            "original_regions": []
        });

        let result = read_native_run_result(&serde_json::to_vec(&document).unwrap());
        assert!(
            matches!(
                result,
                Err(NativeRunReadError::Invalid {
                    member: "extraction.original_regions",
                    ..
                })
            ) || matches!(result, Err(NativeRunReadError::MalformedMember { member, .. }) if member == "extraction.original_regions"),
            "empty extraction.original_regions must be reported at that member"
        );
    }

    /// FR-267-AC-17: the Quire extraction outcome retains its required shape.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_names_malformed_extraction_outcome_members() {
        let cases = [
            (
                "extraction.outcome.availability",
                "/outcome/availability",
                None,
            ),
            (
                "extraction.outcome.clause_text",
                "/outcome/clause_text",
                None,
            ),
            (
                "extraction.outcome.diagnostics",
                "/outcome/diagnostics",
                None,
            ),
            (
                "extraction.outcome.availability",
                "/outcome/availability",
                Some(Value::Null),
            ),
            (
                "extraction.outcome.clause_text",
                "/outcome/clause_text",
                Some(json!(1)),
            ),
            (
                "extraction.outcome.diagnostics",
                "/outcome/diagnostics",
                Some(json!({})),
            ),
            (
                "extraction.outcome.clauses",
                "/outcome/clauses",
                Some(json!({})),
            ),
            (
                "extraction.outcome.availability.state",
                "/outcome/availability/state",
                Some(json!("unknown")),
            ),
            (
                "extraction.outcome.availability.reason",
                "/outcome/availability/reason",
                Some(Value::Null),
            ),
        ];
        for (expected, pointer, replacement) in cases {
            let mut extraction = json!({
                "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
                "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
                "binding": {"clause": "check", "package": "fixture/package"},
                "outcome": valid_extraction_outcome(),
                "map": {"region": {"start": 0, "end": 0}, "segments": [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]}
            });
            let (parent, member) = pointer.rsplit_once('/').unwrap();
            let Some(container) = extraction.pointer_mut(parent) else {
                panic!("missing test container at {parent}");
            };
            let Value::Object(fields) = container else {
                panic!("expected object at {parent}");
            };
            if let Some(replacement) = replacement {
                fields.insert(member.to_owned(), replacement);
            } else {
                assert!(fields.remove(member).is_some());
            }

            let mut document: Value = serde_json::from_str(include_str!(
                "../../../tests/fixtures/native-run-result-decisive.json"
            ))
            .unwrap();
            document["extraction"] = extraction;
            let result = read_native_run_result(&serde_json::to_vec(&document).unwrap());
            let observed = match &result {
                Err(NativeRunReadError::MalformedMember { member, .. }) => member.as_str(),
                Err(NativeRunReadError::Invalid { member, .. }) => *member,
                Ok(_) => "accepted",
                Err(_) => "refused without a member path",
            };
            assert!(
                matches!(&result, Err(NativeRunReadError::MalformedMember { member, .. }) if member == expected),
                "expected refusal naming {expected}, got {observed}"
            );
        }
    }

    /// FR-267-AC-17: missing members are reported at every extraction nesting level.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_names_missing_extraction_members_at_nested_levels() {
        let cases = [
            ("extraction.original", "/original"),
            ("extraction.body", "/body"),
            ("extraction.binding", "/binding"),
            ("extraction.outcome", "/outcome"),
            ("extraction.original.authority", "/original/authority"),
            ("extraction.body.identity", "/body/identity"),
            ("extraction.binding.clause", "/binding/clause"),
            ("extraction.map.region", "/map/region"),
            ("extraction.map.region.start", "/map/region/start"),
            ("extraction.map.segments", "/map/segments"),
            (
                "extraction.map.segments[0].body_start",
                "/map/segments/0/body_start",
            ),
            (
                "extraction.original_regions[0].start.byte",
                "/original_regions/0/start/byte",
            ),
        ];
        let valid = json!({
            "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
            "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
            "binding": {"clause": "check", "package": "fixture/package"},
            "outcome": valid_extraction_outcome(),
            "map": {
                "region": {"start": 0, "end": 1},
                "segments": [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]
            },
            "original_regions": [{
                "start": {"byte": 0, "line": 1, "column": 1},
                "end": {"byte": 1, "line": 1, "column": 2}
            }]
        });

        for (expected, pointer) in cases {
            let mut extraction = valid.clone();
            let (parent, member) = pointer.rsplit_once('/').unwrap();
            let Some(container) = extraction.pointer_mut(parent) else {
                panic!("missing test container at {parent}");
            };
            match container {
                Value::Object(fields) => assert!(fields.remove(member).is_some()),
                Value::Array(entries) => {
                    let index = member.parse::<usize>().unwrap();
                    entries.remove(index);
                }
                other => panic!("expected object or array at {parent}, got {other}"),
            }

            let mut document: Value = serde_json::from_str(include_str!(
                "../../../tests/fixtures/native-run-result-decisive.json"
            ))
            .unwrap();
            document["extraction"] = extraction;
            let result = read_native_run_result(&serde_json::to_vec(&document).unwrap());
            let observed = match &result {
                Err(NativeRunReadError::MalformedMember { member, .. }) => member.as_str(),
                Err(NativeRunReadError::Invalid { member, .. }) => *member,
                Ok(_) => "accepted",
                Err(_) => "refused without a member path",
            };
            assert!(
                matches!(&result, Err(NativeRunReadError::MalformedMember { member, .. }) if member == expected),
                "expected refusal naming {expected}, got {observed}"
            );
        }
    }

    fn read_with_extraction(extraction: Value) -> Option<String> {
        let mut document: Value = serde_json::from_str(include_str!(
            "../../../tests/fixtures/native-run-result-decisive.json"
        ))
        .unwrap();
        document["extraction"] = extraction;
        match read_native_run_result(&serde_json::to_vec(&document).unwrap()) {
            Ok(_) => None,
            Err(NativeRunReadError::MalformedMember { member, .. }) => Some(member),
            Err(NativeRunReadError::Invalid { member, .. }) => Some(member.to_owned()),
            Err(other) => panic!("refused without a member path: {other}"),
        }
    }

    /// A record holding every extraction object, `original_regions` included.
    fn complete_extraction() -> Value {
        json!({
            "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
            "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
            "binding": {"clause": "check", "package": "fixture/package"},
            "outcome": {
                "availability": {"state": "available", "reason": "why", "lossy": false},
                "clause_text": {},
                "diagnostics": []
            },
            "map": {
                "region": {"start": 0, "end": 1},
                "segments": [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]
            },
            "original_regions": [{
                "start": {"byte": 0, "line": 1, "column": 1},
                "end": {"byte": 1, "line": 1, "column": 2}
            }]
        })
    }

    /// FR-267-AC-17: an array where an object is required is a value of
    /// another JSON type, even when its elements are the members in order.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_refuses_positional_arrays_at_every_level() {
        assert_eq!(read_with_extraction(complete_extraction()), None);
        let original = json!(["agent-ix", "ix://agent-ix/spec", "spec.md", []]);
        let body = json!(["agent-ix", "body", "Body", []]);
        let binding = json!(["check", "fixture/package"]);
        let availability = json!(["available", "why", false]);
        let outcome = json!([{"state": "available", "lossy": false}, {}, []]);
        let region = json!([0, 1]);
        let segment = json!([0, 1, 0, 1]);
        let position = json!([0, 1, 1]);
        let map = json!([
            {"start": 0, "end": 1},
            [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]
        ]);
        let original_region = json!([
            {"byte": 0, "line": 1, "column": 1},
            {"byte": 1, "line": 1, "column": 2}
        ]);
        let cases = [
            ("extraction.original", "/original", original),
            ("extraction.body", "/body", body),
            ("extraction.binding", "/binding", binding),
            ("extraction.outcome", "/outcome", outcome),
            (
                "extraction.outcome.availability",
                "/outcome/availability",
                availability,
            ),
            ("extraction.map", "/map", map),
            ("extraction.map.region", "/map/region", region),
            ("extraction.map.segments[0]", "/map/segments/0", segment),
            (
                "extraction.original_regions[0]",
                "/original_regions/0",
                original_region,
            ),
            (
                "extraction.original_regions[0].start",
                "/original_regions/0/start",
                position.clone(),
            ),
            (
                "extraction.original_regions[0].end",
                "/original_regions/0/end",
                position,
            ),
        ];
        for (expected, pointer, positional) in cases {
            let mut extraction = complete_extraction();
            *extraction.pointer_mut(pointer).unwrap() = positional;
            assert_eq!(
                read_with_extraction(extraction).as_deref(),
                Some(expected),
                "positional array at {pointer}"
            );
        }

        let whole = complete_extraction();
        let positional = json!([
            whole["original"],
            whole["body"],
            whole["binding"],
            whole["outcome"],
            whole["map"]
        ]);
        assert_eq!(
            read_with_extraction(positional).as_deref(),
            Some("extraction")
        );
    }

    /// FR-267-AC-17: a positional array cannot carry an empty `segments` or
    /// `original_regions` array past the reader.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_refuses_positional_arrays_holding_empty_arrays() {
        let mut extraction = complete_extraction();
        extraction["map"] = json!([{"start": 0, "end": 0}, []]);
        assert_eq!(
            read_with_extraction(extraction).as_deref(),
            Some("extraction.map")
        );

        let whole = complete_extraction();
        let empty_segments = json!([
            whole["original"],
            whole["body"],
            whole["binding"],
            whole["outcome"],
            {"region": {"start": 0, "end": 0}, "segments": []}
        ]);
        let empty_regions = json!([
            whole["original"],
            whole["body"],
            whole["binding"],
            whole["outcome"],
            whole["map"],
            []
        ]);
        for positional in [empty_segments, empty_regions] {
            assert_eq!(
                read_with_extraction(positional).as_deref(),
                Some("extraction")
            );
        }
    }

    /// FR-267-AC-17: `availability` refuses an unknown member, and its
    /// `state` is a string.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_closes_the_extraction_availability() {
        let mut unknown = complete_extraction();
        unknown["outcome"]["availability"]["source"] = json!("x");
        assert_eq!(
            read_with_extraction(unknown).as_deref(),
            Some("extraction.outcome.availability.source")
        );

        let mut tagged = complete_extraction();
        tagged["outcome"]["availability"]["state"] = json!({"available": null});
        assert_eq!(
            read_with_extraction(tagged).as_deref(),
            Some("extraction.outcome.availability.state")
        );
    }

    /// Quire's extraction outcome with every optional member of a diagnostic,
    /// a clause reference and its source locus.
    fn extraction_with_entries() -> Value {
        let span = json!({
            "sourceIdentity": "ix://agent-ix/spec", "path": "spec.md",
            "startLine": 3, "startColumn": 1, "endLine": 4, "endColumn": 2
        });
        let mut extraction = complete_extraction();
        extraction["outcome"]["diagnostics"] = json!([{
            "code": "unchecked-language", "severity": "advisory", "message": "unchecked",
            "line": 3, "column": 1, "reason": "unknown-token",
            "sourceSpan": span.clone(), "section": "Invariants"
        }]);
        extraction["outcome"]["clauses"] =
            json!([{"language": "ix:native", "clauseId": "check", "sourceSpan": span}]);
        extraction
    }

    /// FR-267-AC-17: `diagnostics` and `clauses` entries are Quire's closed
    /// objects.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_refuses_values_of_another_type_among_outcome_entries() {
        assert_eq!(read_with_extraction(extraction_with_entries()), None);
        let positional_span = json!(["ix://agent-ix/spec", "spec.md", 3, 1]);
        for (member, positional) in [
            ("diagnostics", json!(["code", "error", "message"])),
            ("clauses", json!(["ix:native", "check"])),
        ] {
            let others = [
                json!(null),
                json!(1),
                json!("x"),
                json!([]),
                positional,
                json!({"bogus": true}),
            ];
            for other in others {
                let mut extraction = extraction_with_entries();
                extraction["outcome"][member] = json!([other.clone()]);
                let refused = read_with_extraction(extraction)
                    .unwrap_or_else(|| panic!("{member} accepted {other}"));
                assert!(
                    refused.starts_with(&format!("extraction.outcome.{member}[0]")),
                    "{member} {other}: {refused}"
                );
            }
            let mut extraction = extraction_with_entries();
            extraction["outcome"][member][0]["sourceSpan"] = positional_span.clone();
            assert_eq!(
                read_with_extraction(extraction),
                Some(format!("extraction.outcome.{member}[0].sourceSpan"))
            );
        }
    }

    /// FR-267-AC-17: an unknown, missing or `null` member, or a member of
    /// another JSON type, is refused at its path inside an entry.
    #[test]
    #[trace("TC-109", "FR-267-AC-17")]
    fn strict_reader_names_malformed_outcome_entry_members() {
        let objects: [(&str, &str, &[&str], &[&str]); 4] = [
            (
                "extraction.outcome.diagnostics[0]",
                "/outcome/diagnostics/0",
                &["code", "severity", "message"],
                &["line", "column", "reason", "sourceSpan", "section"],
            ),
            (
                "extraction.outcome.diagnostics[0].sourceSpan",
                "/outcome/diagnostics/0/sourceSpan",
                &["sourceIdentity", "path", "startLine", "startColumn"],
                &["endLine", "endColumn"],
            ),
            (
                "extraction.outcome.clauses[0]",
                "/outcome/clauses/0",
                &["language", "clauseId"],
                &["sourceSpan"],
            ),
            (
                "extraction.outcome.clauses[0].sourceSpan",
                "/outcome/clauses/0/sourceSpan",
                &["sourceIdentity", "path", "startLine", "startColumn"],
                &["endLine", "endColumn"],
            ),
        ];
        let refused_at = |pointer: &str, member: &str, value: Option<Value>| {
            let mut extraction = extraction_with_entries();
            let fields = extraction
                .pointer_mut(pointer)
                .unwrap()
                .as_object_mut()
                .unwrap();
            match value {
                Some(value) => drop(fields.insert(member.to_owned(), value)),
                None => assert!(fields.remove(member).is_some()),
            }
            read_with_extraction(extraction)
        };
        for (path, pointer, required, optional) in objects {
            assert_eq!(
                refused_at(pointer, "bogus", Some(json!(true))),
                Some(format!("{path}.bogus"))
            );
            for member in required {
                assert_eq!(
                    refused_at(pointer, member, None),
                    Some(format!("{path}.{member}"))
                );
            }
            for member in required.iter().chain(optional) {
                for value in [json!(null), json!(true)] {
                    assert_eq!(
                        refused_at(pointer, member, Some(value.clone())),
                        Some(format!("{path}.{member}")),
                        "{path}.{member}: {value}"
                    );
                }
            }
        }
        assert_eq!(
            refused_at(
                "/outcome/diagnostics/0",
                "severity",
                Some(json!({"error": null}))
            )
            .as_deref(),
            Some("extraction.outcome.diagnostics[0].severity")
        );
    }
}

#[cfg(test)]
mod admitted_fault_result_tests {
    use super::{item_run_result_value, ItemRunOutcome};
    use filament_semantic_value::catalog::InternalFault;
    use fsl_foundation::diagnostic::FaultEnvelope;
    use fsl_semantics::model::observation::AdmissionUsage;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-090-AC-28", "FR-100-AC-26")]
    fn admitted_fault_source_reaches_native_result_internal_fault_without_wire_expansion() {
        let refusal = crate::admitted::AdmittedRefusal::Fault(FaultEnvelope::with_source(
            InternalFault::new("replay", "admitted-enum-names-are-identifiers"),
            std::io::Error::other("invalid identifier source"),
        ));
        let outcome = ItemRunOutcome::try_from(refusal).expect("admitted fault is retained");
        let ItemRunOutcome::InternalFault(fault) = &outcome else {
            panic!("the admitted fault becomes a fault outcome");
        };
        assert!(std::error::Error::source(fault).is_some());

        let result = item_run_result_value(&outcome, &AdmissionUsage::default(), None)
            .expect("the native result writer emits the fault identity");
        assert_eq!(
            result["disposition"]["internal_fault"],
            json!({
                "stage": "replay",
                "invariant": "admitted-enum-names-are-identifiers"
            })
        );
        assert_eq!(
            result["disposition"]
                .as_object()
                .unwrap()
                .keys()
                .filter(|key| key.as_str() == "internal_fault")
                .count(),
            1
        );
    }
}
