// SPDX-License-Identifier: AGPL-3.0-or-later
//! `planner::read_result_entry` (FSL FR-529, FSpec FR-331 "Result entries"):
//! the strict reader of one FR-331 result entry into a [`TerminalRecord`]
//! and its certification, in FR-331's reading order:
//!
//! 1. the entry is an object (`wrong-value-kind` at `""`);
//! 2. `result` is present, a string and one of the nine results;
//! 3. a `measured` entry carries no truth or basis (`measured-with-truth`);
//! 4. every member the result requires is present (`missing-member`);
//! 5. no member the result does not define is present (`unknown-member`);
//! 6. a `proved` entry's `certification` is a string, one of the three
//!    values and the one the Certification table fixes
//!    (`certification-mismatch`);
//! 7. the `basis` or `cause`, then each remaining member in member-name
//!    order, is read as a value.
//!
//! A plugin's entry goes through FR-290's readers
//! ([`read_plugin_basis`], [`read_plugin_certification`],
//! [`read_plugin_inconclusive_cause`]); every other entry through the
//! first-party arms below. A value the planner's types cannot hold (a
//! certificate, a hybrid trace, a statistical verdict, ...) is refused
//! `unknown_required_feature`/`unsupported-feature` at the point in the
//! reading order where it is read.

#![allow(
    clippy::result_large_err,
    reason = "reader refusals retain the original native cause without allocating on refusal"
)]

use filament_contract_model::{CapabilityKind, Std001Code};
use filament_exact::CancelCause;
use fsl_foundation::exec::Exec;
use fsl_foundation::{BackendId, Code, RequestIndex};
use fsl_package::AdmittedProofScope;
use fsl_replay_base::shared_wire::{StateLocus, WireDefectKind};
use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{Map, Value};

/// FR-290's closed capability-kind vocabulary (`filament.capability-kind/v1`).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ClaimKind {
    /// `value-validity`.
    ValueValidity,
    /// `operation-contract`.
    OperationContract,
    /// `finite-replay`.
    FiniteReplay,
    /// `temporal-satisfaction`.
    TemporalSatisfaction,
    /// `global-conformance`.
    GlobalConformance,
    /// `monitorability`.
    Monitorability,
    /// `local-projection`.
    LocalProjection,
    /// `refinement`.
    Refinement,
    /// `realizability`.
    Realizability,
    /// `composition`.
    Composition,
    /// `probabilistic-satisfaction`.
    ProbabilisticSatisfaction,
    /// `schedulability`.
    Schedulability,
}

impl ClaimKind {
    /// Every kind.
    pub const ALL: [Self; 12] = [
        Self::ValueValidity,
        Self::OperationContract,
        Self::FiniteReplay,
        Self::TemporalSatisfaction,
        Self::GlobalConformance,
        Self::Monitorability,
        Self::LocalProjection,
        Self::Refinement,
        Self::Realizability,
        Self::Composition,
        Self::ProbabilisticSatisfaction,
        Self::Schedulability,
    ];

    /// The kind's wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ValueValidity => "value-validity",
            Self::OperationContract => "operation-contract",
            Self::FiniteReplay => "finite-replay",
            Self::TemporalSatisfaction => "temporal-satisfaction",
            Self::GlobalConformance => "global-conformance",
            Self::Monitorability => "monitorability",
            Self::LocalProjection => "local-projection",
            Self::Refinement => "refinement",
            Self::Realizability => "realizability",
            Self::Composition => "composition",
            Self::ProbabilisticSatisfaction => "probabilistic-satisfaction",
            Self::Schedulability => "schedulability",
        }
    }

    /// The kind `text` spells.
    #[ix_trace_rs::string_edge]
    pub fn parse(text: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.as_str() == text)
    }
}
/// The largest FR-331 count, 2^53 - 1.
pub const MAX_COUNT: u64 = (1 << 53) - 1;
use filament_exact::Needed;
use fsl_foundation::stop_record::{StopNeeded, StopRecord, StopUnit};
use fsl_replay_base::not_digitisable::vocabulary::NotDigitisable;
use fsl_replay_base::outcome::recording::{
    is_recording_result_entry, is_recording_result_member, read_recording_result_entry,
};
use fsl_replay_base::outcome::recording_vocabulary::{OutcomeReadError, RecordingResultCause};
use fsl_replay_base::proof_result::TerminalRecord;
use fsl_replay_base::proof_result::{
    child, name_order, Certification, DeclineCode, InconclusiveCause, PluginResultRefusal,
    ProofBasis, ProofRefusalCause, TerminalValue, UnavailabilityCause, ValueFault,
};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::result::terminal_data::{IdleTailUndecided, IncompleteCause};
use fsl_replay_certificate_check::proof_result::plugin_read::{
    read_plugin_basis, read_plugin_certification, read_plugin_inconclusive_cause,
};
pub use fsl_route::ProviderParty;

mod search;
pub use search::entry_spelling;

/// One FR-331 result entry as the planner holds it.
#[derive(Debug)]
/// Decoding a first-party result does not issue a native settlement.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::settle::entry::{read_result_entry, ProviderParty};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn native(bytes: &serde_json::Value) -> fsl_replay_settle::TerminalRecord {
///     read_result_entry(bytes, 0, ProviderParty::FirstParty).unwrap().record
/// }
/// ```
///
/// The analyzer reader has the same observational output, including when its
/// caller reports that counterexample bytes are present.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::settle::entry::{read_analyze_record, ProviderParty};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn native(bytes: &serde_json::Value) -> fsl_replay_settle::TerminalRecord {
///     read_analyze_record(bytes, 0, "operation-contract", ProviderParty::FirstParty, true)
///         .unwrap().record
/// }
/// ```
///
/// Strict decoding and inspection remain available.
///
/// ```
/// use fsl_replay_settle::settle::entry::{read_result_entry, ProviderParty};
/// use fsl_replay_base::proof_result::TerminalRecord;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observation(bytes: &serde_json::Value, exec: &fsl_foundation::exec::Exec<'_>) -> TerminalRecord {
///     read_result_entry(bytes, 0, ProviderParty::FirstParty, exec)
///         .unwrap()
///         .unwrap()
///         .read_from_bytes()
///         .record
/// }
/// ```
pub struct ResultEntry {
    /// The entry's `request_index`.
    pub request_index: u64,
    /// The producing backend.
    pub backend: BackendId,
    /// The entry's FR-290 kind.
    pub kind: ClaimKind,
    /// The entry as a terminal record.
    pub record: TerminalRecord,
    /// A `proved` entry's certification as the entry states it (a plugin's
    /// is `trusted`).
    pub certification: Option<Certification>,
    /// An `unsupported`, `declined` or `failed` entry's FR-272 diagnostic,
    /// kept as written.
    pub diagnostic: Option<Value>,
    /// The FSpec FR-272 `not_digitisable` member of that diagnostic's
    /// detail: why the digital-clock route declined (FSL FR-243).
    pub not_digitisable: Option<NotDigitisable>,
    /// The FR-286 stop record for an `incomplete` entry stopped by a bound,
    /// deadline or cancellation.
    pub stop: Option<StopRecord>,
    /// FR-331's replayable bounded task-search frontier, present only on an
    /// incomplete task-automaton result.
    pub task_search: Option<TaskSearchEvidence>,
}

/// FR-331's typed bounded task-search evidence member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskSearchEvidence {
    /// The checked item identity the frontier is bound to.
    pub identity: Value,
    /// The reachable product nodes listed by the producer.
    pub nodes: Vec<TaskSearchNode>,
    /// The exact product transitions listed by the producer.
    pub edges: Vec<TaskSearchEdge>,
    /// Every still-open expansion at the stop.
    pub frontier: Vec<TaskSearchFrontier>,
    /// The FR-286 stop record, when a configured limit stopped expansion.
    pub stop: Option<StopRecord>,
}

/// One concrete task-product state in task-search evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskSearchNode {
    /// Complete product state key.
    pub state_key: String,
    /// The length of the listed path from an initial node to this node.
    pub depth: u64,
    /// Canonical DBM zone as the FR-418 matrix wire value.
    pub zone: Value,
    /// Whether all successors of this node were enumerated.
    pub expanded: bool,
}

/// One legal source or derived scheduler transition in task-search evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskSearchEdge {
    /// Source node index.
    pub node: u64,
    /// Existing FR-181 transition wire arm.
    pub transition: Value,
    /// Target node index.
    pub target: u64,
}

/// Why one reachable task-search node remains in the frontier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskSearchFrontier {
    /// The reachable unexpanded node.
    pub node: u64,
    /// The FR-331 stop reason.
    pub reason: String,
    /// Successor dimensions whose enumeration remains open.
    pub open: Vec<String>,
}

impl ResultEntry {
    /// This entry as the planner accepts it from request bytes: the planner
    /// checks no certificate, so a `certified` entry is read as
    /// `uncertified` (FSpec FR-492). A `trusted` or `uncertified` entry is
    /// unchanged.
    #[must_use]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn read_from_bytes(mut self) -> Self {
        if self.certification == Some(Certification::Certified) {
            self.certification = Some(Certification::Uncertified);
            self.record = self.record.cap_certification_from_bytes();
        }
        self
    }
}

/// The FR-272 `invalid_result` cause of a defect (or the
/// `unknown_required_feature` of a value the planner cannot hold).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EntryCause {
    /// A member the result requires is absent.
    MissingMember,
    /// A member the result does not define is present.
    UnknownMember,
    /// A member's JSON kind is not the kind its domain takes.
    WrongValueKind,
    /// A member of the right kind lies outside its domain.
    InvalidValue,
    /// A `proved` entry's certification is not the one the Certification
    /// table fixes.
    CertificationMismatch {
        /// The fixed value, when there is one.
        expected: Option<Certification>,
        /// The received value.
        actual: Certification,
    },
    /// A cause or basis spelling outside the closed set, or outside the
    /// subset the producing backend may send.
    UnknownCause,
    /// A `measured` entry carries a truth or a basis.
    MeasuredWithTruth,
    /// A valid value the planner's types cannot hold: the received spelling.
    UnsupportedFeature {
        /// The received spelling.
        feature: String,
    },
}

impl EntryCause {
    /// The FR-272 cause spelling.
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::MissingMember => "missing-member",
            Self::UnknownMember => "unknown-member",
            Self::WrongValueKind => "wrong-value-kind",
            Self::InvalidValue => "invalid-value",
            Self::CertificationMismatch { .. } => "certification-mismatch",
            Self::UnknownCause => "unknown-cause",
            Self::MeasuredWithTruth => "measured-with-truth",
            Self::UnsupportedFeature { .. } => "unsupported-feature",
        }
    }

    /// The FR-272 code the cause belongs to.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::UnsupportedFeature { .. } => "unknown_required_feature",
            _ => "invalid_result",
        }
    }
}

/// A result entry the planner refuses, naming its first defect in FR-331's
/// reading order.
#[derive(Debug, thiserror::Error)]
#[error("{}/{} at `{pointer}` of result item {item_index}", .cause.code(), .cause.as_str())]
pub struct ResultEntryRefusal {
    /// The result item index the entry answers.
    pub item_index: usize,
    /// The offending member's RFC 6901 pointer relative to the entry (the
    /// empty pointer names the whole entry).
    pub pointer: String,
    /// The static reader classification.
    pub cause: EntryCause,
    /// The exact native plugin cause rejected after it was already read.
    /// Static shape/spelling refusals have no native cause to retain.
    pub original_inconclusive: Option<InconclusiveCause>,
}

/// What ended a read: a defect of the entry, or a stop the reader's bounds
/// raised, which is carried and never refused.
enum Defect {
    Refused(Box<Refused>),
    Stopped(filament_exact::Stop),
}

struct Refused {
    pointer: String,
    cause: EntryCause,
    original_inconclusive: Option<InconclusiveCause>,
}

/// A read of one entry: the entry or its refusal, or the stop that ended the
/// read.
pub type EntryRead = Result<Result<ResultEntry, ResultEntryRefusal>, filament_exact::Stop>;

impl From<filament_exact::Stop> for Defect {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl Defect {
    fn new(pointer: impl Into<String>, cause: EntryCause) -> Self {
        Self::Refused(Box::new(Refused {
            pointer: pointer.into(),
            cause,
            original_inconclusive: None,
        }))
    }

    /// The refusal of the item at `item_index`, or the carried stop.
    fn into_read<T>(
        self,
        item_index: usize,
    ) -> Result<Result<T, ResultEntryRefusal>, filament_exact::Stop> {
        match self {
            Self::Refused(refused) => Ok(Err(ResultEntryRefusal {
                item_index,
                pointer: refused.pointer,
                cause: refused.cause,
                original_inconclusive: refused.original_inconclusive,
            })),
            Self::Stopped(stop) => Err(stop),
        }
    }

    fn missing(pointer: String) -> Self {
        Self::new(pointer, EntryCause::MissingMember)
    }

    fn unknown(pointer: String) -> Self {
        Self::new(pointer, EntryCause::UnknownMember)
    }

    fn wrong_kind(pointer: String) -> Self {
        Self::new(pointer, EntryCause::WrongValueKind)
    }

    fn invalid(pointer: String) -> Self {
        Self::new(pointer, EntryCause::InvalidValue)
    }

    fn unknown_cause(pointer: String) -> Self {
        Self::new(pointer, EntryCause::UnknownCause)
    }

    fn unsupported(pointer: String, feature: &str) -> Self {
        Self::new(
            pointer,
            EntryCause::UnsupportedFeature {
                feature: feature.to_owned(),
            },
        )
    }
}

impl From<PluginResultRefusal> for Defect {
    fn from(refusal: PluginResultRefusal) -> Self {
        let fault = |cause: ValueFault| match cause {
            ValueFault::MissingMember => EntryCause::MissingMember,
            ValueFault::WrongValueKind => EntryCause::WrongValueKind,
            ValueFault::InvalidValue => EntryCause::InvalidValue,
        };
        match refusal {
            PluginResultRefusal::FslOnlyCause(_) => Self::unknown_cause("/cause/type".to_owned()),
            PluginResultRefusal::CoreOnlyBasis => Self::unknown_cause("/basis/type".to_owned()),
            PluginResultRefusal::MissingCounterexample { pointer, cause } => {
                Self::new(pointer, fault(cause))
            }
            PluginResultRefusal::UnknownSpelling { pointer } => Self::unknown_cause(pointer),
            PluginResultRefusal::MissingMember { pointer } => Self::missing(pointer),
            PluginResultRefusal::UnknownMember { pointer } => Self::unknown(pointer),
            PluginResultRefusal::Malformed { pointer, cause } => Self::new(pointer, fault(cause)),
            PluginResultRefusal::Unsupported { pointer, feature } => {
                Self::unsupported(pointer, &feature)
            }
            PluginResultRefusal::CertificationMismatch { expected, received } => Self::new(
                "/certification",
                EntryCause::CertificationMismatch {
                    expected: Some(expected),
                    actual: parse_certification(&received).unwrap_or(Certification::Uncertified),
                },
            ),
        }
    }
}

impl From<fsl_replay_base::proof_result::PluginInconclusiveRefused> for Defect {
    fn from(refused: fsl_replay_base::proof_result::PluginInconclusiveRefused) -> Self {
        let fsl_replay_base::proof_result::PluginInconclusiveRefused { refusal, original } =
            refused;
        let mut defect: Self = refusal.into();
        if let Self::Refused(refused) = &mut defect {
            refused.original_inconclusive = Some(original);
        }
        defect
    }
}

/// The nine FR-331 result values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ResultValue {
    Proved,
    Refuted,
    Tested,
    Measured,
    Inconclusive,
    Unsupported,
    Declined,
    Incomplete,
    Failed,
}

impl ResultValue {
    #[ix_trace_rs::string_edge]
    fn parse(text: &str) -> Option<Self> {
        Some(match text {
            "proved" => Self::Proved,
            "refuted" => Self::Refuted,
            "tested" => Self::Tested,
            "measured" => Self::Measured,
            "inconclusive" => Self::Inconclusive,
            "unsupported" => Self::Unsupported,
            "declined" => Self::Declined,
            "incomplete" => Self::Incomplete,
            "failed" => Self::Failed,
            _ => return None,
        })
    }

    /// The members this result requires, may carry, and the group of which
    /// exactly one is carried.
    const fn shape(self, scoped: bool) -> Shape {
        match self {
            Self::Proved if scoped => Shape {
                required: &["basis", "certification", "scope"],
                optional: &["certificate", "cross_check", "evidence"],
                one_of: &[],
            },
            Self::Proved => Shape {
                required: &["basis", "certification"],
                optional: &["certificate", "cross_check", "evidence"],
                one_of: &[],
            },
            Self::Refuted => Shape {
                required: &["counterexample"],
                optional: &["cause"],
                one_of: &[],
            },
            Self::Tested => Shape {
                required: &[],
                optional: &[],
                one_of: &[],
            },
            Self::Measured => Shape {
                required: &["verdict"],
                optional: &[],
                one_of: &[],
            },
            Self::Inconclusive if scoped => Shape {
                required: &["cause", "scope"],
                optional: &[],
                one_of: &[],
            },
            Self::Inconclusive => Shape {
                required: &["cause"],
                optional: &[],
                one_of: &[],
            },
            Self::Unsupported | Self::Failed => Shape {
                required: &[],
                optional: &[],
                one_of: &["cause", "diagnostic"],
            },
            Self::Declined => Shape {
                required: &["cause", "diagnostic"],
                optional: &[],
                one_of: &[],
            },
            Self::Incomplete => Shape {
                required: &["cause"],
                optional: &["task_search"],
                one_of: &[],
            },
        }
    }
}

struct Shape {
    required: &'static [&'static str],
    optional: &'static [&'static str],
    one_of: &'static [&'static str],
}

/// The members every entry carries.
const COMMON: [&str; 4] = ["backend", "kind", "request_index", "result"];

#[ix_trace_rs::string_edge]
fn parse_certification(text: &str) -> Option<Certification> {
    match text {
        "certified" => Some(Certification::Certified),
        "uncertified" => Some(Certification::Uncertified),
        "trusted" => Some(Certification::Trusted),
        _ => None,
    }
}

/// Read one FR-331 result entry. `item_index` is the result item the entry
/// answers, kept in the refusal.
///
/// # Errors
///
/// [`ResultEntryRefusal`] naming the first defect in FR-331's reading order.
pub fn read_result_entry(
    entry: &Value,
    item_index: usize,
    origin: ProviderParty,
    exec: &Exec<'_>,
) -> EntryRead {
    match read_entry(entry, origin, None, exec) {
        Ok(entry) => Ok(Ok(entry)),
        Err(defect) => defect.into_read(item_index),
    }
}

/// Read the FR-331 result of an emitted proof using the host's checked receipt.
/// The receipt supplies the original kind, request index, backend and proof scope.
#[implements("FSpec-FR-331-AC-99")]
pub fn read_linked_result_entry(
    entry: &Value,
    admitted: AdmittedProofScope<'_>,
    exec: &Exec<'_>,
) -> EntryRead {
    let item_index = admitted.index().get();
    match read_entry(entry, ProviderParty::FirstParty, Some(admitted), exec) {
        Ok(entry) => Ok(Ok(entry)),
        Err(defect) => defect.into_read(item_index),
    }
}

/// Read an analyze item's nested accounting record through the native FR-331 reader.
///
/// Analyze carries the request index and kind at the item/request level and
/// counterexample evidence beside its record. This adapter preserves the native
/// record reader, while the caller must validate that evidence and bind the
/// returned identity to its admitted operation. Only proved, refuted,
/// inconclusive, incomplete and typed spill failures are represented here;
/// other native families refuse without coarsening their typed facts.
///
/// # Errors
/// Returns the original native record refusal, including unsupported native forms.
#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-34")]
#[implements("FR-621-AC-33", "FR-255-AC-12")]
#[implements("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
pub fn read_analyze_record(
    record: &Value,
    request_index: u64,
    kind: &str,
    origin: ProviderParty,
    counterexample: bool,
    exec: &Exec<'_>,
) -> EntryRead {
    let Ok(index) = usize::try_from(request_index) else {
        return Defect::new("/request_index", EntryCause::InvalidValue).into_read(usize::MAX);
    };
    match analyze_record(
        record,
        (request_index, index),
        kind,
        origin,
        counterexample,
        exec,
    ) {
        Ok(entry) => Ok(Ok(entry)),
        Err(defect) => defect.into_read(index),
    }
}

fn analyze_record(
    record: &Value,
    (request_index, index): (u64, usize),
    kind: &str,
    origin: ProviderParty,
    counterexample: bool,
    exec: &Exec<'_>,
) -> Result<ResultEntry, Defect> {
    let fault = |pointer: &str, cause| Defect::new(pointer, cause);
    let Value::Object(record) = record else {
        return Err(fault("", EntryCause::WrongValueKind));
    };
    if record.get("settled_by").and_then(Value::as_str) != Some("result") {
        return Err(fault(
            "/settled_by",
            EntryCause::UnsupportedFeature {
                feature: "disposition accounting record".to_owned(),
            },
        ));
    }
    for name in ["request_index", "kind", "counterexample"] {
        if record.contains_key(name) {
            return Err(fault(&format!("/{name}"), EntryCause::UnknownMember));
        }
    }
    match record
        .get("result")
        .and_then(Value::as_str)
        .and_then(ResultValue::parse)
    {
        Some(
            ResultValue::Proved
            | ResultValue::Refuted
            | ResultValue::Inconclusive
            | ResultValue::Incomplete,
        )
        | None => {}
        Some(ResultValue::Failed)
            if record
                .get("cause")
                .and_then(|cause| cause.get("type"))
                .is_some_and(|tag| tag == "spill-storage-failed") => {}
        Some(_) => {
            return Err(fault(
                "/result",
                EntryCause::UnsupportedFeature {
                    feature: "native analyze terminal family".to_owned(),
                },
            ))
        }
    }
    let mut entry = record.clone();
    entry.remove("settled_by");
    if let Some(cause) = entry.remove("cause") {
        match cause {
            Value::Null
                if matches!(
                    entry.get("result").and_then(Value::as_str),
                    Some("proved" | "refuted")
                ) => {}
            Value::Object(mut cause)
                if cause
                    .get("type")
                    .is_some_and(|tag| tag == "spill-storage-failed")
                    && entry["result"] == "failed" =>
            {
                search::native_counter(&mut cause, "segment")?;
                entry.insert("cause".to_owned(), Value::Object(cause));
            }
            Value::Object(mut cause) => {
                if cause.contains_key("type") {
                    return Err(fault("/cause/type", EntryCause::UnknownMember));
                }
                let kind = cause
                    .remove("kind")
                    .ok_or_else(|| fault("/cause/kind", EntryCause::MissingMember))?;
                if kind == "fingerprint-collision-bound" {
                    search::native_fingerprint(&mut cause)?;
                }
                cause.insert("type".to_owned(), kind);
                entry.insert("cause".to_owned(), Value::Object(cause));
            }
            other => {
                entry.insert("cause".to_owned(), other);
            }
        }
    } else {
        return Err(fault("/cause", EntryCause::MissingMember));
    }
    entry.insert("request_index".to_owned(), request_index.into());
    entry.insert("kind".to_owned(), kind.into());
    if counterexample {
        entry.insert("counterexample".to_owned(), 1.into());
    }
    let result = read_entry(&Value::Object(entry), origin, None, exec).map_err(|mut defect| {
        if let Defect::Refused(refused) = &mut defect {
            if refused.pointer == "/cause/type" {
                refused.pointer = "/cause/kind".to_owned();
            }
        }
        defect
    })?;
    let limit_reached = record.get("cause").filter(|cause| {
        cause
            .get("kind")
            .is_some_and(|kind| kind == "limit-reached")
    });
    if let (Some(cause), Some(reached)) = (limit_reached, &result.stop) {
        if cause.get("required").is_some() {
            return Err(fault(
                "/cause/required",
                EntryCause::UnsupportedFeature {
                    feature: "statistical prerequisite limits".to_owned(),
                },
            ));
        }
        if reached
            .setting
            .and_then(ModelCheckLimit::native_search_limit)
            .is_none()
        {
            return Err(fault(
                "/cause/limit",
                EntryCause::UnsupportedFeature {
                    feature: reached.setting.unwrap_or_default().to_owned(),
                },
            ));
        }
    }
    Ok(result)
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-18")]
fn read_entry(
    entry: &Value,
    origin: ProviderParty,
    admitted: Option<AdmittedProofScope<'_>>,
    exec: &Exec<'_>,
) -> Result<ResultEntry, Defect> {
    // Step 1.
    let Value::Object(members) = entry else {
        return Err(Defect::wrong_kind(String::new()));
    };
    // Step 2.
    let result = match members.get("result") {
        None => return Err(Defect::missing("/result".to_owned())),
        Some(Value::String(text)) => {
            ResultValue::parse(text).ok_or_else(|| Defect::invalid("/result".to_owned()))?
        }
        Some(_) => return Err(Defect::wrong_kind("/result".to_owned())),
    };
    // Step 3.
    if result == ResultValue::Measured {
        for name in ["basis", "truth"] {
            if members.contains_key(name) {
                return Err(Defect::new(child("", name), EntryCause::MeasuredWithTruth));
            }
        }
    }
    let linked_backend = admitted.as_ref().map(|receipt| receipt.backend().as_str());
    let withheld = result == ResultValue::Inconclusive
        && linked_backend.is_some()
        && members
            .get("cause")
            .and_then(|cause| cause.get("type"))
            .and_then(Value::as_str)
            == Some("proof-not-certified");
    let proof_basis = if withheld {
        members.get("cause").and_then(|cause| cause.get("basis"))
    } else {
        members.get("basis")
    };
    let basis_kind = proof_basis
        .and_then(|basis| basis.get("type"))
        .and_then(Value::as_str);
    let scoped = matches!(
        (linked_backend, basis_kind),
        (Some("kani"), Some("bounded-proof")) | (Some("verus"), Some("verus"))
    ) && (result == ResultValue::Proved || withheld);
    let shape = result.shape(scoped);
    // Step 4.
    check_required(members, &shape)?;
    // Step 5.
    check_defined(members, &shape)?;
    if let Some(receipt) = &admitted {
        check_linked_identity(members, receipt)?;
    }
    let verus_operation = linked_backend == Some("verus")
        && members.get("kind").and_then(Value::as_str) == Some("operation-contract");
    let kani_proof = linked_backend == Some("kani")
        && matches!(
            members.get("kind").and_then(Value::as_str),
            Some("value-validity" | "operation-contract")
        );
    if result == ResultValue::Proved
        && ((members.get("backend").and_then(Value::as_str) == Some("kani")
            && basis_kind == Some("bounded-proof")
            && !scoped)
            || (linked_backend.is_some() && !scoped))
    {
        return Err(Defect::unknown_cause("/basis/type".to_owned()));
    }
    if !verus_operation {
        for (member, spelling) in [("basis", "verus"), ("cause", "verus-obligation-unproved")] {
            if members
                .get(member)
                .and_then(|value| value.get("type"))
                .and_then(Value::as_str)
                == Some(spelling)
            {
                return Err(Defect::unknown_cause(format!("/{member}/type")));
            }
        }
    }
    if members.get("kind").and_then(Value::as_str) == Some("global-conformance") {
        read_recording_result_entry(entry).map_err(|error| match error {
            OutcomeReadError::Recording { cause, pointer, .. } => Defect::new(
                pointer,
                match cause {
                    RecordingResultCause::MissingMember => EntryCause::MissingMember,
                    RecordingResultCause::UnknownMember => EntryCause::UnknownMember,
                    RecordingResultCause::InvalidValue => EntryCause::InvalidValue,
                },
            ),
            // This value-only reader constructs only the Recording variant; byte,
            // schema and accounting errors belong to the enclosing document reader.
            OutcomeReadError::Diagnostics(_)
            | OutcomeReadError::Canonical(_)
            | OutcomeReadError::Encoding(_)
            | OutcomeReadError::Schema(_)
            | OutcomeReadError::SchemaDefinition(_)
            | OutcomeReadError::Member { .. } => {
                unreachable!("recording subtree reader returned a document-level error")
            }
        })?;
    }
    // Step 6.
    let certification = if result == ResultValue::Proved {
        Some(read_certification(members, origin, kani_proof)?)
    } else {
        None
    };
    // Step 7: the basis or cause, then each remaining member in name order.
    let mut main = Main::None;
    if withheld {
        main = Main::WithheldBasis(read_withheld_basis(member(members, "cause")?)?);
    } else if result == ResultValue::Proved {
        main = Main::Basis(read_basis(member(members, "basis")?, origin)?);
    } else if let Some(cause) = members.get("cause") {
        main = Main::Cause(read_cause(result, cause, kani_proof, verus_operation)?);
    }
    let mut names: Vec<&String> = members.keys().collect();
    names.sort_by(|left, right| name_order(left, right));
    let mut rest = Rest::default();
    for name in names {
        let value = member(members, name)?;
        let pointer = child("", name);
        match name.as_str() {
            "backend" => rest.backend = Some(read_backend(value, &pointer)?),
            "kind" => rest.kind = Some(read_kind(value, &pointer)?),
            "request_index" => rest.request_index = Some(read_count(value, &pointer)?),
            "counterexample" => {
                read_count(value, &pointer)?;
            }
            "diagnostic" => rest.diagnostic = Some(read_diagnostic(value, &pointer)?),
            "certificate" | "cross_check" | "evidence" | "verdict" => {
                return Err(Defect::unsupported(pointer, name));
            }
            "task_search" => rest.task_search = Some(read_task_search(value, exec)?),
            "scope" => {
                let Some(receipt) = &admitted else {
                    return Err(Defect::unknown(pointer));
                };
                check_linked_scope(value, receipt.scope(), exec)?;
            }
            // `basis`, `cause`, `certification` and `result` are read above.
            _ => {}
        }
    }
    if let (true, Some(receipt)) = (scoped, admitted) {
        main = read_scoped_proof(main, receipt, exec)?;
    }
    assemble(result, origin, certification, main, rest)
}

fn check_linked_identity(
    members: &Map<String, Value>,
    receipt: &AdmittedProofScope<'_>,
) -> Result<(), Defect> {
    if read_backend(member(members, "backend")?, "/backend")? != *receipt.backend() {
        return Err(Defect::invalid("/backend".to_owned()));
    }
    let kind = read_kind(member(members, "kind")?, "/kind")?;
    if !matches!(
        (kind, receipt.kind()),
        (ClaimKind::ValueValidity, CapabilityKind::ValueValidity)
            | (
                ClaimKind::OperationContract,
                CapabilityKind::OperationContract
            )
    ) {
        return Err(Defect::invalid("/kind".to_owned()));
    }
    let index = read_count(member(members, "request_index")?, "/request_index")?;
    if usize::try_from(index).ok() != Some(receipt.index().get()) {
        return Err(Defect::invalid("/request_index".to_owned()));
    }
    Ok(())
}

fn check_linked_scope(value: &Value, expected: &[Value], exec: &Exec<'_>) -> Result<(), Defect> {
    let rows = value
        .as_array()
        .ok_or_else(|| Defect::wrong_kind("/scope".to_owned()))?;
    for (position, (entry, expected)) in rows.iter().zip(expected).enumerate() {
        exec.bounds().poll()?;
        if entry != expected {
            return Err(Defect::invalid(format!("/scope/{position}")));
        }
    }
    if rows.len() != expected.len() {
        return Err(Defect::invalid(format!(
            "/scope/{}",
            rows.len().min(expected.len())
        )));
    }
    Ok(())
}

fn read_scoped_proof(
    basis: Main,
    receipt: AdmittedProofScope<'_>,
    exec: &Exec<'_>,
) -> Result<Main, Defect> {
    let (basis, withheld) = match basis {
        Main::Basis(basis) => (basis, false),
        Main::WithheldBasis(basis) => (basis, true),
        _ => return Err(Defect::invalid("/basis".to_owned())),
    };
    let pointer = if withheld { "/cause/basis" } else { "/basis" };
    if let ProofBasis::Verus { function, .. } = &basis {
        if !receipt.matches_verus_function(function) {
            return Err(Defect::invalid(format!("{pointer}/function")));
        }
    }
    let proof = TerminalRecord::observe_linked_proof(basis, receipt)
        .map_err(|_| Defect::invalid(pointer.to_owned()))?;
    if withheld {
        let retained = Box::new(proof)
            .require_certified(exec.bounds(), exec.storage().budget())
            .map_err(|(_, stop)| stop)?;
        Ok(Main::Linked(*retained))
    } else {
        Ok(Main::Linked(proof))
    }
}

fn member<'a>(members: &'a Map<String, Value>, name: &str) -> Result<&'a Value, Defect> {
    members
        .get(name)
        .ok_or_else(|| Defect::missing(child("", name)))
}

fn check_required(members: &Map<String, Value>, shape: &Shape) -> Result<(), Defect> {
    let mut absent: Vec<&str> = COMMON
        .iter()
        .chain(shape.required)
        .copied()
        .filter(|name| !members.contains_key(*name))
        .collect();
    if !shape.one_of.is_empty() && !shape.one_of.iter().any(|name| members.contains_key(*name)) {
        absent.push(shape.one_of[0]);
    }
    absent.sort_by(|left, right| name_order(left, right));
    match absent.first() {
        Some(name) => Err(Defect::missing(child("", name))),
        None => Ok(()),
    }
}

#[implements("FR-990-AC-17")]
fn check_defined(members: &Map<String, Value>, shape: &Shape) -> Result<(), Defect> {
    let mut undefined: Vec<&str> = members
        .keys()
        .map(String::as_str)
        .filter(|name| {
            !COMMON.contains(name)
                && !shape.required.contains(name)
                && !shape.optional.contains(name)
                && !shape.one_of.contains(name)
                && !(members.get("kind").and_then(Value::as_str) == Some("global-conformance")
                    && is_recording_result_entry(members)
                    && is_recording_result_member(name))
        })
        .collect();
    // Exactly one of a group: the later one in member-name order is the
    // member the result does not define.
    let carried: Vec<&str> = shape
        .one_of
        .iter()
        .copied()
        .filter(|name| members.contains_key(*name))
        .collect();
    if carried.len() > 1 {
        undefined.extend(carried.iter().skip(1));
    }
    undefined.sort_by(|left, right| name_order(left, right));
    match undefined.first() {
        Some(name) => Err(Defect::unknown(child("", name))),
        None => Ok(()),
    }
}

/// The certification the Certification table fixes for a proof, from the raw
/// basis: `None` when it leaves the choice between `certified` and
/// `uncertified` to a check the entry does not show.
#[ix_trace_rs::string_edge]
fn expected_certification(origin: ProviderParty, basis: Option<&Value>) -> Option<Certification> {
    if origin == ProviderParty::ThirdParty {
        return Some(Certification::Trusted);
    }
    let basis = basis?.as_object()?;
    match basis.get("type")?.as_str()? {
        "bounded-proof" | "exact-value" | "value-bounds" | "zone-certified" | "closed-form"
        | "witnessed" => Some(Certification::Certified),
        "bounded-solver" | "inductive-solver" | "verus" => Some(Certification::Uncertified),
        "reduced" => {
            let reductions = basis.get("reductions")?.as_array()?;
            let mut copy_swap_only = true;
            for reduction in reductions {
                match reduction.get("reduction")?.as_str()? {
                    "copy-swap" => {}
                    "symmetry" | "partial-order" => copy_swap_only = false,
                    _ => return None,
                }
            }
            Some(if copy_swap_only {
                Certification::Certified
            } else {
                Certification::Uncertified
            })
        }
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn read_certification(
    members: &Map<String, Value>,
    origin: ProviderParty,
    linked_kani: bool,
) -> Result<Certification, Defect> {
    const POINTER: &str = "/certification";
    let value = member(members, "certification")?;
    if origin == ProviderParty::ThirdParty {
        read_plugin_certification(Some(value), ProviderParty::ThirdParty)?;
        return Ok(Certification::Trusted);
    }
    let text = value
        .as_str()
        .ok_or_else(|| Defect::wrong_kind(POINTER.to_owned()))?;
    let actual = parse_certification(text).ok_or_else(|| Defect::invalid(POINTER.to_owned()))?;
    let expected = if linked_kani
        && members
            .get("basis")
            .and_then(|basis| basis.get("type"))
            .and_then(Value::as_str)
            == Some("bounded-proof")
    {
        Some(Certification::Uncertified)
    } else {
        expected_certification(origin, members.get("basis"))
    };
    let admitted = match expected {
        Some(expected) => actual == expected,
        None => actual != Certification::Trusted,
    };
    if admitted {
        Ok(actual)
    } else {
        Err(Defect::new(
            POINTER,
            EntryCause::CertificationMismatch { expected, actual },
        ))
    }
}

/// The value of a `basis` or `cause` member, read before the other members.
enum Main {
    None,
    Basis(ProofBasis),
    WithheldBasis(ProofBasis),
    Linked(TerminalRecord),
    Cause(CauseValue),
}

/// The members read after `basis` and `cause`.
#[derive(Default)]
struct Rest {
    backend: Option<BackendId>,
    kind: Option<ClaimKind>,
    request_index: Option<u64>,
    diagnostic: Option<Diagnostic>,
    task_search: Option<TaskSearchEvidence>,
}

struct Diagnostic {
    code: String,
    wire: Value,
    not_digitisable: Option<NotDigitisable>,
}

/// A cause as the planner holds it.
enum CauseValue {
    Spill(fsl_replay_base::proof_result::SpillStorageFailure),
    ToolFailure(fsl_replay_base::proof_result::ToolFailure),
    Inconclusive(InconclusiveCause),
    Unsupported(UnavailabilityCause),
    Incomplete(IncompleteCause, Option<StopRecord>, bool),
    Declined(ProofRefusalCause),
    /// `refuted`'s optional cause, `failed`'s `tool-failure`: nothing the
    /// planner keeps.
    Plain,
}

#[ix_trace_rs::string_edge]
fn read_basis(value: &Value, origin: ProviderParty) -> Result<ProofBasis, Defect> {
    if origin == ProviderParty::FirstParty {
        if let Some(kind) = value.get("type").and_then(Value::as_str) {
            match kind {
                "bounded-proof" => {
                    let (members, _) = typed_object(value, "basis", BOUNDED_PROOF)?;
                    let checks =
                        read_count(member_of(members, "checks", "/basis")?, "/basis/checks")?;
                    return match u32::try_from(checks) {
                        Ok(success_checks) if success_checks > 0 => {
                            Ok(ProofBasis::Checks { success_checks })
                        }
                        _ => Err(Defect::invalid("/basis/checks".to_owned())),
                    };
                }
                "verus" => return verus_basis(value),
                // A basis whose certificate or evidence the planner cannot
                // hold.
                "exact-value" | "value-bounds" | "zone-certified" | "closed-form" | "witnessed" => {
                    return Err(Defect::unsupported("/basis/type".to_owned(), kind));
                }
                _ => {}
            }
        }
    }
    Ok(read_plugin_basis(value)??)
}

fn read_withheld_basis(value: &Value) -> Result<ProofBasis, Defect> {
    const WITHHELD: Table = &[("proof-not-certified", &["basis", "certification"], &[])];
    let (cause, _) = typed_object(value, "cause", WITHHELD)?;
    if member_of(cause, "certification", "/cause")?.as_str() != Some("uncertified") {
        return Err(Defect::invalid("/cause/certification".to_owned()));
    }
    read_basis(
        member_of(cause, "basis", "/cause")?,
        ProviderParty::FirstParty,
    )
    .map_err(|mut defect| {
        if let Defect::Refused(refused) = &mut defect {
            refused.pointer.insert_str(0, "/cause");
        }
        defect
    })
}

type Table = &'static [(
    &'static str,
    &'static [&'static str],
    &'static [&'static str],
)];

const BOUNDED_PROOF: Table = &[("bounded-proof", &["checks"], &[])];

#[implements("FSpec-FR-331-AC-91")]
fn verus_basis(value: &Value) -> Result<ProofBasis, Defect> {
    use fsl_replay_base::proof_result::VerusProofTool;

    const BASIS: Table = &[("verus", &["function", "tool"], &[])];
    let (basis, _) = typed_object(value, "basis", BASIS)?;
    let strings = |value: &Value, pointer: &str| {
        value
            .as_array()
            .ok_or_else(|| Defect::wrong_kind(pointer.to_owned()))?
            .iter()
            .enumerate()
            .map(|(index, value)| read_text(value, &format!("{pointer}/{index}")))
            .collect::<Result<Vec<_>, _>>()
    };
    let function = strings(member_of(basis, "function", "/basis")?, "/basis/function")?;
    if function.is_empty() || function.iter().any(String::is_empty) {
        return Err(Defect::invalid("/basis/function".to_owned()));
    }
    let tool = member_of(basis, "tool", "/basis")?
        .as_object()
        .ok_or_else(|| Defect::wrong_kind("/basis/tool".to_owned()))?;
    check_task_members(tool, &["name", "version", "options"], "/basis/tool")?;
    let name = read_text(member_of(tool, "name", "/basis/tool")?, "/basis/tool/name")?;
    if name != "verus" {
        return Err(Defect::invalid("/basis/tool/name".to_owned()));
    }
    let version = read_text(
        member_of(tool, "version", "/basis/tool")?,
        "/basis/tool/version",
    )?;
    if version.is_empty() {
        return Err(Defect::invalid("/basis/tool/version".to_owned()));
    }
    let options = strings(
        member_of(tool, "options", "/basis/tool")?,
        "/basis/tool/options",
    )?;
    Ok(ProofBasis::Verus {
        function,
        tool: VerusProofTool {
            name,
            version,
            options,
        },
    })
}

const INCOMPLETE: Table = &[
    ("stopped", &["stop"], &[]),
    (
        "limit-reached",
        &["limit", "setting", "value"],
        &["required"],
    ),
    ("cancelled", &["source"], &[]),
    ("timed-out", &[], &[]),
    ("bounded-search-incomplete", &["reason"], &[]),
    ("precision-budget", &["lower", "upper"], &[]),
    (IdleTailUndecided::CAUSE, &["reason", "state"], &[]),
];

const UNSUPPORTED: Table = &[
    ("missing-confidence", &[], &[]),
    ("every-scheduler", &[], &[]),
    ("exact-only-form", &[], &[]),
    ("confidence-beyond-precision", &[], &[]),
    (
        "not-markov",
        &["post_state_count", "post_states", "state", "transition"],
        &[],
    ),
    // Exactly one of `identity` and `idle_tail` (`check_not_stochastic`).
    ("not-stochastic", &["state"], &["identity", "idle_tail"]),
    ("total-above-draw-range", &["total"], &[]),
    ("zero-weight-component", &["component"], &[]),
    ("delay-distribution", &["operation"], &[]),
    ("strict-clock-constraint", &["locus"], &[]),
    ("zero-delay-cycle", &["states"], &[]),
    ("timed-form-shape", &["locus"], &[]),
    ("punctual-interval", &["locus"], &[]),
    ("stopwatch-required", &[], &[]),
    ("weak-access-shape", &["shape", "site", "transition"], &[]),
    ("recovery-view", &["predicate"], &[]),
];

const DECLINED: Table = &[
    ("refused", &[], &[]),
    ("invalid-input", &[], &[]),
    ("incomplete-input", &[], &[]),
];

const REFUTED: Table = &[("undefined-evaluation", &["cause", "where"], &[])];

const FAILED: Table = &[("tool-failure", &["defect"], &["limit", "value"])];

const TASK_SEARCH: Table = &[(
    "task-search-frontier",
    &["identity", "nodes", "edges", "frontier"],
    &["limit", "stop"],
)];

const TASK_SEARCH_LIMIT: Table = &[("limit-reached", &["limit", "value", "setting"], &[])];

/// The ordered check of a typed `cause` object: its kind, `type` member
/// (absence, kind, spelling), then its required and undefined payload
/// members. Returns the payload and the spelling.
#[ix_trace_rs::string_edge]
fn typed_object<'a>(
    value: &'a Value,
    member_name: &str,
    table: Table,
) -> Result<(&'a Map<String, Value>, &'static str), Defect> {
    let base = child("", member_name);
    let Value::Object(members) = value else {
        return Err(Defect::wrong_kind(base));
    };
    let type_pointer = child(&base, "type");
    let kind = match members.get("type") {
        None => return Err(Defect::missing(type_pointer)),
        Some(Value::String(kind)) => kind.as_str(),
        Some(_) => return Err(Defect::wrong_kind(type_pointer)),
    };
    let Some((name, required, optional)) = table.iter().find(|(name, _, _)| *name == kind) else {
        return Err(Defect::unknown_cause(type_pointer));
    };
    let mut absent: Vec<&str> = required
        .iter()
        .copied()
        .filter(|payload| !members.contains_key(*payload))
        .collect();
    absent.sort_by(|left, right| name_order(left, right));
    if let Some(payload) = absent.first() {
        return Err(Defect::missing(child(&base, payload)));
    }
    let mut undefined: Vec<&str> = members
        .keys()
        .map(String::as_str)
        .filter(|payload| {
            *payload != "type" && !required.contains(payload) && !optional.contains(payload)
        })
        .collect();
    undefined.sort_by(|left, right| name_order(left, right));
    if let Some(payload) = undefined.first() {
        return Err(Defect::unknown(child(&base, payload)));
    }
    Ok((members, name))
}

fn member_of<'a>(
    members: &'a Map<String, Value>,
    name: &str,
    base: &str,
) -> Result<&'a Value, Defect> {
    members
        .get(name)
        .ok_or_else(|| Defect::missing(child(base, name)))
}

/// FSpec FR-331: a `not-stochastic` cause names either the identity at fault
/// or an idle tail, never both or neither, and `idle_tail` is `true`.
fn check_not_stochastic(members: &Map<String, Value>) -> Result<(), Defect> {
    match (members.get("identity"), members.get("idle_tail")) {
        (Some(_), None) | (None, Some(Value::Bool(true))) => Ok(()),
        (None, None) => Err(Defect::missing("/cause/identity".to_owned())),
        (Some(_), Some(_)) => Err(Defect::unknown("/cause/idle_tail".to_owned())),
        (None, Some(_)) => Err(Defect::invalid("/cause/idle_tail".to_owned())),
    }
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-77")]
fn read_cause(
    result: ResultValue,
    value: &Value,
    linked_kani: bool,
    linked_verus: bool,
) -> Result<CauseValue, Defect> {
    match result {
        ResultValue::Inconclusive => {
            read_inconclusive(value, linked_kani).map(CauseValue::Inconclusive)
        }
        ResultValue::Incomplete => read_incomplete(value, linked_kani, linked_verus),
        ResultValue::Unsupported => {
            let (members, name) = typed_object(value, "cause", UNSUPPORTED)?;
            if name == "not-stochastic" {
                check_not_stochastic(members)?;
            }
            match name {
                "confidence-beyond-precision" => Ok(CauseValue::Unsupported(
                    UnavailabilityCause::ConfidenceBeyondPrecision,
                )),
                other => Err(Defect::unsupported("/cause/type".to_owned(), other)),
            }
        }
        ResultValue::Declined => {
            let (_, name) = typed_object(value, "cause", DECLINED)?;
            Ok(CauseValue::Declined(match name {
                "refused" => ProofRefusalCause::Refused,
                "invalid-input" => ProofRefusalCause::InvalidInput,
                _ => ProofRefusalCause::IncompleteInput,
            }))
        }
        ResultValue::Refuted => {
            let (_, name) = typed_object(value, "cause", REFUTED)?;
            Err(Defect::unsupported("/cause/type".to_owned(), name))
        }
        ResultValue::Failed => {
            if value
                .get("type")
                .is_some_and(|kind| kind == "spill-storage-failed")
            {
                return search::storage(value).map(CauseValue::Spill);
            }
            let (members, _) = typed_object(value, "cause", FAILED)?;
            if members.get("defect").and_then(Value::as_str) == Some("observed-memory-limit") {
                let limit = read_count(member_of(members, "limit", "/cause")?, "/cause/limit")?;
                let value = read_count(member_of(members, "value", "/cause")?, "/cause/value")?;
                if value <= limit {
                    return Err(Defect::invalid("/cause/value".to_owned()));
                }
                return Ok(CauseValue::ToolFailure(
                    fsl_replay_base::proof_result::ToolFailure::ObservedMemoryLimit {
                        limit,
                        value,
                    },
                ));
            }
            let mut native = members.clone();
            let kind = native
                .remove("type")
                .ok_or_else(|| Defect::missing("/cause/type".to_owned()))?;
            native.insert("kind".to_owned(), kind);
            let failure =
                fsl_replay_base::proof_result::ToolFailure::read_cause(&Value::Object(native))
                    .ok_or_else(|| Defect::invalid("/cause/defect".to_owned()))?;
            Ok(CauseValue::ToolFailure(failure))
        }
        // `proved`, `tested` and `measured` define no `cause`.
        ResultValue::Proved | ResultValue::Tested | ResultValue::Measured => Ok(CauseValue::Plain),
    }
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-76")]
fn read_inconclusive(value: &Value, linked_kani: bool) -> Result<InconclusiveCause, Defect> {
    // A first-party cause the plugin reader's table leaves out. Every one is
    // read here, before the plugin reader, because that reader refuses the
    // core-only causes as a plugin may not send them.
    if let Some(kind) = value.get("type").and_then(Value::as_str) {
        match kind {
            "unwind" if linked_kani => {
                typed_object(value, "cause", &[("unwind", &[], &[])])?;
                return Ok(InconclusiveCause::KaniUnwind);
            }
            "replay-refused" if linked_kani => {
                typed_object(value, "cause", &[("replay-refused", &[], &[])])?;
                return Ok(InconclusiveCause::ReplayRefused(Code::InvalidResult));
            }
            "fingerprint-collision-bound" => return search::collision(value),
            "verus-obligation-unproved" => {
                const VERUS_CAUSE: Table = &[("verus-obligation-unproved", &[], &[])];
                typed_object(value, "cause", VERUS_CAUSE)?;
                return Ok(InconclusiveCause::VerusObligationUnproved);
            }
            "kani_vacuous_proof" | "refuted-ignoring-constraints" => {
                const NO_PAYLOAD: Table = &[
                    ("kani_vacuous_proof", &[], &[]),
                    ("refuted-ignoring-constraints", &[], &[]),
                ];
                typed_object(value, "cause", NO_PAYLOAD)?;
                return Ok(if kind == "kani_vacuous_proof" {
                    InconclusiveCause::KaniVacuousProof
                } else {
                    InconclusiveCause::RefutedIgnoringConstraints
                });
            }
            "replay-parity" | "replay-refused" | "cross-check-disagreement" => {
                return Err(Defect::unsupported("/cause/type".to_owned(), kind));
            }
            _ => {}
        }
    }
    Ok(read_plugin_inconclusive_cause(value)??)
}

#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-34", "FR-286-AC-5")]
fn read_stop_record(value: &Value, pointer: &str) -> Result<StopRecord, Defect> {
    use fsl_replay_spine::spine::native_result::read_result_entry_stop;

    read_result_entry_stop(value).map_err(|error| {
        let member = format!("{pointer}{}", error.member.as_str());
        let message = error.source.to_string();
        if message.starts_with("missing field ") {
            Defect::missing(member)
        } else if message.starts_with("unknown field ") {
            Defect::unknown(member)
        } else if message.starts_with("invalid type:") {
            Defect::wrong_kind(member)
        } else if let Some(setting) = value.get("setting").and_then(Value::as_str).filter(|_| {
            matches!(
                message.as_str(),
                "stop.setting: unknown stop setting"
                    | "stop.setting: stop cause disagrees with its setting"
            )
        }) {
            Defect::unsupported(member, setting)
        } else {
            Defect::invalid(member)
        }
    })
}

/// FSpec FR-331's `limit-reached` payload as the FR-286 record of the named
/// limit; `required`, when written, is the count the run needed.
#[ix_trace_rs::string_edge]
fn read_limit_reached(
    members: &Map<String, Value>,
    base: &str,
    linked_kani: bool,
    linked_verus: bool,
) -> Result<StopRecord, Defect> {
    let limit = read_text(member_of(members, "limit", base)?, &child(base, "limit"))?;
    let setting = read_text(
        member_of(members, "setting", base)?,
        &child(base, "setting"),
    )?;
    let reached = ModelCheckLimit::from_wire(&limit, &setting)
        .ok_or_else(|| Defect::unsupported(child(base, "limit"), &setting))?;
    let admitted = match reached {
        ModelCheckLimit::VerusMemory | ModelCheckLimit::VerusSolverResource => linked_verus,
        ModelCheckLimit::KaniMemory => linked_kani,
        _ => true,
    };
    if !admitted {
        return Err(Defect::unsupported(child(base, "limit"), &setting));
    }
    let raw_value = member_of(members, "value", base)?;
    let pointer = child(base, "value");
    let value = if reached == ModelCheckLimit::VerusSolverResource {
        let value = read_positive_decimal(raw_value, &pointer)?;
        let fixed = fsl_replay_base::model_check::limits::VERUS_SOLVER_RLIMIT;
        if value != fixed.to_string() {
            return Err(Defect::invalid(pointer));
        }
        fixed
    } else {
        read_count(raw_value, &pointer)?
    };
    let needed = match members.get("required") {
        None => None,
        Some(raw) => Some(StopNeeded {
            amount: read_positive_decimal(raw, &child(base, "required"))?
                .parse()
                .map_or(Needed::Unrepresentable, Needed::Exact),
            unit: StopUnit::Count,
        }),
    };
    Ok(reached.stop_record(value, needed))
}

/// An exact positive integer written as canonical decimal text: digits only,
/// no sign, no leading zero, not zero.
fn read_positive_decimal(value: &Value, pointer: &str) -> Result<String, Defect> {
    let text = read_text(value, pointer)?;
    let canonical = matches!(text.as_bytes().first(), Some(b'1'..=b'9'))
        && text.bytes().all(|byte| byte.is_ascii_digit());
    if canonical {
        Ok(text)
    } else {
        Err(Defect::invalid(pointer.to_owned()))
    }
}

/// An `incomplete` cause a deadline or cancellation gave, which names no limit.
fn interrupted(source: CancelCause) -> CauseValue {
    CauseValue::Incomplete(
        IncompleteCause::Stopped {
            stop: Box::new(crate::settling::cancellation_stop(source)),
        },
        None,
        false,
    )
}

#[ix_trace_rs::string_edge]
fn read_incomplete(
    value: &Value,
    linked_kani: bool,
    linked_verus: bool,
) -> Result<CauseValue, Defect> {
    let (members, name) = typed_object(value, "cause", INCOMPLETE)?;
    match name {
        "limit-reached" => {
            let stop = read_limit_reached(members, "/cause", linked_kani, linked_verus)?;
            Ok(CauseValue::Incomplete(
                IncompleteCause::Stopped {
                    stop: Box::new(stop.clone()),
                },
                Some(stop),
                false,
            ))
        }
        "timed-out" => Ok(CauseValue::Incomplete(
            IncompleteCause::TimedOut,
            None,
            false,
        )),
        "cancelled" => {
            let source = member_of(members, "source", "/cause")?;
            match source.as_str() {
                Some("requested") => Ok(interrupted(CancelCause::Requested)),
                Some("deadline") => Ok(interrupted(CancelCause::Deadline)),
                Some(_) => Err(Defect::invalid("/cause/source".to_owned())),
                None => Err(Defect::wrong_kind("/cause/source".to_owned())),
            }
        }
        "stopped" => {
            let stop = read_stop_record(member_of(members, "stop", "/cause")?, "/cause/stop")?;
            Ok(CauseValue::Incomplete(
                IncompleteCause::Stopped {
                    stop: Box::new(stop.clone()),
                },
                Some(stop),
                false,
            ))
        }
        "bounded-search-incomplete" => {
            let reason = read_text(member_of(members, "reason", "/cause")?, "/cause/reason")?;
            match reason.as_str() {
                "unresolved-dynamics" => Ok(CauseValue::Incomplete(
                    IncompleteCause::UnresolvedDynamics,
                    None,
                    true,
                )),
                // A closed search has nothing open, so no `task_search`.
                "certificate-unchecked" => Ok(CauseValue::Incomplete(
                    IncompleteCause::CertificateUnchecked,
                    None,
                    false,
                )),
                _ => Err(Defect::invalid("/cause/reason".to_owned())),
            }
        }
        other => Err(Defect::unsupported("/cause/type".to_owned(), other)),
    }
}

fn read_task_search(value: &Value, exec: &Exec<'_>) -> Result<TaskSearchEvidence, Defect> {
    let (members, _) = typed_object(value, "task_search", TASK_SEARCH)?;
    let identity = member_of(members, "identity", "/task_search")?;
    let identity_members = identity
        .as_object()
        .ok_or_else(|| Defect::wrong_kind("/task_search/identity".to_owned()))?;
    check_task_members(
        identity_members,
        &["node_id", "model", "ordinal"],
        "/task_search/identity",
    )?;
    let node_id = identity
        .get("node_id")
        .ok_or_else(|| Defect::missing("/task_search/identity/node_id".to_owned()))?;
    // An analyze result holds the id as index segments of its package (FSpec
    // FR-322); an engine's own record holds the structural key.
    let node_key = match fsl_foundation::node_wire::node_key_from_json(
        node_id,
        exec.bounds(),
        exec.storage().budget(),
    ) {
        Ok(_) => true,
        Err(filament_exact::Stop::Semantic(_)) => false,
        Err(stop) => return Err(Defect::Stopped(stop)),
    };
    if !node_key
        && serde_json::from_value::<filament_contract_model::CheckedNodeId>(node_id.clone())
            .is_err()
    {
        return Err(Defect::invalid("/task_search/identity/node_id".to_owned()));
    }
    for required in ["node_id", "model", "ordinal"] {
        let path = format!("/task_search/identity/{required}");
        if !identity.get(required).is_some() {
            return Err(Defect::missing(path));
        }
    }
    let model = identity
        .get("model")
        .ok_or_else(|| Defect::missing("/task_search/identity/model".to_owned()))?;
    read_text(model, "/task_search/identity/model")?;
    let ordinal = identity
        .get("ordinal")
        .ok_or_else(|| Defect::missing("/task_search/identity/ordinal".to_owned()))?;
    read_count(ordinal, "/task_search/identity/ordinal")?;

    let raw_nodes = member_of(members, "nodes", "/task_search")?
        .as_array()
        .ok_or_else(|| Defect::wrong_kind("/task_search/nodes".to_owned()))?;
    if raw_nodes.is_empty() {
        return Err(Defect::invalid("/task_search/nodes".to_owned()));
    }
    let mut nodes = Vec::with_capacity(raw_nodes.len());
    for (index, raw) in raw_nodes.iter().enumerate() {
        let base = format!("/task_search/nodes/{index}");
        let object = raw
            .as_object()
            .ok_or_else(|| Defect::wrong_kind(base.clone()))?;
        check_task_members(object, &["state", "depth", "zone", "expanded"], &base)?;
        let state = object
            .get("state")
            .ok_or_else(|| Defect::missing(format!("{base}/state")))?;
        let state_base = format!("{base}/state");
        let state_object = state
            .as_object()
            .ok_or_else(|| Defect::wrong_kind(state_base.clone()))?;
        check_task_members(state_object, &StateLocus::MEMBERS, &state_base)?;
        let state_key = StateLocus::read(state)
            .map_err(|defect| {
                let at = format!("{state_base}{}", defect.pointer);
                match defect.kind {
                    WireDefectKind::Missing => Defect::missing(at),
                    WireDefectKind::UnknownMember => Defect::unknown(at),
                    WireDefectKind::WrongKind => Defect::wrong_kind(at),
                    WireDefectKind::Invalid | WireDefectKind::UnknownVariant => Defect::invalid(at),
                }
            })?
            .key_text();
        let depth = object
            .get("depth")
            .ok_or_else(|| Defect::missing(format!("{base}/depth")))?;
        let depth = read_count(depth, &format!("{base}/depth"))?;
        let zone = object
            .get("zone")
            .ok_or_else(|| Defect::missing(format!("{base}/zone")))?;
        read_task_zone(zone, &format!("{base}/zone"), exec)?;
        let expanded = object
            .get("expanded")
            .ok_or_else(|| Defect::missing(format!("{base}/expanded")))?;
        let expanded = expanded
            .as_bool()
            .ok_or_else(|| Defect::wrong_kind(format!("{base}/expanded")))?;
        nodes.push(TaskSearchNode {
            state_key,
            depth,
            zone: zone.clone(),
            expanded,
        });
    }

    let raw_edges = member_of(members, "edges", "/task_search")?
        .as_array()
        .ok_or_else(|| Defect::wrong_kind("/task_search/edges".to_owned()))?;
    let mut edges = Vec::with_capacity(raw_edges.len());
    for (index, raw) in raw_edges.iter().enumerate() {
        let base = format!("/task_search/edges/{index}");
        let object = raw
            .as_object()
            .ok_or_else(|| Defect::wrong_kind(base.clone()))?;
        check_task_members(object, &["node", "transition", "target"], &base)?;
        let node = read_count(
            object
                .get("node")
                .ok_or_else(|| Defect::missing(format!("{base}/node")))?,
            &format!("{base}/node"),
        )?;
        let target = read_count(
            object
                .get("target")
                .ok_or_else(|| Defect::missing(format!("{base}/target")))?,
            &format!("{base}/target"),
        )?;
        let transition = object
            .get("transition")
            .ok_or_else(|| Defect::missing(format!("{base}/transition")))?;
        let transition_kind = transition
            .get("type")
            .and_then(Value::as_str)
            .ok_or_else(|| Defect::wrong_kind(format!("{base}/transition/type")))?;
        if !matches!(
            transition_kind,
            "transition" | "task-transition" | "terminal-stutter"
        ) {
            return Err(Defect::invalid(format!("{base}/transition/type")));
        }
        edges.push(TaskSearchEdge {
            node,
            transition: transition.clone(),
            target,
        });
    }

    let raw_frontier = member_of(members, "frontier", "/task_search")?
        .as_array()
        .ok_or_else(|| Defect::wrong_kind("/task_search/frontier".to_owned()))?;
    if raw_frontier.is_empty() {
        return Err(Defect::invalid("/task_search/frontier".to_owned()));
    }
    let mut frontier = Vec::with_capacity(raw_frontier.len());
    for (index, raw) in raw_frontier.iter().enumerate() {
        let base = format!("/task_search/frontier/{index}");
        let object = raw
            .as_object()
            .ok_or_else(|| Defect::wrong_kind(base.clone()))?;
        check_task_members(object, &["node", "reason", "open"], &base)?;
        let node = read_count(
            object
                .get("node")
                .ok_or_else(|| Defect::missing(format!("{base}/node")))?,
            &format!("{base}/node"),
        )?;
        let reason = read_text(
            object
                .get("reason")
                .ok_or_else(|| Defect::missing(format!("{base}/reason")))?,
            &format!("{base}/reason"),
        )?;
        if !matches!(
            reason.as_str(),
            "state-limit"
                | "transition-limit"
                | "clock-limit"
                | "depth-limit"
                | "work-limit"
                | "unresolved-choice"
        ) {
            return Err(Defect::invalid(format!("{base}/reason")));
        }
        let raw_open = object
            .get("open")
            .ok_or_else(|| Defect::missing(format!("{base}/open")))?
            .as_array()
            .ok_or_else(|| Defect::wrong_kind(format!("{base}/open")))?;
        let mut open = Vec::with_capacity(raw_open.len());
        for (open_index, dimension) in raw_open.iter().enumerate() {
            let dimension = read_text(dimension, &format!("{base}/open/{open_index}"))?;
            if !matches!(
                dimension.as_str(),
                "successors" | "delay" | "demand" | "budget-change" | "queue"
            ) {
                return Err(Defect::invalid(format!("{base}/open/{open_index}")));
            }
            open.push(dimension);
        }
        if open.is_empty() {
            return Err(Defect::invalid(format!("{base}/open")));
        }
        frontier.push(TaskSearchFrontier { node, reason, open });
    }

    // One state key may appear at several clock valuations and path lengths; a
    // node is its key, zone, path length and whether it was expanded.
    let mut node_keys = std::collections::BTreeSet::new();
    if nodes.iter().any(|node| {
        !node_keys.insert((
            node.state_key.as_str(),
            node.zone.to_string(),
            node.depth,
            node.expanded,
        ))
    }) {
        return Err(Defect::invalid("/task_search/nodes".to_owned()));
    }
    for (index, edge) in edges.iter().enumerate() {
        let base = format!("/task_search/edges/{index}");
        let source =
            usize::try_from(edge.node).map_err(|_| Defect::invalid(format!("{base}/node")))?;
        let target =
            usize::try_from(edge.target).map_err(|_| Defect::invalid(format!("{base}/target")))?;
        let source_node = nodes
            .get(source)
            .ok_or_else(|| Defect::invalid(format!("{base}/node")))?;
        let target_node = nodes
            .get(target)
            .ok_or_else(|| Defect::invalid(format!("{base}/target")))?;
        if !source_node.expanded
            || source_node.depth.checked_add(1) != Some(target_node.depth)
            || edges[..index].iter().any(|previous| {
                previous.node == edge.node
                    && previous.target == edge.target
                    && previous.transition == edge.transition
            })
        {
            return Err(Defect::invalid(base));
        }
    }
    for row in &frontier {
        let index = usize::try_from(row.node)
            .map_err(|_| Defect::invalid("/task_search/frontier/node".to_owned()))?;
        if nodes.get(index).is_none_or(|node| node.expanded)
            || frontier
                .iter()
                .filter(|candidate| candidate.node == row.node)
                .count()
                != 1
        {
            return Err(Defect::invalid("/task_search/frontier/node".to_owned()));
        }
    }
    if edges.iter().any(|edge| {
        nodes
            .get(usize::try_from(edge.node).unwrap_or(usize::MAX))
            .is_none_or(|node| !node.expanded)
            || nodes
                .get(usize::try_from(edge.target).unwrap_or(usize::MAX))
                .is_none_or(|target| {
                    target.depth
                        != nodes[usize::try_from(edge.node).unwrap_or(usize::MAX)]
                            .depth
                            .saturating_add(1)
                })
    }) {
        return Err(Defect::invalid("/task_search/edges".to_owned()));
    }
    let mut reachable = vec![false; nodes.len()];
    for (index, node) in nodes.iter().enumerate() {
        if node.depth == 0 {
            reachable[index] = true;
        }
    }
    loop {
        let mut changed = false;
        for edge in &edges {
            let source = usize::try_from(edge.node)
                .map_err(|_| Defect::invalid("/task_search/edges/node".to_owned()))?;
            let target = usize::try_from(edge.target)
                .map_err(|_| Defect::invalid("/task_search/edges/target".to_owned()))?;
            if reachable[source] && !reachable[target] {
                reachable[target] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    if reachable.iter().any(|reachable| !reachable) {
        return Err(Defect::invalid("/task_search/nodes".to_owned()));
    }
    let stop = match (members.get("limit"), members.get("stop")) {
        (Some(_), Some(_)) => return Err(Defect::unknown("/task_search/stop".to_owned())),
        (Some(raw), None) => {
            let (limit_members, _) = typed_object(raw, "limit", TASK_SEARCH_LIMIT)?;
            Some(read_limit_reached(
                limit_members,
                "/task_search/limit",
                false,
                false,
            )?)
        }
        (None, raw) => raw
            .map(|raw| read_stop_record(raw, "/task_search/stop"))
            .transpose()?,
    };
    Ok(TaskSearchEvidence {
        identity: identity.clone(),
        nodes,
        edges,
        frontier,
        stop,
    })
}

fn check_task_members(
    members: &Map<String, Value>,
    allowed: &[&str],
    pointer: &str,
) -> Result<(), Defect> {
    let mut unknown: Vec<&str> = members
        .keys()
        .map(String::as_str)
        .filter(|name| !allowed.contains(name))
        .collect();
    unknown.sort_by(|left, right| name_order(left, right));
    if let Some(name) = unknown.first() {
        return Err(Defect::unknown(child(pointer, name)));
    }
    let mut missing: Vec<&str> = allowed
        .iter()
        .copied()
        .filter(|name| !members.contains_key(*name))
        .collect();
    missing.sort_by(|left, right| name_order(left, right));
    if let Some(name) = missing.first() {
        return Err(Defect::missing(child(pointer, name)));
    }
    Ok(())
}

fn read_task_zone(value: &Value, pointer: &str, exec: &Exec<'_>) -> Result<(), Defect> {
    let rows = value
        .as_array()
        .ok_or_else(|| Defect::wrong_kind(pointer.to_owned()))?;
    if rows.is_empty() {
        return Err(Defect::invalid(pointer.to_owned()));
    }
    for (row_index, row) in rows.iter().enumerate() {
        let cells = row
            .as_array()
            .ok_or_else(|| Defect::wrong_kind(format!("{pointer}/{row_index}")))?;
        if cells.len() != rows.len() {
            return Err(Defect::invalid(format!("{pointer}/{row_index}")));
        }
        for (cell_index, cell) in cells.iter().enumerate() {
            let base = format!("{pointer}/{row_index}/{cell_index}");
            let object = cell
                .as_object()
                .ok_or_else(|| Defect::wrong_kind(base.clone()))?;
            check_task_members(object, &["bound", "strict"], &base)?;
            // The shared DBM entry reader (FSpec FR-418): the `bound` is a
            // canonical integer string and `strict` a boolean.
            fsl_replay_base::shared_wire::DbmBound::read(
                cell,
                exec.bounds(),
                exec.storage().budget(),
            )?
            .map_err(|defect| {
                let pointer = format!("{base}{}", defect.pointer);
                match defect.kind {
                    WireDefectKind::Missing => Defect::missing(pointer),
                    WireDefectKind::UnknownMember => Defect::unknown(pointer),
                    WireDefectKind::WrongKind => Defect::wrong_kind(pointer),
                    WireDefectKind::Invalid | WireDefectKind::UnknownVariant => {
                        Defect::invalid(pointer)
                    }
                }
            })?;
        }
    }
    Ok(())
}

fn read_text(value: &Value, pointer: &str) -> Result<String, Defect> {
    match value.as_str() {
        Some(text) if !text.is_empty() => Ok(text.to_owned()),
        Some(_) => Err(Defect::invalid(pointer.to_owned())),
        None => Err(Defect::wrong_kind(pointer.to_owned())),
    }
}

fn read_count(value: &Value, pointer: &str) -> Result<u64, Defect> {
    match value.as_u64() {
        Some(count) if count <= MAX_COUNT => Ok(count),
        _ if value.is_u64() || value.is_i64() => Err(Defect::invalid(pointer.to_owned())),
        _ => Err(Defect::wrong_kind(pointer.to_owned())),
    }
}

fn read_backend(value: &Value, pointer: &str) -> Result<BackendId, Defect> {
    read_text(value, pointer).map(BackendId::new)
}

fn read_kind(value: &Value, pointer: &str) -> Result<ClaimKind, Defect> {
    let text = read_text(value, pointer)?;
    ClaimKind::parse(&text).ok_or_else(|| Defect::invalid(pointer.to_owned()))
}

/// An FR-272 typed cause `{code, cause, detail}`.
fn read_diagnostic(value: &Value, pointer: &str) -> Result<Diagnostic, Defect> {
    let Value::Object(members) = value else {
        return Err(Defect::wrong_kind(pointer.to_owned()));
    };
    for name in ["cause", "code", "detail"] {
        if !members.contains_key(name) {
            return Err(Defect::missing(child(pointer, name)));
        }
    }
    let mut undefined: Vec<&str> = members
        .keys()
        .map(String::as_str)
        .filter(|name| !["cause", "code", "detail"].contains(name))
        .collect();
    undefined.sort_by(|left, right| name_order(left, right));
    if let Some(name) = undefined.first() {
        return Err(Defect::unknown(child(pointer, name)));
    }
    let code = read_text(
        member_of(members, "code", pointer)?,
        &child(pointer, "code"),
    )?;
    let cause = read_text(
        member_of(members, "cause", pointer)?,
        &child(pointer, "cause"),
    )?;
    let detail_pointer = child(pointer, "detail");
    let Value::Object(detail) = member_of(members, "detail", pointer)? else {
        return Err(Defect::wrong_kind(detail_pointer));
    };
    // The one typed detail member: FSpec FR-272's `not_digitisable`.
    let not_digitisable = match detail.get(NotDigitisable::MEMBER) {
        None => None,
        Some(written) => {
            let pointer = child(&detail_pointer, NotDigitisable::MEMBER);
            if code != NotDigitisable::CATALOG.code() || cause != NotDigitisable::CATALOG.cause() {
                return Err(Defect::unknown(pointer));
            }
            // The type refuses a byte range whose end precedes its start.
            let read =
                NotDigitisable::deserialize(written).map_err(|_| Defect::invalid(pointer))?;
            Some(read)
        }
    };
    Ok(Diagnostic {
        code,
        wire: value.clone(),
        not_digitisable,
    })
}

#[ix_trace_rs::string_edge]
#[implements("FR-289-AC-3")]
#[implements("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
fn assemble(
    result: ResultValue,
    origin: ProviderParty,
    certification: Option<Certification>,
    main: Main,
    rest: Rest,
) -> Result<ResultEntry, Defect> {
    // Steps 2 to 4 found the common members present, so a missing one here
    // is a reader defect; report it as the member's absence.
    let backend = rest
        .backend
        .ok_or_else(|| Defect::missing("/backend".to_owned()))?;
    let kind = rest
        .kind
        .ok_or_else(|| Defect::missing("/kind".to_owned()))?;
    let request_index = rest
        .request_index
        .ok_or_else(|| Defect::missing("/request_index".to_owned()))?;
    let index = RequestIndex::new(
        usize::try_from(request_index).map_err(|_| Defect::invalid("/request_index".to_owned()))?,
    );
    let not_digitisable = rest
        .diagnostic
        .as_ref()
        .and_then(|diagnostic| diagnostic.not_digitisable);
    let diagnostic_wire = rest
        .diagnostic
        .as_ref()
        .map(|diagnostic| diagnostic.wire.clone());
    let mut stop = None;
    if let Main::Cause(cause) = &main {
        search::check_kind(cause, kind)?;
    }
    let record = match (result, main) {
        (ResultValue::Proved | ResultValue::Inconclusive, Main::Linked(record)) => record,
        (ResultValue::Proved, Main::Basis(basis)) => match origin {
            ProviderParty::ThirdParty => {
                TerminalRecord::from_plugin_proof(index, backend.clone(), basis)?
            }
            ProviderParty::FirstParty => TerminalRecord::decoded_observation(
                index,
                backend.clone(),
                TerminalValue::Proved {
                    basis,
                    certification: certification.unwrap_or(Certification::Uncertified),
                },
            ),
        },
        (ResultValue::Tested, _) => TerminalRecord::tested(index, backend.clone()),
        (ResultValue::Refuted, _) => {
            TerminalRecord::decoded_observation(index, backend.clone(), TerminalValue::Refuted)
        }
        (ResultValue::Inconclusive, Main::Cause(CauseValue::Inconclusive(cause))) => match origin {
            ProviderParty::ThirdParty => {
                TerminalRecord::from_plugin_inconclusive(index, backend.clone(), cause)?
            }
            ProviderParty::FirstParty => {
                TerminalRecord::inconclusive(index, backend.clone(), cause)
            }
        },
        (
            ResultValue::Incomplete,
            Main::Cause(CauseValue::Incomplete(cause, stopped, unresolved)),
        ) => {
            let task_search = rest.task_search.as_ref();
            if task_search.is_some_and(|evidence| {
                rest.kind != Some(ClaimKind::Schedulability) || evidence.stop != stopped
            }) || (unresolved && task_search.is_none())
                || (unresolved && stopped.is_some())
                || (task_search.is_some() && stopped.is_none() && !unresolved)
                || (rest.kind == Some(ClaimKind::Schedulability)
                    && (stopped.is_some() || unresolved)
                    && task_search.is_none())
            {
                return Err(Defect::invalid("/task_search".to_owned()));
            }
            stop = stopped;
            TerminalRecord::incomplete(index, backend.clone(), cause)
        }
        (ResultValue::Unsupported, Main::Cause(CauseValue::Unsupported(cause))) => {
            TerminalRecord::unsupported(index, backend.clone(), cause)
        }
        (ResultValue::Unsupported, Main::None) => {
            let diagnostic = rest
                .diagnostic
                .as_ref()
                .ok_or_else(|| Defect::missing("/diagnostic".to_owned()))?;
            if diagnostic.code != "unsupported_projection" {
                return Err(Defect::unsupported(
                    "/diagnostic/code".to_owned(),
                    &diagnostic.code,
                ));
            }
            TerminalRecord::unsupported(index, backend.clone(), UnavailabilityCause::BackendAbsent)
        }
        (ResultValue::Declined, Main::Cause(CauseValue::Declined(cause))) => {
            let diagnostic = rest
                .diagnostic
                .as_ref()
                .ok_or_else(|| Defect::missing("/diagnostic".to_owned()))?;
            let code = match Code::from_code(&diagnostic.code) {
                Some(code) => DeclineCode::Fsl(code),
                None => DeclineCode::Std001(
                    Std001Code::new(&diagnostic.code)
                        .map_err(|_| Defect::invalid("/diagnostic/code".to_owned()))?,
                ),
            };
            TerminalRecord::declined(index, backend.clone(), cause, code)
        }
        (ResultValue::Failed, Main::Cause(CauseValue::Spill(failure))) => {
            TerminalRecord::spill_storage_failed(index, backend.clone(), failure)
        }
        (ResultValue::Failed, Main::Cause(CauseValue::ToolFailure(failure))) => {
            TerminalRecord::tool_failed(index, backend.clone(), failure)
        }
        (ResultValue::Failed, _) => TerminalRecord::failed(index, backend.clone()),
        // A `measured` entry's `verdict` is refused unsupported above, so no
        // measured value reaches here; any other pairing is a reader defect.
        (
            ResultValue::Measured
            | ResultValue::Proved
            | ResultValue::Inconclusive
            | ResultValue::Incomplete
            | ResultValue::Unsupported
            | ResultValue::Declined,
            _,
        ) => {
            return Err(Defect::invalid("/result".to_owned()));
        }
    };
    Ok(ResultEntry {
        request_index,
        backend,
        kind,
        record,
        certification,
        diagnostic: diagnostic_wire,
        not_digitisable,
        stop,
        task_search: rest.task_search,
    })
}

#[cfg(test)]
mod linked_results {
    use super::*;
    use fsl_replay_base::{
        model_check::limits::VERUS_SOLVER_RLIMIT, test_support::prelude::FixtureContext,
    };
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FSpec-FR-331-AC-99")]
    fn linked_kani_requires_the_original_invocation_members_and_covers() {
        use crate::{
            settle_linked_proof, LinkedInvocation, LinkedProperty, LinkedPropertyRole,
            LinkedPropertyStatus,
        };

        let fixture = FixtureContext::new();
        let launch = || {
            let node = filament_exact::NodeKey::construct(
                "proof".to_owned(),
                vec![filament_exact::PathSegment::Text("invariant".to_owned())],
                0,
                fixture.bounds(),
                fixture.storage(),
            )
            .unwrap();
            let scope = AdmittedProofScope::for_reader_test(
                fsl_package::ObligationIdentity::new(node, None, 0),
                RequestIndex::new(0),
                BackendId::new("kani"),
                CapabilityKind::OperationContract,
                None,
                vec!["initial.rs", "preserve.rs"],
                Vec::new(),
            );
            LinkedInvocation::start(scope, fixture.bounds(), fixture.storage()).unwrap()
        };
        let completed = |run: &mut LinkedInvocation<'_>, artifact, covers| {
            let member = run.next_member().unwrap();
            assert_eq!(member.artifact(), artifact);
            assert!(member.matches_artifact(artifact, "fixture"));
            assert!(!member.matches_artifact(artifact, "a replacement under the same path"));
            member.complete_kani(
                &[],
                &[
                    LinkedProperty {
                        report_id: 1,
                        role: LinkedPropertyRole::Goal,
                        status: LinkedPropertyStatus::Held,
                    },
                    LinkedProperty {
                        report_id: 2,
                        role: LinkedPropertyRole::Goal,
                        status: LinkedPropertyStatus::Held,
                    },
                    LinkedProperty {
                        report_id: 3,
                        role: LinkedPropertyRole::Cover,
                        status: covers,
                    },
                ],
            )
        };
        let mut original = launch();
        let initial =
            completed(&mut original, "initial.rs", LinkedPropertyStatus::Reached).unwrap();
        let preserve =
            completed(&mut original, "preserve.rs", LinkedPropertyStatus::Reached).unwrap();
        let terminal = settle_linked_proof(original, vec![initial, preserve]).unwrap();
        assert!(matches!(
            terminal.value().proof_basis(),
            Some(ProofBasis::Linked { basis, .. })
                if matches!(basis.as_ref(), ProofBasis::Checks { success_checks: 4 })
        ));

        let mut original = launch();
        let mut other = launch();
        let initial =
            completed(&mut original, "initial.rs", LinkedPropertyStatus::Reached).unwrap();
        let _original_preserve =
            completed(&mut original, "preserve.rs", LinkedPropertyStatus::Reached).unwrap();
        let _foreign_initial =
            completed(&mut other, "initial.rs", LinkedPropertyStatus::Reached).unwrap();
        let foreign = completed(&mut other, "preserve.rs", LinkedPropertyStatus::Reached).unwrap();
        assert!(settle_linked_proof(original, vec![initial, foreign]).is_err());

        let mut missing_member = launch();
        let initial = completed(
            &mut missing_member,
            "initial.rs",
            LinkedPropertyStatus::Reached,
        )
        .unwrap();
        assert!(settle_linked_proof(missing_member, vec![initial]).is_err());

        let mut uncovered = launch();
        let _initial =
            completed(&mut uncovered, "initial.rs", LinkedPropertyStatus::Reached).unwrap();
        assert!(completed(
            &mut uncovered,
            "preserve.rs",
            LinkedPropertyStatus::Unproved
        )
        .is_err());
    }

    #[test]
    #[trace("FSpec-FR-331-AC-68")]
    fn verus_observed_memory_failure_retains_both_exact_byte_counts() {
        let fixture = FixtureContext::new();
        let entry = json!({
            "request_index": 0, "kind": "operation-contract", "backend": "verus",
            "result": "failed",
            "cause": {"type": "tool-failure", "defect": "observed-memory-limit",
                "limit": 1048576, "value": 1048577}
        });
        let observed = read_result_entry(&entry, 0, ProviderParty::FirstParty, &fixture.exec())
            .unwrap()
            .unwrap();
        assert!(matches!(
            observed.record.value(),
            TerminalValue::ToolFailed(
                fsl_replay_base::proof_result::ToolFailure::ObservedMemoryLimit {
                    limit: 1048576,
                    value: 1048577
                }
            )
        ));
    }

    fn receipt<'a>(
        index: usize,
        function: &'a [Box<str>],
        rows: &[Value],
        fixture: &FixtureContext,
    ) -> AdmittedProofScope<'a> {
        let node = filament_exact::NodeKey::construct(
            "proof".to_owned(),
            vec![filament_exact::PathSegment::Text("deposit".to_owned())],
            0,
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap();
        AdmittedProofScope::for_reader_test(
            fsl_package::ObligationIdentity::new(node, None, 0),
            RequestIndex::new(index),
            BackendId::new("verus"),
            CapabilityKind::OperationContract,
            Some(function),
            vec!["proof.rs"],
            rows.to_vec(),
        )
    }

    #[test]
    #[trace("FSpec-FR-331-AC-91", "FSpec-FR-331-AC-99")]
    fn verus_basis_requires_matching_admitted_origin_index_and_certificate_class() {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let function = [Box::from("Account"), Box::from("deposit")];
        let rows = [
            json!({"kind":"effective-range", "locus":{"node":"fields","occurrence":{"role":"declaration","ordinal":0}}, "lower":"0","upper":"8"}),
            json!({"kind":"authored-precondition", "locus":{"node":"pre","occurrence":{"role":"claim","ordinal":0}}}),
        ];
        let entry = json!({
            "request_index": 1, "kind": "operation-contract", "backend": "verus", "result": "proved",
            "basis": {"type": "verus", "function": ["Account", "deposit"],
                "tool": {"name": "verus", "version": "verified-fixture", "options": []}},
            "certification": "uncertified",
            "scope": rows
        });
        let read = |value: &Value, index| {
            read_linked_result_entry(value, receipt(index, &function, &rows, &fixture), &exec)
                .unwrap()
        };
        let accepted = read(&entry, 1).unwrap();
        assert!(matches!(
            accepted.record.value(),
            TerminalValue::Proved {
                basis: ProofBasis::Linked { basis, scope },
                certification: Certification::Uncertified,
            } if matches!(basis.as_ref(), ProofBasis::Verus { .. }) && scope.as_slice() == rows
        ));
        assert_eq!(read(&entry, 0).unwrap_err().pointer, "/request_index");
        assert!(
            read_result_entry(&entry, 1, ProviderParty::ThirdParty, &exec)
                .unwrap()
                .is_err()
        );
        let mut missing = entry.clone();
        missing.as_object_mut().unwrap().remove("scope");
        assert_eq!(read(&missing, 1).unwrap_err().pointer, "/scope");
        for (pointer, value, expected) in [
            ("/certification", json!("certified"), "/certification"),
            ("/backend", json!("kani"), "/backend"),
            ("/kind", json!("value-validity"), "/kind"),
            (
                "/basis/function",
                json!(["Account", "withdraw"]),
                "/basis/function",
            ),
            ("/scope", json!([rows[0].clone()]), "/scope/1"),
            (
                "/scope",
                json!([rows[1].clone(), rows[0].clone()]),
                "/scope/0",
            ),
        ] {
            let mut changed = entry.clone();
            *changed.pointer_mut(pointer).unwrap() = value;
            assert_eq!(read(&changed, 1).unwrap_err().pointer, expected);
        }

        let withheld = json!({
            "request_index": 1, "kind": "operation-contract", "backend": "verus",
            "result": "inconclusive", "scope": rows,
            "cause": {"type": "proof-not-certified", "basis": entry["basis"], "certification": "uncertified"}
        });
        let accepted = read(&withheld, 1).unwrap();
        assert!(
            matches!(accepted.record.value(), TerminalValue::Inconclusive(
            InconclusiveCause::RetainedProofNotCertified(proof)
        ) if matches!(proof.basis(), ProofBasis::Linked { scope, .. } if scope.as_slice() == rows))
        );
    }

    #[test]
    #[trace("FSpec-FR-833-AC-28", "FSpec-FR-331-AC-99")]
    fn verus_work_exhaustion_requires_the_linked_origin_and_fixed_limit() {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let function = [Box::from("Account"), Box::from("deposit")];
        let mut entry = json!({
            "request_index": 0, "kind": "operation-contract", "backend": "verus", "result": "incomplete",
            "cause": {"type": "limit-reached", "limit": "solver_rlimit", "setting": "product.verus.solver_rlimit",
                "value": VERUS_SOLVER_RLIMIT.to_string()}
        });
        let admitted =
            read_linked_result_entry(&entry, receipt(0, &function, &[], &fixture), &exec)
                .unwrap()
                .unwrap();
        let stop = admitted.stop.unwrap();
        assert_eq!(stop.setting, Some("product.verus.solver_rlimit"));
        assert_eq!(stop.bound, Some(VERUS_SOLVER_RLIMIT));
        assert!(
            read_result_entry(&entry, 0, ProviderParty::ThirdParty, &exec)
                .unwrap()
                .is_err()
        );
        entry["cause"]["value"] = json!((VERUS_SOLVER_RLIMIT * 2).to_string());
        let refusal = read_linked_result_entry(&entry, receipt(0, &function, &[], &fixture), &exec)
            .unwrap()
            .unwrap_err();
        assert_eq!(refusal.pointer, "/cause/value");
    }
}

#[cfg(test)]
mod analyze_spill {
    use super::*;
    use fsl_foundation::stop_record::StopCause;
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn record() -> Value {
        json!({
            "settled_by": "result", "backend": "en-1", "result": "incomplete",
            "cause": {
                "kind": "stopped", "stop": {
                    "cause": "storage-limit", "setting": "model_check.spill_memory_ceiling_bytes",
                    "bound": "1024", "needed": null, "location": null,
                    "call_stack": null, "position": null
                }
            }
        })
    }

    fn read_kind(value: &Value, kind: &str) -> Result<ResultEntry, ResultEntryRefusal> {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        read_analyze_record(value, 7, kind, ProviderParty::FirstParty, false, &exec)
            .expect("the fixture reader is not stopped")
    }

    fn read(value: &Value) -> Result<ResultEntry, ResultEntryRefusal> {
        read_kind(value, "temporal-satisfaction")
    }

    #[test]
    #[trace("FR-255-AC-12")]
    fn reads_the_common_spill_stop_record() {
        let entry = read(&record()).expect("admitted EN-1 spill stop");
        let stop = entry.stop.unwrap();
        assert_eq!(stop.cause, StopCause::StorageLimit);
        assert_eq!(stop.setting, Some("model_check.spill_memory_ceiling_bytes"));
        assert_eq!(stop.bound, Some(1024));
        assert_eq!(stop.needed, None);
        assert_eq!(
            serde_json::to_value(stop.wire(|_| Value::Null)).expect("FR-286 stop wire"),
            record()["cause"]["stop"]
        );
        assert_eq!(entry.record.value().category().as_str(), "incomplete");
        assert_eq!(entry.record.value().category().exit_code(), 22);
        assert!(matches!(
            entry.record.value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::SpillMemoryBytes.setting())
                    && stop.bound == Some(1024)
        ));
    }

    #[test]
    #[trace("FR-621-AC-34", "FR-286-AC-5")]
    fn native_stop_record_rejects_noncanonical_counters() {
        let mut valid = record();
        let stop = &mut valid["cause"]["stop"];
        stop["cause"] = json!("search-limit");
        stop["setting"] = json!("model_check.max_states");
        stop["bound"] = json!("5");
        stop["needed"] = json!({"kind": "exact", "amount": u64::MAX.to_string(), "unit": "count"});
        stop["position"] = json!({"kind": "state", "index": "0"});
        stop["steps"] = json!(u64::MAX.to_string());

        let stop = read(&valid)
            .expect("canonical stops still read")
            .stop
            .unwrap();
        assert_eq!(stop.bound, Some(5));
        assert_eq!(stop.needed.unwrap().amount, Needed::Exact(u64::MAX));
        assert_eq!(stop.steps, Some(u64::MAX));
        assert_eq!(stop.position.unwrap().kind, "state");

        for member in ["bound", "needed/amount", "position/index", "steps"] {
            let pointer = format!("/cause/stop/{member}");
            for malformed in ["", "00", "01", "+1", "18446744073709551616"] {
                let mut edited = valid.clone();
                *edited.pointer_mut(&pointer).unwrap() = json!(malformed);
                let refusal = read(&edited).expect_err(&pointer);
                assert_eq!(refusal.pointer, pointer);
                assert_eq!(refusal.cause, EntryCause::InvalidValue);
            }
        }
    }

    #[test]
    #[trace("FR-286-AC-5")]
    fn native_stop_record_keeps_a_provider_route_position_and_requires_nullable_members() {
        let mut valid = record();
        let stop = &mut valid["cause"]["stop"];
        stop["cause"] = json!("value-limit");
        stop["setting"] = json!("exact_prob.max_rational_bits");
        stop["needed"] = json!({"kind": "exact", "amount": "1025", "unit": "bits"});
        stop["position"] = json!({"kind": "step", "index": "7"});
        stop["call_stack"] = json!([{"callee": "advance", "location": null}]);
        let stop = read(&valid).unwrap().stop.unwrap();
        assert_eq!(
            serde_json::to_value(stop.wire(|_| Value::Null)).unwrap(),
            valid["cause"]["stop"]
        );
        let mut missing = valid;
        missing["cause"]["stop"]
            .as_object_mut()
            .unwrap()
            .remove("location");
        let refusal = read(&missing).expect_err("location is required even when null");
        assert_eq!(refusal.pointer, "/cause/stop/location");
        assert_eq!(refusal.cause, EntryCause::MissingMember);
    }

    #[test]
    #[trace("FR-621-AC-34", "FR-286-AC-5")]
    fn supplied_stop_record_rejects_a_cause_that_disagrees_with_its_setting() {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let mut entry = record();
        let body = entry.as_object_mut().unwrap();
        body.remove("settled_by");
        body.insert("request_index".into(), json!(7));
        body.insert("kind".into(), json!("temporal-satisfaction"));
        entry["cause"] = json!({"type": "stopped", "stop": entry["cause"]["stop"]});
        let read =
            |entry: &Value| read_result_entry(entry, 7, ProviderParty::FirstParty, &exec).unwrap();
        assert!(read(&entry).is_ok());

        entry["cause"]["stop"]["setting"] = json!("model_check.max_states");
        let refusal = read(&entry).expect_err("a state count is a search stop");
        assert_eq!(refusal.pointer, "/cause/stop/setting");
        assert_eq!(
            refusal.cause,
            EntryCause::UnsupportedFeature {
                feature: "model_check.max_states".to_owned(),
            }
        );
    }

    #[test]
    #[trace("FR-621-AC-34", "FSpec-FR-331-AC-77")]
    fn refuses_spill_for_unrelated_claim_kinds() {
        for kind in ["value-validity", "finite-replay", "refinement"] {
            let refusal = read_kind(&record(), kind).unwrap_err();
            assert_eq!(refusal.item_index, 7);
            assert_eq!(refusal.pointer, "/cause/limit", "{kind}");
            assert_eq!(refusal.cause, EntryCause::InvalidValue, "{kind}");
        }
        let contract = read_kind(&record(), "operation-contract")
            .expect("caller binds the operation contract to the invariant route");
        assert_eq!(contract.kind, ClaimKind::OperationContract);
        let mut global = record();
        global["backend"] = json!("protocol-analysis");
        let protocol = read_kind(&global, "global-conformance")
            .expect("caller binds the global claim to the protocol search");
        assert_eq!(protocol.kind, ClaimKind::GlobalConformance);
        assert_eq!(protocol.stop.unwrap().bound, Some(1024));
    }

    #[test]
    #[trace("FR-621-AC-34", "FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
    fn native_search_causes_retain_exact_counters_and_refuse_wrong_carriers() {
        let mut failed = record();
        failed["result"] = json!("failed");
        failed["cause"] = json!({
            "type":"spill-storage-failed","store":"frontier","operation":"write",
            "category":"no-space","segment":u64::MAX,
        });
        assert!(matches!(read(&failed).unwrap().record.value(),
            TerminalValue::SpillStorageFailed(failure) if failure.segment == Some(u64::MAX)
                && failure.store == "frontier" && failure.operation == "write" && failure.category == "no-space"));
        failed["cause"]["segment"] = json!("4");
        assert!(read(&failed).is_err());

        let mut collision = record();
        collision["result"] = json!("inconclusive");
        collision["cause"] = json!({
            "kind":"fingerprint-collision-bound","fingerprint_bits":64,
            "fingerprint_seed":"ab".repeat(32),"fingerprint_key_inputs":u64::MAX
        });
        assert!(matches!(read(&collision).unwrap().record.value(),
            TerminalValue::Inconclusive(InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits:64, fingerprint_seed, fingerprint_key_inputs:u64::MAX
            }) if *fingerprint_seed == [0xab; 32]));
        for (member, value) in [
            ("fingerprint_bits", json!(96)),
            ("fingerprint_seed", json!("AB".repeat(32))),
            ("fingerprint_key_inputs", json!("1")),
            ("seed", json!("ab".repeat(32))),
        ] {
            let mut malformed = collision.clone();
            malformed["cause"][member] = value;
            assert!(read(&malformed).is_err(), "{member}");
        }
    }

    #[test]
    #[trace("FR-621-AC-34")]
    fn refuses_mismatched_spill_pairs_and_malformed_cause_members() {
        for (member, value, pointer, cause) in [
            (
                "setting",
                json!("model_check.max_states"),
                "/cause/stop/setting",
                EntryCause::UnsupportedFeature {
                    feature: "model_check.max_states".to_owned(),
                },
            ),
            (
                "bound",
                json!(1024),
                "/cause/stop/bound",
                EntryCause::WrongValueKind,
            ),
            (
                "extra",
                json!(true),
                "/cause/stop/extra",
                EntryCause::UnknownMember,
            ),
        ] {
            let mut malformed = record();
            malformed["cause"]["stop"][member] = value;
            let refusal = read(&malformed).unwrap_err();
            assert_eq!(refusal.item_index, 7);
            assert_eq!(refusal.pointer, pointer, "{malformed}");
            assert_eq!(refusal.cause, cause, "{malformed}");
        }
    }
}

#[cfg(test)]
mod byte_certification_tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn byte_read_caps_inline_and_shared_proofs_without_changing_their_source_or_entry() {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        for shared in [false, true] {
            let mut entry = read_result_entry(
                &serde_json::json!({
                    "request_index": 7,
                    "backend": "model-check",
                    "kind": "temporal-satisfaction",
                    "result": "proved",
                    "basis": {"type": "bounded-proof", "checks": 4},
                    "certification": "certified"
                }),
                3,
                ProviderParty::FirstParty,
                &exec,
            )
            .expect("the strict first-party read is not stopped")
            .expect("the strict first-party reader accepts this proof");
            assert_eq!(entry.certification, Some(Certification::Certified));
            assert_eq!(
                entry.record.value().certification(),
                Some(Certification::Certified)
            );
            let source = if shared {
                let owner = filament_exact::StorageBudget::new(
                    filament_exact::StorageClass::Retained,
                    65_536,
                );
                let (record, source) = entry
                    .record
                    .try_share_value(fsl_replay_base::test_support::fixture_bounds(), &owner)
                    .expect("share proof");
                entry.record = record;
                Some(source)
            } else {
                None
            };

            let read = entry.read_from_bytes();
            assert_eq!(read.request_index, 7);
            assert_eq!(read.backend, BackendId::new("model-check"));
            assert_eq!(read.kind, ClaimKind::TemporalSatisfaction);
            assert_eq!(read.certification, Some(Certification::Uncertified));
            assert!(read.diagnostic.is_none());
            assert!(read.not_digitisable.is_none());
            assert!(read.stop.is_none());
            assert!(read.task_search.is_none());
            assert_eq!(read.record.request_index(), RequestIndex::new(7));
            assert_eq!(read.record.backend(), Some(&read.backend));
            let (basis, certification) = read.record.value().proof_view().expect("still proved");
            assert!(matches!(basis, ProofBasis::Checks { success_checks: 4 }));
            assert_eq!(certification, Certification::Uncertified);
            if let Some(source) = source {
                let TerminalValue::ProofView(view) = read.record.value() else {
                    panic!("the shared source must remain a retained proof view");
                };
                assert!(std::ptr::eq(
                    view.original_value(),
                    source.as_ref().as_ref()
                ));
                assert!(std::ptr::eq(
                    basis,
                    source.proof_view().expect("original proof").0
                ));
                let sibling = TerminalValue::Shared(Arc::clone(&source));
                assert_eq!(sibling.certification(), Some(Certification::Certified));
                assert!(matches!(
                    view.original_value(),
                    TerminalValue::Proved {
                        basis: ProofBasis::Checks { success_checks: 4 },
                        certification: Certification::Certified,
                    }
                ));
            } else {
                assert!(matches!(
                    read.record.value(),
                    TerminalValue::Proved {
                        certification: Certification::Uncertified,
                        ..
                    }
                ));
            }
        }
    }
}

#[cfg(test)]
mod original_plugin_cause_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1052-AC-4")]
    fn public_reader_refusal_keeps_the_original_native_plugin_cause() {
        let basis = Box::new(ProofBasis::BoundedComplete { depth: 4 });
        let original_basis = std::ptr::from_ref(basis.as_ref());
        let defect = assemble(
            ResultValue::Inconclusive,
            ProviderParty::ThirdParty,
            None,
            Main::Cause(CauseValue::Inconclusive(
                InconclusiveCause::ProofNotCertified {
                    basis: Some(basis),
                    certification: Certification::Trusted,
                },
            )),
            Rest {
                backend: Some(BackendId::new("plugin")),
                kind: Some(ClaimKind::TemporalSatisfaction),
                request_index: Some(7),
                ..Rest::default()
            },
        )
        .unwrap_err();
        let refusal = defect
            .into_read::<()>(3)
            .expect("the fixture refusal is not stopped")
            .unwrap_err();
        assert_eq!(refusal.item_index, 3);
        assert_eq!(refusal.pointer, "/cause/type");
        assert_eq!(refusal.cause, EntryCause::UnknownCause);
        let Some(InconclusiveCause::ProofNotCertified {
            basis: Some(basis),
            certification,
        }) = refusal.original_inconclusive
        else {
            panic!("the public refusal must own the exact original native cause");
        };
        assert!(std::ptr::eq(basis.as_ref(), original_basis));
        assert!(matches!(
            basis.as_ref(),
            ProofBasis::BoundedComplete { depth: 4 }
        ));
        assert_eq!(certification, Certification::Trusted);
    }

    #[test]
    #[trace("FR-289-AC-14")]
    fn static_plugin_refusals_keep_their_classification_without_a_native_cause() {
        let pointer = "/counterexample/trace".to_owned();
        let original_pointer = pointer.as_ptr();
        let defect: Defect = PluginResultRefusal::MissingMember { pointer }.into();
        let refusal = defect
            .into_read::<()>(5)
            .expect("the fixture refusal is not stopped")
            .unwrap_err();
        assert_eq!(refusal.item_index, 5);
        assert_eq!(refusal.pointer, "/counterexample/trace");
        assert_eq!(refusal.pointer.as_ptr(), original_pointer);
        assert_eq!(refusal.cause, EntryCause::MissingMember);
        assert!(refusal.original_inconclusive.is_none());
    }
}
