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

use filament_contract_model::Std001Code;
use filament_exact::CancelCause;
use fsl_foundation::{BackendId, Code, RequestIndex};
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
use fsl_replay_base::not_digitisable::vocabulary::NotDigitisable;
use fsl_replay_base::outcome::recording::{
    is_recording_result_entry, is_recording_result_member, read_recording_result_entry,
};
use fsl_replay_base::outcome::recording_vocabulary::{OutcomeReadError, RecordingResultCause};
use fsl_replay_base::proof_result::TerminalRecord;
use fsl_replay_base::proof_result::{
    child, name_order, Certification, DeclineCode, InconclusiveCause, PluginResultRefusal,
    ProofBasis, ProofRefusalCause, TerminalValue, ToolFailure, UnavailabilityCause, ValueFault,
};
use fsl_replay_base::result::terminal_data::{IdleTailUndecided, IncompleteCause};
use fsl_replay_certificate_check::proof_result::plugin_read::{
    read_plugin_basis, read_plugin_certification, read_plugin_inconclusive_cause,
};
pub use fsl_route::ProviderParty;

mod search;

/// The limit a `limit-reached` cause names (FSpec FR-461), kept as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LimitFacts {
    /// The limit's name.
    pub limit: String,
    /// The value it was set to.
    pub value: u64,
    /// The request setting that raises it.
    pub setting: String,
    /// A fixed-N statistical preflight stop's required sample count, a
    /// positive count (FSpec FR-331, FR-408).
    pub required: Option<String>,
}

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
/// fn observation(bytes: &serde_json::Value) -> TerminalRecord {
///     read_result_entry(bytes, 0, ProviderParty::FirstParty).unwrap().read_from_bytes().record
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
    /// The index of the refutation's counterexample in the originating stage.
    pub counterexample: Option<u64>,
    /// A `proved` entry's certification as the entry states it (a plugin's
    /// is `trusted`).
    pub certification: Option<Certification>,
    /// An `unsupported`, `declined` or `failed` entry's FR-272 diagnostic,
    /// kept as written.
    pub diagnostic: Option<Value>,
    /// The FSpec FR-272 `not_digitisable` member of that diagnostic's
    /// detail: why the digital-clock route declined (FSL FR-243).
    pub not_digitisable: Option<NotDigitisable>,
    /// The limit an `incomplete` entry's `limit-reached` cause names.
    pub limit_reached: Option<LimitFacts>,
    /// FR-331's replayable bounded task-search frontier, present only on an
    /// incomplete task-automaton result.
    pub task_search: Option<TaskSearchEvidence>,
    /// Kani or Verus assumptions, retained from the admitted FR-331 entry.
    pub scope: Option<std::sync::Arc<Value>>,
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
    /// The effective limit cause, when a configured limit stopped expansion.
    pub limit: Option<LimitFacts>,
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

struct Defect {
    pointer: String,
    cause: EntryCause,
    original_inconclusive: Option<InconclusiveCause>,
}

impl Defect {
    fn new(pointer: impl Into<String>, cause: EntryCause) -> Self {
        Self {
            pointer: pointer.into(),
            cause,
            original_inconclusive: None,
        }
    }

    fn into_refusal(self, item_index: usize) -> ResultEntryRefusal {
        ResultEntryRefusal {
            item_index,
            pointer: self.pointer,
            cause: self.cause,
            original_inconclusive: self.original_inconclusive,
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
        defect.original_inconclusive = Some(original);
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
    const fn shape(self) -> Shape {
        match self {
            Self::Proved => Shape {
                required: &["basis", "certification"],
                optional: &["certificate", "cross_check", "evidence", "scope"],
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
            Self::Inconclusive => Shape {
                required: &["cause"],
                optional: &["scope"],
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
#[implements("FSpec-FR-331-AC-99")]
pub fn read_result_entry(
    entry: &Value,
    item_index: usize,
    origin: ProviderParty,
) -> Result<ResultEntry, ResultEntryRefusal> {
    read_entry(entry, origin).map_err(|defect| defect.into_refusal(item_index))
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
#[implements("FSpec-FR-331-AC-99")]
pub fn read_analyze_record(
    record: &Value,
    request_index: u64,
    kind: &str,
    origin: ProviderParty,
    counterexample: bool,
) -> Result<ResultEntry, ResultEntryRefusal> {
    let index = usize::try_from(request_index).map_err(|_| ResultEntryRefusal {
        item_index: usize::MAX,
        pointer: "/request_index".to_owned(),
        cause: EntryCause::InvalidValue,
        original_inconclusive: None,
    })?;
    let fault = |pointer: &str, cause| ResultEntryRefusal {
        item_index: index,
        pointer: pointer.to_owned(),
        cause,
        original_inconclusive: None,
    };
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
                search::native_counter(&mut cause, "segment")
                    .map_err(|defect| defect.into_refusal(index))?;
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
                    search::native_fingerprint(&mut cause)
                        .map_err(|defect| defect.into_refusal(index))?;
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
    let mut result =
        read_result_entry(&Value::Object(entry), index, origin).map_err(|mut refusal| {
            if refusal.pointer == "/cause/type" {
                refusal.pointer = "/cause/kind".to_owned();
            }
            refusal
        })?;
    if let Some(reached) = &result.limit_reached {
        use fsl_replay_base::result::terminal_data::ModelCheckLimit;
        if reached.required.is_some() {
            return Err(fault(
                "/cause/required",
                EntryCause::UnsupportedFeature {
                    feature: "statistical prerequisite limits".to_owned(),
                },
            ));
        }
        let limit = [
            ModelCheckLimit::ValueCheckMaxCases,
            ModelCheckLimit::MaxStates,
            ModelCheckLimit::MaxTransitions,
            ModelCheckLimit::MaxAutomatonStates,
            ModelCheckLimit::SpillMemoryBytes,
        ]
        .into_iter()
        .find(|limit| limit.as_str() == reached.limit && limit.setting() == reached.setting)
        .ok_or_else(|| {
            fault(
                "/cause/limit",
                EntryCause::UnsupportedFeature {
                    feature: reached.setting.clone(),
                },
            )
        })?;
        result.record = TerminalRecord::incomplete(
            fsl_foundation::RequestIndex::new(index),
            result.backend.clone(),
            fsl_replay_base::result::terminal_data::IncompleteCause::LimitReached {
                limit,
                value: reached.value,
                required: None,
            },
        );
    }
    Ok(result)
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-18")]
#[implements("FSpec-FR-331-AC-92", "FSpec-FR-331-AC-94")]
#[implements("FSpec-FR-331-AC-99")]
fn read_entry(entry: &Value, origin: ProviderParty) -> Result<ResultEntry, Defect> {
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
    let shape = result.shape();
    // Step 4.
    check_required(members, &shape)?;
    // Step 5.
    check_defined(members, &shape)?;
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
        Some(read_certification(members, origin)?)
    } else {
        None
    };
    // Step 7: the basis or cause, then each remaining member in name order.
    let mut main = Main::None;
    if result == ResultValue::Proved {
        main = Main::Basis(read_basis(member(members, "basis")?, origin)?);
    } else if let Some(cause) = members.get("cause") {
        if result == ResultValue::Inconclusive
            && cause.get("type").and_then(Value::as_str) == Some("verus-obligation-unproved")
        {
            if origin != ProviderParty::FirstParty
                || members.get("backend").and_then(Value::as_str) != Some("verus")
            {
                return Err(Defect::unknown_cause("/cause/type".to_owned()));
            }
            if members.get("kind").and_then(Value::as_str) != Some("operation-contract") {
                return Err(Defect::invalid("/cause/type".to_owned()));
            }
        }
        if result == ResultValue::Inconclusive
            && cause.get("type").and_then(Value::as_str) == Some("evaluation-stopped")
            && (origin != ProviderParty::FirstParty
                || members.get("kind").and_then(Value::as_str) != Some("operation-contract")
                || !matches!(
                    members.get("backend").and_then(Value::as_str),
                    Some("kani" | "verus")
                ))
        {
            return Err(Defect::unknown_cause("/cause/type".to_owned()));
        }
        main = Main::Cause(read_cause(result, cause, origin)?);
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
            "counterexample" => rest.counterexample = Some(read_count(value, &pointer)?),
            "diagnostic" => rest.diagnostic = Some(read_diagnostic(value, &pointer)?),
            "certificate" | "cross_check" | "evidence" | "verdict" => {
                return Err(Defect::unsupported(pointer, name));
            }
            "task_search" => rest.task_search = Some(read_task_search(value)?),
            "scope" => rest.scope = Some(std::sync::Arc::new(read_proof_scope(value, &pointer)?)),
            // `basis`, `cause`, `certification` and `result` are read above.
            _ => {}
        }
    }
    let basis_type = members
        .get("basis")
        .and_then(|basis| basis.get("type"))
        .and_then(Value::as_str);
    let backend = members.get("backend").and_then(Value::as_str);
    let kind = members.get("kind").and_then(Value::as_str);
    let kani_proof = backend == Some("kani")
        && basis_type == Some("bounded-proof")
        && matches!(kind, Some("value-validity" | "operation-contract"));
    let verus_proof = backend == Some("verus")
        && basis_type == Some("verus")
        && kind == Some("operation-contract");
    let linked_proof = origin == ProviderParty::FirstParty && (kani_proof || verus_proof);
    if basis_type == Some("verus") && !verus_proof {
        return Err(if backend == Some("verus") {
            Defect::invalid("/basis/type".to_owned())
        } else {
            Defect::unknown_cause("/basis/type".to_owned())
        });
    }
    if linked_proof && !members.contains_key("scope") {
        return Err(Defect::missing("/scope".to_owned()));
    }
    if members.contains_key("scope") && !linked_proof {
        return Err(Defect::unknown("/scope".to_owned()));
    }
    if basis_type == Some("bounded-proof") && backend == Some("kani") && !kani_proof {
        return Err(Defect::unknown_cause("/basis/type".to_owned()));
    }
    assemble(result, origin, certification, main, rest)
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
fn expected_certification(
    origin: ProviderParty,
    basis: Option<&Value>,
    backend: Option<&Value>,
) -> Option<Certification> {
    if origin == ProviderParty::ThirdParty {
        return Some(Certification::Trusted);
    }
    let basis = basis?.as_object()?;
    match basis.get("type")?.as_str()? {
        "verus" => Some(Certification::Uncertified),
        "bounded-proof" if backend.and_then(Value::as_str) == Some("kani") => {
            Some(Certification::Uncertified)
        }
        "bounded-proof" | "exact-value" | "value-bounds" | "zone-certified" | "closed-form"
        | "witnessed" => Some(Certification::Certified),
        "bounded-solver" | "inductive-solver" => Some(Certification::Uncertified),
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
    let expected = expected_certification(origin, members.get("basis"), members.get("backend"));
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
    Cause(CauseValue),
}

/// The members read after `basis` and `cause`.
#[derive(Default)]
struct Rest {
    counterexample: Option<u64>,
    backend: Option<BackendId>,
    kind: Option<ClaimKind>,
    request_index: Option<u64>,
    diagnostic: Option<Diagnostic>,
    task_search: Option<TaskSearchEvidence>,
    scope: Option<std::sync::Arc<Value>>,
}

struct Diagnostic {
    code: String,
    wire: Value,
    not_digitisable: Option<NotDigitisable>,
}

/// A cause as the planner holds it.
enum CauseValue {
    ToolFailure(ToolFailure),
    Spill(fsl_replay_base::proof_result::SpillStorageFailure),
    Inconclusive(InconclusiveCause),
    Unsupported(UnavailabilityCause),
    Incomplete(IncompleteCause, Option<LimitFacts>, bool),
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
                "verus" => {
                    let table: Table = &[("verus", &["function", "tool"], &[])];
                    let (members, _) = typed_object(value, "basis", table)?;
                    let function_wire = member_of(members, "function", "/basis")?
                        .as_array()
                        .ok_or_else(|| Defect::wrong_kind("/basis/function".to_owned()))?;
                    if function_wire.is_empty() {
                        return Err(Defect::invalid("/basis/function".to_owned()));
                    }
                    let mut function = Vec::with_capacity(function_wire.len());
                    for (index, component) in function_wire.iter().enumerate() {
                        let pointer = format!("/basis/function/{index}");
                        let component = read_text(component, &pointer)?;
                        if component.is_empty() {
                            return Err(Defect::invalid(pointer));
                        }
                        function.push(component);
                    }
                    let tool = member_of(members, "tool", "/basis")?
                        .as_object()
                        .ok_or_else(|| Defect::wrong_kind("/basis/tool".to_owned()))?;
                    check_task_members(tool, &["name", "version", "options"], "/basis/tool")?;
                    let name =
                        read_text(member_of(tool, "name", "/basis/tool")?, "/basis/tool/name")?;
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
                    let raw_options = member_of(tool, "options", "/basis/tool")?
                        .as_array()
                        .ok_or_else(|| Defect::wrong_kind("/basis/tool/options".to_owned()))?;
                    let mut options = Vec::with_capacity(raw_options.len());
                    for (index, option) in raw_options.iter().enumerate() {
                        options.push(read_text(option, &format!("/basis/tool/options/{index}"))?);
                    }
                    return Ok(ProofBasis::Verus {
                        function,
                        tool: fsl_replay_base::proof_result::VerusProofTool {
                            name,
                            version,
                            options,
                        },
                    });
                }
                // A basis whose certificate or evidence the planner cannot
                // hold.
                "exact-value" | "value-bounds" | "zone-certified" | "closed-form" | "witnessed" => {
                    return Err(Defect::unsupported("/basis/type".to_owned(), kind));
                }
                _ => {}
            }
        }
    }
    Ok(read_plugin_basis(value)?)
}

fn read_proof_scope(value: &Value, pointer: &str) -> Result<Value, Defect> {
    let entries = value
        .as_array()
        .ok_or_else(|| Defect::wrong_kind(pointer.to_owned()))?;
    let mut previous_kind = 0_u8;
    let mut previous_locus: Option<String> = None;
    for (index, entry) in entries.iter().enumerate() {
        let entry_pointer = format!("{pointer}/{index}");
        let members = entry
            .as_object()
            .ok_or_else(|| Defect::wrong_kind(entry_pointer.clone()))?;
        let kind = read_text(
            member_of(members, "kind", &entry_pointer)?,
            &format!("{entry_pointer}/kind"),
        )?;
        let rank = match kind.as_str() {
            "effective-range" => 0,
            "authored-precondition" => 1,
            _ => return Err(Defect::invalid(format!("{entry_pointer}/kind"))),
        };
        if rank < previous_kind {
            return Err(Defect::invalid(entry_pointer));
        }
        if rank != previous_kind {
            previous_locus = None;
        }
        previous_kind = rank;
        let expected: &[&str] = match rank {
            0 => &["kind", "locus", "lower", "upper"],
            1 => &["kind", "locus"],
            _ => unreachable!("rank comes from the scope-kind table"),
        };
        check_task_members(members, expected, &entry_pointer)?;
        let locus = member_of(members, "locus", &entry_pointer)?;
        if !locus.is_object() {
            return Err(Defect::wrong_kind(format!("{entry_pointer}/locus")));
        }
        let locus_key = serde_json::to_string(locus)
            .map_err(|_| Defect::invalid(format!("{entry_pointer}/locus")))?;
        if previous_locus
            .as_ref()
            .is_some_and(|previous| previous >= &locus_key)
        {
            return Err(Defect::invalid(format!("{entry_pointer}/locus")));
        }
        previous_locus = Some(locus_key);
        if rank == 0 {
            let lower = read_canonical_integer_string(
                member_of(members, "lower", &entry_pointer)?,
                &format!("{entry_pointer}/lower"),
            )?;
            let upper = read_canonical_integer_string(
                member_of(members, "upper", &entry_pointer)?,
                &format!("{entry_pointer}/upper"),
            )?;
            if compare_canonical_integers(&lower, &upper).is_gt() {
                return Err(Defect::invalid(entry_pointer));
            }
        }
    }
    Ok(value.clone())
}

fn read_canonical_integer_string(value: &Value, pointer: &str) -> Result<String, Defect> {
    let Some(text) = value.as_str() else {
        return Err(Defect::wrong_kind(pointer.to_owned()));
    };
    let digits = text.strip_prefix('-').unwrap_or(text);
    if digits.is_empty()
        || digits.bytes().any(|byte| !byte.is_ascii_digit())
        || (digits.len() > 1 && digits.starts_with('0'))
        || text == "-0"
    {
        return Err(Defect::invalid(pointer.to_owned()));
    }
    Ok(text.to_owned())
}

fn compare_canonical_integers(left: &str, right: &str) -> std::cmp::Ordering {
    let (left_negative, left_digits) = left
        .strip_prefix('-')
        .map_or((false, left), |digits| (true, digits));
    let (right_negative, right_digits) = right
        .strip_prefix('-')
        .map_or((false, right), |digits| (true, digits));
    match (left_negative, right_negative) {
        (true, false) => std::cmp::Ordering::Less,
        (false, true) => std::cmp::Ordering::Greater,
        (false, false) => left_digits
            .len()
            .cmp(&right_digits.len())
            .then_with(|| left_digits.cmp(right_digits)),
        (true, true) => right_digits
            .len()
            .cmp(&left_digits.len())
            .then_with(|| right_digits.cmp(left_digits)),
    }
}

type Table = &'static [(
    &'static str,
    &'static [&'static str],
    &'static [&'static str],
)];

const BOUNDED_PROOF: Table = &[("bounded-proof", &["checks"], &[])];

const INCOMPLETE: Table = &[
    (
        "limit-reached",
        &["limit", "setting", "value"],
        &["required"],
    ),
    ("bounded-search-incomplete", &["reason"], &[]),
    ("precision-budget", &["lower", "upper"], &[]),
    (IdleTailUndecided::CAUSE, &["reason", "state"], &[]),
    ("cancelled", &["source"], &[]),
    ("timed-out", &[], &[]),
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
    &["limit"],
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
    origin: ProviderParty,
) -> Result<CauseValue, Defect> {
    match result {
        ResultValue::Inconclusive => read_inconclusive(value, origin).map(CauseValue::Inconclusive),
        ResultValue::Incomplete => read_incomplete(value),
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
            typed_object(value, "cause", FAILED)?;
            ToolFailure::read_stage_cause(value)
                .map(CauseValue::ToolFailure)
                .ok_or_else(|| Defect::invalid("/cause".to_owned()))
        }
        // `proved`, `tested` and `measured` define no `cause`.
        ResultValue::Proved | ResultValue::Tested | ResultValue::Measured => Ok(CauseValue::Plain),
    }
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-99")]
fn read_inconclusive(value: &Value, origin: ProviderParty) -> Result<InconclusiveCause, Defect> {
    // A first-party cause the plugin reader's table leaves out. Every one is
    // read here, before the plugin reader, because that reader refuses the
    // core-only causes as a plugin may not send them.
    if let Some(kind) = value.get("type").and_then(Value::as_str) {
        match kind {
            "fingerprint-collision-bound" => return search::collision(value),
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
            "verus-obligation-unproved" => {
                const VERUS_CAUSE: Table = &[("verus-obligation-unproved", &[], &[])];
                typed_object(value, "cause", VERUS_CAUSE)?;
                return Ok(InconclusiveCause::VerusObligationUnproved);
            }
            "evaluation-stopped" => {
                const EVALUATION_STOPPED: Table =
                    &[("evaluation-stopped", &["where", "stop"], &[])];
                let members = typed_object(value, "cause", EVALUATION_STOPPED)?;
                let where_ =
                    serde_json::from_value(member_of(members.0, "where", "/cause")?.clone())
                        .map_err(|_| Defect::invalid("/cause/where".to_owned()))?;
                let stop = serde_json::from_value(member_of(members.0, "stop", "/cause")?.clone())
                    .map_err(|_| Defect::invalid("/cause/stop".to_owned()))?;
                return Ok(InconclusiveCause::EvaluationStopped { where_, stop });
            }
            "replay-parity" | "replay-refused" if origin == ProviderParty::FirstParty => {
                const REPLAY_CAUSES: Table =
                    &[("replay-parity", &[], &[]), ("replay-refused", &[], &[])];
                typed_object(value, "cause", REPLAY_CAUSES)?;
                return Ok(if kind == "replay-parity" {
                    InconclusiveCause::ObservedReplayParity
                } else {
                    InconclusiveCause::ObservedReplayRefusal
                });
            }
            "replay-parity" | "replay-refused" | "cross-check-disagreement" => {
                return Err(Defect::unsupported("/cause/type".to_owned(), kind));
            }
            _ => {}
        }
    }
    Ok(read_plugin_inconclusive_cause(value)?)
}

#[ix_trace_rs::string_edge]
fn read_incomplete(value: &Value) -> Result<CauseValue, Defect> {
    let (members, name) = typed_object(value, "cause", INCOMPLETE)?;
    match name {
        "limit-reached" => {
            let limit = read_text(member_of(members, "limit", "/cause")?, "/cause/limit")?;
            let setting = read_text(member_of(members, "setting", "/cause")?, "/cause/setting")?;
            let value = read_count(member_of(members, "value", "/cause")?, "/cause/value")?;
            let required = match members.get("required") {
                None => None,
                Some(raw) => Some(read_positive_decimal(raw, "/cause/required")?),
            };
            Ok(CauseValue::Incomplete(
                IncompleteCause::ResourceExhausted,
                Some(LimitFacts {
                    limit,
                    value,
                    setting,
                    required,
                }),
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
            let source = match source.as_str() {
                Some("requested") => CancelCause::Requested,
                Some("deadline") => CancelCause::Deadline,
                Some(_) => return Err(Defect::invalid("/cause/source".to_owned())),
                None => return Err(Defect::wrong_kind("/cause/source".to_owned())),
            };
            Ok(CauseValue::Incomplete(
                IncompleteCause::Cancelled { source },
                None,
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

fn read_task_search(value: &Value) -> Result<TaskSearchEvidence, Defect> {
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
    if fsl_foundation::node_wire::node_key_from_json(node_id).is_err()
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
        read_task_zone(zone, &format!("{base}/zone"))?;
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
    let limit = members
        .get("limit")
        .map(|raw| {
            let (limit_members, _) = typed_object(raw, "limit", TASK_SEARCH_LIMIT)?;
            Ok::<_, Defect>(LimitFacts {
                limit: read_text(
                    member_of(limit_members, "limit", "/task_search/limit")?,
                    "/task_search/limit/limit",
                )?,
                value: read_count(
                    member_of(limit_members, "value", "/task_search/limit")?,
                    "/task_search/limit/value",
                )?,
                setting: read_text(
                    member_of(limit_members, "setting", "/task_search/limit")?,
                    "/task_search/limit/setting",
                )?,
                required: None,
            })
        })
        .transpose()?;
    Ok(TaskSearchEvidence {
        identity: identity.clone(),
        nodes,
        edges,
        frontier,
        limit,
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

fn read_task_zone(value: &Value, pointer: &str) -> Result<(), Defect> {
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
            fsl_replay_base::shared_wire::DbmBound::read(cell).map_err(|defect| {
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
    let mut limit_reached = None;
    if let Main::Cause(cause) = &main {
        search::check_kind(cause, kind)?;
    }
    let record = match (result, main) {
        (ResultValue::Proved, Main::Basis(basis)) => match origin {
            ProviderParty::ThirdParty => {
                TerminalRecord::from_plugin_proof(index, backend.clone(), basis)?
            }
            ProviderParty::FirstParty => TerminalRecord::decoded_observation(
                index,
                backend.clone(),
                TerminalValue::Proved {
                    basis: match rest.scope.as_ref() {
                        Some(scope) => ProofBasis::Linked {
                            basis: Box::new(basis),
                            scope: std::sync::Arc::clone(scope),
                        },
                        None => basis,
                    },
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
            Main::Cause(CauseValue::Incomplete(cause, facts, unresolved)),
        ) => {
            let task_search = rest.task_search.as_ref();
            if task_search.is_some_and(|evidence| {
                rest.kind != Some(ClaimKind::Schedulability) || evidence.limit != facts
            }) || (unresolved && task_search.is_none())
                || (unresolved && facts.is_some())
                || (task_search.is_some() && facts.is_none() && !unresolved)
                || (rest.kind == Some(ClaimKind::Schedulability)
                    && (facts.is_some() || unresolved)
                    && task_search.is_none())
            {
                return Err(Defect::invalid("/task_search".to_owned()));
            }
            limit_reached = facts;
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
        counterexample: rest.counterexample,
        certification,
        diagnostic: diagnostic_wire,
        not_digitisable,
        limit_reached,
        task_search: rest.task_search,
        scope: rest.scope,
    })
}

#[cfg(test)]
mod analyze_spill {
    use super::*;
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn record() -> Value {
        json!({
            "settled_by": "result", "backend": "en-1", "result": "incomplete",
            "cause": {
                "kind": "limit-reached", "limit": "spill_memory_bytes",
                "setting": "model_check.spill_memory_ceiling_bytes", "value": 1024
            }
        })
    }

    fn read(value: &Value) -> Result<ResultEntry, ResultEntryRefusal> {
        read_analyze_record(
            value,
            7,
            "temporal-satisfaction",
            ProviderParty::FirstParty,
            false,
        )
    }

    #[test]
    #[trace("FR-255-AC-12")]
    fn restores_the_native_spill_limit_and_original_byte_ceiling() {
        let entry = read(&record()).expect("admitted EN-1 spill stop");
        let facts = entry.limit_reached.unwrap();
        assert_eq!(facts.limit, "spill_memory_bytes");
        assert_eq!(facts.setting, "model_check.spill_memory_ceiling_bytes");
        assert_eq!(facts.value, 1024);
        assert_eq!(facts.required, None);
        assert_eq!(entry.record.value().category().as_str(), "incomplete");
        assert_eq!(entry.record.value().category().exit_code(), 22);
        assert!(matches!(
            entry.record.value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::SpillMemoryBytes,
                value: 1024,
                required: None
            })
        ));
    }

    #[test]
    #[trace("FR-621-AC-34", "FSpec-FR-331-AC-77")]
    fn refuses_spill_for_unrelated_claim_kinds() {
        for kind in ["value-validity", "finite-replay", "refinement"] {
            let refusal = read_analyze_record(&record(), 7, kind, ProviderParty::FirstParty, false)
                .unwrap_err();
            assert_eq!(refusal.item_index, 7);
            assert_eq!(refusal.pointer, "/cause/limit", "{kind}");
            assert_eq!(refusal.cause, EntryCause::InvalidValue, "{kind}");
        }
        let contract = read_analyze_record(
            &record(),
            7,
            "operation-contract",
            ProviderParty::FirstParty,
            false,
        )
        .expect("caller binds the operation contract to the invariant route");
        assert_eq!(contract.kind, ClaimKind::OperationContract);
        let mut global = record();
        global["backend"] = json!("protocol-analysis");
        let protocol = read_analyze_record(
            &global,
            7,
            "global-conformance",
            ProviderParty::FirstParty,
            false,
        )
        .expect("caller binds the global claim to the protocol search");
        assert_eq!(protocol.kind, ClaimKind::GlobalConformance);
        assert_eq!(protocol.limit_reached.unwrap().value, 1024);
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
                "/cause/limit",
                EntryCause::UnsupportedFeature {
                    feature: "model_check.max_states".to_owned(),
                },
            ),
            (
                "limit",
                json!("max_states"),
                "/cause/limit",
                EntryCause::UnsupportedFeature {
                    feature: "model_check.spill_memory_ceiling_bytes".to_owned(),
                },
            ),
            ("value", json!(0), "/cause/value", EntryCause::InvalidValue),
            (
                "value",
                json!(MAX_COUNT + 1),
                "/cause/value",
                EntryCause::InvalidValue,
            ),
            (
                "value",
                json!("1024"),
                "/cause/value",
                EntryCause::WrongValueKind,
            ),
            (
                "extra",
                json!(true),
                "/cause/extra",
                EntryCause::UnknownMember,
            ),
            (
                "required",
                json!("1"),
                "/cause/required",
                EntryCause::UnsupportedFeature {
                    feature: "statistical prerequisite limits".to_owned(),
                },
            ),
        ] {
            let mut malformed = record();
            malformed["cause"][member] = value;
            let refusal = read(&malformed).unwrap_err();
            assert_eq!(refusal.item_index, 7);
            assert_eq!(refusal.pointer, pointer, "{malformed}");
            assert_eq!(refusal.cause, cause, "{malformed}");
        }
    }
}

#[cfg(test)]
mod linked_proof_entry_tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn verus_entry() -> Value {
        json!({
            "request_index":0,
            "backend":"verus",
            "kind":"operation-contract",
            "result":"proved",
            "basis":{
                "type":"verus",
                "function":["store", "Version", "attempt_update"],
                "tool":{"name":"verus", "version":"0.2026.12.17", "options":["--rlimit", "400"]}
            },
            "certification":"uncertified",
            "scope":[
                {"kind":"effective-range", "locus":{"node":{"path":["0"], "package":"pkg"}}, "lower":"0", "upper":"1000"},
                {"kind":"authored-precondition", "locus":{"node":{"path":["1"], "package":"pkg"}}}
            ]
        })
    }

    fn kani_entry() -> Value {
        json!({
            "request_index":0,
            "backend":"kani",
            "kind":"value-validity",
            "result":"proved",
            "basis":{"type":"bounded-proof", "checks":17},
            "certification":"uncertified",
            "scope":[
                {"kind":"effective-range", "locus":{"node":{"path":["0"], "package":"pkg"}}, "lower":"0", "upper":"3"},
                {"kind":"authored-precondition", "locus":{"node":{"path":["1"], "package":"pkg"}}}
            ]
        })
    }

    #[test]
    fn linked_bounded_kani_basis_scope_and_uncertified_label_are_admitted() {
        let entry = kani_entry();
        let read = read_result_entry(&entry, 0, ProviderParty::FirstParty)
            .expect("bounded linked Kani entry is admitted");
        assert_eq!(read.certification, Some(Certification::Uncertified));
        assert_eq!(read.scope.as_deref(), entry.get("scope"));
        assert!(matches!(
            read.record.value().proof_view().map(|(basis, _)| basis),
            Some(ProofBasis::Linked { basis, scope })
                if matches!(basis.as_ref(), ProofBasis::Checks { success_checks: 17 })
                    && scope.as_ref() == &entry["scope"]
        ));
    }

    #[test]
    #[trace("FSpec-FR-331-AC-91")]
    fn linked_verus_basis_and_scope_are_admitted_and_retained() {
        let mut entry = verus_entry();
        entry["basis"]["tool"]["options"] = json!(["--rlimit", "400", "--rlimit", "800"]);
        let read = read_result_entry(&entry, 0, ProviderParty::FirstParty)
            .expect("linked Verus result is admitted by the result reader");
        assert_eq!(
            read.record
                .value()
                .proof_view()
                .map(|(_, certification)| certification),
            Some(Certification::Uncertified)
        );
        assert_eq!(read.scope.as_deref(), entry.get("scope"));
        assert!(matches!(
            read.record.value().proof_view().map(|(basis, _)| basis),
            Some(ProofBasis::Linked { basis, scope })
                if matches!(basis.as_ref(), ProofBasis::Verus { function, tool }
                    if function == &["store", "Version", "attempt_update"]
                        && tool.version == "0.2026.12.17"
                        && tool.options == ["--rlimit", "400", "--rlimit", "800"])
                    && scope.as_ref() == &entry["scope"]
        ));
    }

    #[test]
    fn linked_proof_scope_rejects_state_constraints_without_an_admitted_selector() {
        let mut entry = kani_entry();
        entry["kind"] = json!("operation-contract");
        entry["scope"].as_array_mut().unwrap().push(json!({
            "kind":"state-constraint",
            "locus":{"node":{"path":["2"], "package":"pkg"}}
        }));
        let refusal = read_result_entry(&entry, 0, ProviderParty::FirstParty)
            .expect_err("this route has no admitted state constraint selector");
        assert_eq!(refusal.pointer, "/scope/2/kind");

        let mut verus = verus_entry();
        verus["scope"] = entry["scope"].clone();
        let refusal = read_result_entry(&verus, 0, ProviderParty::FirstParty)
            .expect_err("Verus cannot report a state constraint");
        assert_eq!(refusal.pointer, "/scope/2/kind");
    }

    #[test]
    fn linked_proof_scope_requires_canonical_order_and_inclusive_ranges() {
        let mut entry = verus_entry();
        entry["scope"][0]["lower"] = json!("01");
        let refusal = read_result_entry(&entry, 0, ProviderParty::FirstParty)
            .expect_err("range endpoints must use canonical integer strings");
        assert_eq!(refusal.pointer, "/scope/0/lower");

        entry = verus_entry();
        entry["scope"][0]["lower"] = json!("1001");
        let refusal = read_result_entry(&entry, 0, ProviderParty::FirstParty)
            .expect_err("inverted ranges are refused");
        assert_eq!(refusal.pointer, "/scope/0");

        entry = verus_entry();
        entry.as_object_mut().unwrap().remove("scope");
        let refusal = read_result_entry(&entry, 0, ProviderParty::FirstParty)
            .expect_err("a linked proof requires its scope member");
        assert_eq!(refusal.pointer, "/scope");
    }

    #[test]
    #[trace("FSpec-FR-331-AC-94")]
    fn verus_basis_is_linked_operation_contract_only() {
        let mut entry = verus_entry();
        entry["backend"] = json!("kani");
        let refusal = read_result_entry(&entry, 0, ProviderParty::FirstParty)
            .expect_err("the Verus basis requires the linked Verus backend");
        assert_eq!(refusal.pointer, "/basis/type");

        entry = verus_entry();
        entry["certification"] = json!("trusted");
        let refusal = read_result_entry(&entry, 0, ProviderParty::ThirdParty)
            .expect_err("a process/plugin origin cannot claim linked Verus basis");
        assert_eq!(refusal.pointer, "/basis/type");
    }

    #[test]
    #[trace("FSpec-FR-331-AC-92", "FSpec-FR-331-AC-94")]
    fn linked_verus_unproved_is_a_closed_operation_contract_cause() {
        let entry = json!({
            "request_index":0, "backend":"verus", "kind":"operation-contract",
            "result":"inconclusive", "cause":{"type":"verus-obligation-unproved"}
        });
        let read = read_result_entry(&entry, 0, ProviderParty::FirstParty).unwrap();
        assert!(matches!(
            read.record.value(),
            TerminalValue::Inconclusive(InconclusiveCause::VerusObligationUnproved)
        ));
        let refused = read_result_entry(&entry, 0, ProviderParty::ThirdParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::UnknownCause);
        assert_eq!(refused.pointer, "/cause/type");

        let mut foreign = entry.clone();
        foreign["kind"] = json!("value-validity");
        let refused = read_result_entry(&foreign, 0, ProviderParty::FirstParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::InvalidValue);
        assert_eq!(refused.pointer, "/cause/type");

        let mut extra = entry;
        extra["cause"]["detail"] = json!("unknown");
        let refused = read_result_entry(&extra, 0, ProviderParty::FirstParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::UnknownMember);
        assert_eq!(refused.pointer, "/cause/detail");
    }

    #[test]
    #[trace("FSpec-FR-331-AC-91", "FSpec-FR-331-AC-92", "FSpec-FR-331-AC-94")]
    fn linked_verus_rejects_foreign_basis_and_cause_forms() {
        let mut entry = verus_entry();
        entry["certification"] = json!("certified");
        let refused = read_result_entry(&entry, 0, ProviderParty::FirstParty).unwrap_err();
        assert!(matches!(
            refused.cause,
            EntryCause::CertificationMismatch { .. }
        ));
        assert_eq!(refused.pointer, "/certification");

        entry = verus_entry();
        entry["basis"].as_object_mut().unwrap().remove("function");
        let refused = read_result_entry(&entry, 0, ProviderParty::FirstParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::MissingMember);
        assert_eq!(refused.pointer, "/basis/function");

        entry = verus_entry();
        entry["basis"]["extra"] = json!(true);
        let refused = read_result_entry(&entry, 0, ProviderParty::FirstParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::UnknownMember);
        assert_eq!(refused.pointer, "/basis/extra");

        entry = verus_entry();
        entry["kind"] = json!("value-validity");
        let refused = read_result_entry(&entry, 0, ProviderParty::FirstParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::InvalidValue);
        assert_eq!(refused.pointer, "/basis/type");

        let mut proved = verus_entry();
        proved["cause"] = json!({"type": "verus-obligation-unproved"});
        let refused = read_result_entry(&proved, 0, ProviderParty::FirstParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::UnknownMember);
        assert_eq!(refused.pointer, "/cause");

        let mut entry = json!({
            "request_index":0, "backend":"kani", "kind":"operation-contract",
            "result":"inconclusive", "cause":{"type":"verus-obligation-unproved"}
        });
        let refused = read_result_entry(&entry, 0, ProviderParty::FirstParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::UnknownCause);
        assert_eq!(refused.pointer, "/cause/type");

        entry["backend"] = json!("verus");
        entry["result"] = json!("refuted");
        entry["counterexample"] = json!(0);
        let refused = read_result_entry(&entry, 0, ProviderParty::FirstParty).unwrap_err();
        assert_eq!(refused.cause, EntryCause::UnknownCause);
        assert_eq!(refused.pointer, "/cause/type");
    }
}

#[cfg(test)]
mod linked_evaluation_stopped_tests {
    use super::*;
    use fsl_replay_base::proof_result::{InconclusiveCause, LinkedEvaluationStop, TerminalValue};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    const VECTORS: &str = "proposals/backend-provider-v1/vectors.json";

    fn vectors() -> Value {
        serde_json::from_slice(
            filament_specification::published_file(VECTORS)
                .expect("the pinned FSpec publishes backend-provider vectors"),
        )
        .expect("backend-provider vectors are JSON")
    }

    fn result(vectors: &Value, name: &str) -> Value {
        vectors["positive"]
            .as_array()
            .expect("positive vectors")
            .iter()
            .find(|vector| vector["name"] == name)
            .unwrap_or_else(|| panic!("missing positive vector {name}"))["document"]["results"][0]
            .clone()
    }

    fn refusal_result(vectors: &Value, name: &str) -> Value {
        let refusal = vectors["adverse"]
            .as_array()
            .expect("adverse vectors")
            .iter()
            .find(|vector| vector["name"] == name)
            .unwrap_or_else(|| panic!("missing reader refusal vector {name}"));
        let mut row = result(vectors, refusal["base"].as_str().expect("base vector name"));
        for patch in refusal["patch"].as_array().expect("vector patch") {
            let path = patch["path"].as_str().expect("patch path");
            let path = path
                .strip_prefix("/results/0")
                .expect("result vector patch applies to its result row");
            let (parent, member) = path.rsplit_once('/').expect("patch member path");
            let target = if parent.is_empty() {
                &mut row
            } else {
                row.pointer_mut(parent).expect("patch parent exists")
            };
            match patch["op"].as_str().expect("patch operation") {
                "remove" => {
                    target
                        .as_object_mut()
                        .expect("remove target parent object")
                        .remove(member)
                        .expect("removed vector member exists");
                }
                "add" | "replace" => {
                    target[member] = patch["value"].clone();
                }
                operation => panic!("unsupported provider vector patch {operation}"),
            }
        }
        row
    }

    #[test]
    #[trace("FSpec-FR-331-AC-99")]
    fn linked_operation_contract_evaluation_stop_vectors_retain_closed_payloads() {
        let vectors = vectors();
        for name in [
            "linked-kani-evaluation-accounting-stop",
            "linked-kani-evaluation-capacity-stop",
            "linked-kani-evaluation-refused",
            "linked-kani-evaluation-fault",
        ] {
            let row = result(&vectors, name);
            let read = read_result_entry(&row, 0, ProviderParty::FirstParty)
                .unwrap_or_else(|refusal| panic!("{name}: {refusal:?}"));
            let TerminalValue::Inconclusive(InconclusiveCause::EvaluationStopped { where_, stop }) =
                read.record.value()
            else {
                panic!("{name}: expected the typed evaluator stop")
            };
            assert_eq!(
                serde_json::to_value(where_).unwrap(),
                row["cause"]["where"],
                "{name} location"
            );
            assert_eq!(
                serde_json::to_value(stop).unwrap(),
                row["cause"]["stop"],
                "{name} stop payload"
            );
        }

        let mut wrong_kind = result(&vectors, "linked-kani-evaluation-accounting-stop");
        wrong_kind["kind"] = json!("value-validity");
        let refusal = read_result_entry(&wrong_kind, 0, ProviderParty::FirstParty)
            .expect_err("operation-contract-only cause");
        assert_eq!(refusal.pointer, "/cause/type");
        assert_eq!(refusal.cause.code(), "invalid_result");
        assert_eq!(refusal.cause.as_str(), "unknown-cause");
        let mut process_result = result(&vectors, "linked-kani-evaluation-accounting-stop");
        let process_refusal = fsl_replay_certificate_check::proof_result::plugin_read::read_plugin_inconclusive_cause(&process_result["cause"])
        .expect_err("the process-provider cause reader stays closed");
        assert!(matches!(
            process_refusal,
            fsl_replay_base::proof_result::PluginResultRefusal::UnknownSpelling { pointer }
                if pointer == "/cause/type"
        ));

        let refusal = read_result_entry(&process_result, 0, ProviderParty::ThirdParty)
            .expect_err("process providers cannot report this first-party stop");
        assert_eq!(refusal.pointer, "/cause/type");
        assert_eq!(refusal.cause.code(), "invalid_result");
        assert_eq!(refusal.cause.as_str(), "unknown-cause");

        for (name, pointer, cause) in [
            (
                "linked-evaluation-stop-without-locus",
                "/cause/where",
                "missing-member",
            ),
            (
                "linked-evaluation-stop-without-attempted-charge",
                "/cause/stop",
                "invalid-value",
            ),
            (
                "linked-evaluation-stop-with-cancellation",
                "/cause/stop",
                "invalid-value",
            ),
            (
                "linked-evaluation-stop-on-value-validity",
                "/cause/type",
                "unknown-cause",
            ),
            (
                "linked-evaluation-capacity-without-owner",
                "/cause/stop",
                "invalid-value",
            ),
            (
                "linked-evaluation-fault-without-diagnostic",
                "/cause/stop",
                "invalid-value",
            ),
        ] {
            let row = refusal_result(&vectors, name);
            let refusal = read_result_entry(&row, 0, ProviderParty::FirstParty)
                .expect_err("adverse stop vector is refused");
            assert_eq!(refusal.pointer, pointer, "{name}");
            assert_eq!(refusal.cause.as_str(), cause, "{name}");
        }

        let mut limit = result(&vectors, "linked-kani-evaluation-accounting-stop");
        limit["cause"]["stop"] = json!({
            "type":"limit-reached", "limit":"max_candidates", "value":"8",
            "setting":"expansion.max_candidates", "attempted":"9"
        });
        let read = read_result_entry(&limit, 0, ProviderParty::FirstParty)
            .expect("closed diagnostic limit stop is admitted");
        assert!(matches!(
            read.record.value(),
            TerminalValue::Inconclusive(InconclusiveCause::EvaluationStopped {
                stop: LinkedEvaluationStop::LimitReached { .. },
                ..
            })
        ));

        for (name, stop) in [
            (
                "unknown accounting setting",
                json!({"type":"accounting", "limit":"work_units", "value":"8",
                    "setting":"accounting.result_units", "consumed":"8", "next_charge":"1",
                    "charge_point":"ordering.arithmetic"}),
            ),
            (
                "unknown accounting charge point",
                json!({"type":"accounting", "limit":"work_units", "value":"8",
                    "setting":"accounting.work_units", "consumed":"8", "next_charge":"1",
                    "charge_point":"ordering.arithmetics"}),
            ),
            (
                "noncanonical configured limit",
                json!({"type":"accounting", "limit":"work_units", "value":"08",
                    "setting":"accounting.work_units", "consumed":"8", "next_charge":"1",
                    "charge_point":"ordering.arithmetic"}),
            ),
            (
                "noncanonical attempted charge",
                json!({"type":"accounting", "limit":"work_units", "value":"8",
                    "setting":"accounting.work_units", "consumed":"8", "next_charge":"01",
                    "charge_point":"ordering.arithmetic"}),
            ),
            (
                "mismatched diagnostic limit setting",
                json!({"type":"limit-reached", "limit":"max_candidates", "value":"8",
                    "setting":"analysis.retained_bytes", "attempted":"9"}),
            ),
            (
                "noncanonical diagnostic attempted total",
                json!({"type":"limit-reached", "limit":"max_candidates", "value":"8",
                    "setting":"expansion.max_candidates", "attempted":"09"}),
            ),
        ] {
            let mut malformed = result(&vectors, "linked-kani-evaluation-accounting-stop");
            malformed["cause"]["stop"] = stop;
            let refusal =
                read_result_entry(&malformed, 0, ProviderParty::FirstParty).expect_err(name);
            assert_eq!(refusal.pointer, "/cause/stop", "{name}");
            assert_eq!(refusal.cause.as_str(), "invalid-value", "{name}");
        }

        for (name, stop) in [
            (
                "diagnostic limit attempted total equals configured cap",
                json!({"type":"limit-reached", "limit":"max_candidates", "value":"8",
                    "setting":"expansion.max_candidates", "attempted":"8"}),
            ),
            (
                "accounting attempted charge only reaches configured cap",
                json!({"type":"accounting", "limit":"work_units", "value":"8",
                    "setting":"accounting.work_units", "consumed":"7", "next_charge":"1",
                    "charge_point":"ordering.arithmetic"}),
            ),
            (
                "accounting consumed already exceeds configured cap",
                json!({"type":"accounting", "limit":"work_units", "value":"8",
                    "setting":"accounting.work_units", "consumed":"9", "next_charge":"1",
                    "charge_point":"ordering.arithmetic"}),
            ),
            (
                "capacity request fits available capacity",
                json!({"type":"capacity", "owner":{"node":{"ordinal":0,"package":"example","path":["Account"]},
                    "occurrence":{"role":"claim","ordinal":0}}, "required":"8", "available":"8"}),
            ),
        ] {
            let mut malformed = result(&vectors, "linked-kani-evaluation-accounting-stop");
            malformed["cause"]["stop"] = stop;
            let refusal =
                read_result_entry(&malformed, 0, ProviderParty::FirstParty).expect_err(name);
            assert_eq!(refusal.pointer, "/cause/stop", "{name}");
            assert_eq!(refusal.cause.as_str(), "invalid-value", "{name}");
        }

        let mut malformed_diagnostic = result(&vectors, "linked-kani-evaluation-refused");
        malformed_diagnostic["cause"]["stop"]["diagnostic"]["cause"] = json!("Not-A-Slug");
        let refusal = read_result_entry(&malformed_diagnostic, 0, ProviderParty::FirstParty)
            .expect_err("typed FR-272 diagnostic rejects malformed cause spellings");
        assert_eq!(refusal.pointer, "/cause/stop", "diagnostic shape");
        assert_eq!(refusal.cause.as_str(), "invalid-value", "diagnostic shape");
    }

    #[test]
    #[trace("FSpec-FR-331-AC-99")]
    fn bp98_vacuous_first_operation_does_not_hide_a_later_evaluation_stop() {
        let vectors = vectors();
        let bp98 = vectors["kani_member_settlement"]
            .as_array()
            .expect("positive vectors")
            .iter()
            .find(|vector| vector["id"] == "vacuous-first-later-evaluation-stop")
            .expect("BP-98 vector");
        assert_eq!(
            bp98["members"],
            json!([
                {"operation":"hold", "outcome":"vacuous"},
                {"operation":"deposit", "outcome":"evaluation-stopped"}
            ])
        );
    }
}

#[cfg(test)]
mod byte_certification_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn byte_read_caps_inline_and_shared_proofs_without_changing_their_source_or_entry() {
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
            )
            .expect("the strict first-party reader accepts this proof");
            assert_eq!(entry.certification, Some(Certification::Certified));
            assert_eq!(
                entry.record.value().certification(),
                Some(Certification::Certified)
            );
            let source = if shared {
                let mut owner =
                    fsl_replay_base::proof_result::read_proof_cap_fixtures::owner(65_536);
                let (record, source) = entry
                    .record
                    .try_share_value(&mut owner)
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
            assert!(read.limit_reached.is_none());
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
                assert!(std::ptr::eq(view.original_value(), source.as_ref()));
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
        let refusal = defect.into_refusal(3);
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
        let refusal = defect.into_refusal(5);
        assert_eq!(refusal.item_index, 5);
        assert_eq!(refusal.pointer, "/counterexample/trace");
        assert_eq!(refusal.pointer.as_ptr(), original_pointer);
        assert_eq!(refusal.cause, EntryCause::MissingMember);
        assert!(refusal.original_inconclusive.is_none());
    }
}
