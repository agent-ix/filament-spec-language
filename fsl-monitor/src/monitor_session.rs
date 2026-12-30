// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-643: the stepping monitor. A [`MonitorSession`] takes the observations
//! of one trace one at a time, carries the progress ledger and the stamp
//! order between steps, and reports after each step the status FR-283's batch
//! `monitor` gives over the trace observed so far.
//!
//! Each clause is evaluated by FR-820's carried [`ClauseState`], advanced
//! once per call: it holds an observation's value only while the clause can
//! still read it and each position's identity while the clause may still
//! cite it, so `retained_positions` and `retained_identities` bound the
//! session's memory. A settled clause's state is dropped.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNode;
#[cfg(feature = "test-support")]
use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::model::temporal::{Activation, TemporalProfile};
use filament_exact::{
    Cancel, CancelCause, LimitKind, Needed, PhysicalStop, Stop, Value, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::temporal::evidence::TraceBinding;
use fsl_eval::temporal::{MonitorCoverageBoundary, MonitorPositionOrder, ProgressLedger};
use fsl_foundation::diagnostic::{Code, EncodingRefusal, LimitExceeded, StageFailure};
use fsl_foundation::node_wire::node_key_to_text;
use fsl_foundation::progress::{
    ContradictedDimension, LedgerBinding, ObservedPosition, ProgressAssertion, ProgressClosure,
    ProgressCompleteness, ProgressContradiction, ProgressValue,
};
use fsl_foundation::serde_object::Object;
use fsl_foundation::setting::Setting;
use fsl_foundation::stop_record::{
    limit_setting, NotAStop, StopCause, StopNeeded, StopRecord, StopUnit, DEADLINE_SETTING,
    LIVE_FRAMES_SETTING,
};
use fsl_package::CheckedPackage;
use fsl_package_base::number::ExactRational;
use fsl_replay::spine::{
    assertion_json, assertion_of, authenticate_emission, pending_report, AdmittedPosition,
    AdmittedValue, ClauseDisposition, ClauseRefusal, ClauseTraceKind, NativeConstructionFailure,
    PackageAuthentication, ProgressLimitReached, ProgressLowerBoundary, ProgressRefusal,
    TemporalVerdict, TimestampedCover, TimestampedMissingValuation, TimestampedObservation,
    TimestampedOrderKey,
};
use fsl_replay_clause::spine::clause::ClauseRunReport;
use fsl_replay_clause::spine::clause::{
    authenticate_package_trace, ClauseMark, ClauseOpen, ClauseProgress, ClauseProgressMark,
    ClauseState,
};
use fsl_replay_spine::spine::{read_ledger, write_ledger, TimestampedWindow, TraceInput};

use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    admit_record_sample, document_reference, AdmissionFailure, RecordFailure,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value as Json};
use sha2::{Digest, Sha256};

use crate::monitor::{
    record_of, refused, request_failure, DecidingReading, Failure, MonitorClause, MonitorLimits,
    MonitorRecord, MonitorRefusal, MonitorSettlement, MonitorUsage, Runs, SettleTrigger,
};

/// The format member of a checkpoint.
const STATE_FORMAT: &str = fsl_foundation::wire_format::WireFormat::MonitorStateV5.as_str();
const LEGACY_STATE_FORMAT: &str = fsl_foundation::wire_format::WireFormat::MonitorState.as_str();
const RETAINED_POSITIONS_SETTING: &str = Setting::MonitorRetainedPositions.name();
const NODE_COUNT_LIMIT: &str = "node count";

/// Allocator evidence from isolated mark/Prior construction scopes. Counts
/// include nested payloads and allocator overhead as observed by
/// `allocation-counter`; they do not claim live ownership after values move or
/// drop.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct MarkPriorAllocationProfile {
    /// Largest positive net allocation sum across isolated mark/Prior
    /// construction scopes for one monitor advance.
    pub peak_mark_prior_net_construction_bytes: u64,
    /// Largest `bytes_max` observed inside one construction scope.
    pub peak_construction_scope_bytes: u64,
}

#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Default)]
struct MarkPriorProfileState {
    profile: MarkPriorAllocationProfile,
    operation_net_bytes: i64,
    enabled: bool,
}

#[cfg(feature = "test-support")]
thread_local! {
    static MARK_PRIOR_PROFILE: Cell<MarkPriorProfileState> = const {
        Cell::new(MarkPriorProfileState {
            profile: MarkPriorAllocationProfile {
                peak_mark_prior_net_construction_bytes: 0,
                peak_construction_scope_bytes: 0,
            },
            operation_net_bytes: 0,
            enabled: false,
        })
    };
}

/// Reset and enable isolated mark/Prior allocation profiling.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn reset_mark_prior_allocation_profile() {
    MARK_PRIOR_PROFILE.with(|state| {
        state.set(MarkPriorProfileState {
            profile: MarkPriorAllocationProfile::default(),
            operation_net_bytes: 0,
            enabled: true,
        })
    });
}

/// Disable isolated mark/Prior allocation profiling.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn disable_mark_prior_allocation_profile() {
    MARK_PRIOR_PROFILE.with(|state| {
        let mut current = state.get();
        current.enabled = false;
        state.set(current);
    });
}

/// Read the mark/Prior allocation profile for this thread.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn mark_prior_allocation_profile() -> MarkPriorAllocationProfile {
    MARK_PRIOR_PROFILE.with(|state| state.get().profile)
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn begin_mark_prior_construction_profile() {
    MARK_PRIOR_PROFILE.with(|state| {
        let mut current = state.get();
        current.operation_net_bytes = 0;
        state.set(current);
    });
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn finish_mark_prior_construction_profile() {
    MARK_PRIOR_PROFILE.with(|state| {
        let mut current = state.get();
        current.profile.peak_mark_prior_net_construction_bytes = current
            .profile
            .peak_mark_prior_net_construction_bytes
            .max(u64::try_from(current.operation_net_bytes.max(0)).unwrap_or(u64::MAX));
        current.operation_net_bytes = 0;
        state.set(current);
    });
}

#[cfg(feature = "test-support")]
fn with_mark_prior_allocations(operation: impl FnOnce()) {
    if MARK_PRIOR_PROFILE.with(|state| !state.get().enabled) {
        operation();
        return;
    }
    let info = allocation_counter::measure(operation);
    MARK_PRIOR_PROFILE.with(|state| {
        let mut current = state.get();
        current.operation_net_bytes = current
            .operation_net_bytes
            .saturating_add(info.bytes_current);
        current.profile.peak_construction_scope_bytes = current
            .profile
            .peak_construction_scope_bytes
            .max(info.bytes_max);
        state.set(current);
    });
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct TimedCheckpoint {
    #[serde(deserialize_with = "Option::deserialize")]
    newest: Option<ExactRational>,
    #[serde(deserialize_with = "Option::deserialize")]
    through: Option<ExactRational>,
}

#[derive(serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct LedgerWindowCheckpoint {
    order: Vec<MonitorPositionOrder>,
    boundary: Option<MonitorCoverageBoundary>,
}

/// The trace kind a session's observations form (FR-641).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonitorTraceKind {
    /// A finite trace or prefix.
    Finite,
    /// A finite event-position or fixed-sample trace with progress.
    Progressed,
    /// A timestamped-event trace with progress.
    Timestamped,
    /// A pointwise timed trace (FR-642).
    Timed,
}

impl MonitorTraceKind {
    fn name(self) -> &'static str {
        match self {
            Self::Finite => "finite",
            Self::Progressed => "progressed",
            Self::Timestamped => "timestamped",
            Self::Timed => "timed",
        }
    }

    /// Whether this kind carries the progress ledger in its monitor summary.
    pub const fn carries_progress(self) -> bool {
        matches!(self, Self::Progressed | Self::Timestamped)
    }

    #[implements("FR-643-AC-10")]
    fn clause_kind(self) -> ClauseTraceKind {
        match self {
            Self::Progressed => ClauseTraceKind::Progressed,
            Self::Timestamped => ClauseTraceKind::Timestamped,
            Self::Finite => ClauseTraceKind::Finite,
            Self::Timed => ClauseTraceKind::Timed,
        }
    }
}

/// A session's opening request (FR-643 Inputs).
pub struct MonitorOpen<'a> {
    /// The selected clauses, in request order.
    pub clauses: Vec<MonitorClause>,
    /// The kind of trace the observations form.
    pub kind: MonitorTraceKind,
    /// Whether the first position is an authoritative origin.
    pub lower_boundary: ProgressLowerBoundary,
    /// The binding asserted by a clock-bearing trace; a timed trace may
    /// derive its binding from the authenticated clock row instead.
    pub binding: Option<TraceBinding>,
    /// How a `Timestamped` trace's stamps cover time; exact when absent.
    pub cover: Option<TimestampedCover>,
    /// The progress ledger the session starts from (FR-502).
    pub ledger: Option<ProgressLedger>,
    /// FR-056's package input.
    pub packages: &'a ModelPackageInput,
    /// The sources the package was checked from.
    pub sources: &'a [fsl_foundation::source::Source],
    /// The FR-050 clock configurations a clock-bearing kind needs.
    pub temporal_selections: &'a [fsl_package_base::TemporalClockSelection],
}

/// One observation's position.
#[derive(Clone, Copy, Debug)]
pub enum MonitorPosition<'a> {
    /// A snapshot document's bytes; it names its own identity.
    Snapshot(&'a [u8]),
    /// A record sample as its canonical JSON object text (FR-641).
    Sample(&'a str),
}

/// An observation's stamp.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MonitorStamp {
    /// A tick.
    Tick(u64),
    /// An exact rational, for a timed trace.
    Exact(ExactRational),
}

impl MonitorStamp {
    /// Read the canonical exact number of a timed stamp. Admission checks
    /// that its value is non-negative.
    ///
    /// # Errors
    /// A noncanonical, unreduced or out-of-domain protocol number.
    pub fn timed(text: &str) -> Result<Self, fsl_package_base::number::NumberError> {
        let (numerator, denominator) = text.split_once('/').unwrap_or((text, "1"));
        let value = ExactRational::from_decimals(numerator, denominator)?;
        Ok(Self::Exact(value))
    }
}

impl std::fmt::Display for MonitorStamp {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Tick(tick) => write!(formatter, "{tick}"),
            Self::Exact(value) if value.denominator() == 1 => {
                write!(formatter, "{}", value.numerator())
            }
            Self::Exact(value) => {
                write!(formatter, "{}/{}", value.numerator(), value.denominator())
            }
        }
    }
}

fn exact_cmp(left: ExactRational, right: ExactRational) -> std::cmp::Ordering {
    (i128::from(left.numerator()) * i128::from(right.denominator()))
        .cmp(&(i128::from(right.numerator()) * i128::from(left.denominator())))
}

/// One observation (FR-643 Inputs).
#[derive(Clone, Debug)]
pub struct MonitorObservation<'a> {
    /// The position.
    pub position: MonitorPosition<'a>,
    /// The stamp the kind requires, if it takes one.
    pub stamp: Option<MonitorStamp>,
    /// The order key, where the kind allows one.
    pub order_key: Option<TimestampedOrderKey>,
    /// FR-641 atom absences at this observation's zero-based trace index.
    pub missing: &'a [TimestampedMissingValuation],
}

/// One clause's status after a step.
#[derive(Clone, Debug)]
pub enum ClauseStatus {
    /// The result is final and never changes.
    Settled(MonitorRecord, MonitorSettlement),
    /// The result may still change with later observations.
    Pending(MonitorRecord),
}

impl ClauseStatus {
    /// The record of the status.
    pub fn record(&self) -> &MonitorRecord {
        match self {
            Self::Settled(record, _) | Self::Pending(record) => record,
        }
    }

    /// Whether the result is final.
    pub fn is_settled(&self) -> bool {
        matches!(self, Self::Settled(..))
    }

    /// How the clause settled, for a settled status.
    pub fn settlement(&self) -> Option<&MonitorSettlement> {
        match self {
            Self::Settled(_, settlement) => Some(settlement),
            Self::Pending(_) => None,
        }
    }
}

/// What one step reports.
#[derive(Clone, Debug)]
pub struct MonitorStep {
    /// Each clause's name and status, in `clauses` order. A clause has one
    /// status for each of the later breaches the step found of it (FR-643
    /// "Later breaches"), one after the other.
    pub statuses: Vec<(String, ClauseStatus)>,
    /// The names of the clauses whose status changed at this step. The first
    /// step names every clause, since each has its first status then.
    pub changed: Vec<String>,
}

/// A session's checkpoint, bytes in the closed JSON form
/// `filament.monitor-state/5`, or a compatible `/4` checkpoint read for resume.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonitorState(Vec<u8>);

impl MonitorState {
    /// The state document's bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// A state read from `bytes`; [`MonitorSession::resume`] checks it.
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }
}

struct Slot<'a> {
    record: MonitorRecord,
    /// How the clause settled, once it has.
    settlement: Option<MonitorSettlement>,
    /// The carried evaluation of a clause that is not settled, or that is
    /// read for its later breaches; dropped once neither is so.
    state: Option<ClauseState<'a>>,
    /// The statuses of the later breaches the current call found, which its
    /// step hands out.
    later: Vec<(MonitorRecord, MonitorSettlement)>,
    counts: MonitorClauseCounts,
    /// The state at the call that decided a settled clause, which the
    /// checkpoint writes so a resumed session reports the same `B(s)`.
    decided_state: Option<Vec<u8>>,
    /// Progress facts continue after the clause's report has frozen.
    progress: Option<ClauseProgress>,
    /// The setting whose limit ended the clause, if one did.
    limited: Option<&'static str>,
    announced: bool,
    /// FR-643 "Usage": the work the session charged the clause.
    usage: MonitorUsage,
}

/// The breaches published for one temporal clause.
#[derive(Clone, Copy, Debug, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct MonitorClauseCounts {
    /// The number of definite breaches.
    pub breaches: u64,
    /// Whether no resource limit has stopped tracking breaches.
    pub breaches_complete: bool,
}

impl MonitorClauseCounts {
    fn record(&mut self, record: &MonitorRecord, settlement: &MonitorSettlement) {
        if settlement.trigger == SettleTrigger::Limit {
            self.breaches_complete = false;
        } else if record.category == filament_semantic_value::catalog::Category::Violation {
            self.breaches = self.breaches.saturating_add(1);
        }
    }
}

/// Counts carried across a temporal monitor session and resume.
pub struct MonitorCounts {
    /// Accepted observations.
    pub checked: u64,
    /// Refusals recorded by the ingress and observations with missing data.
    pub gaps: u64,
    /// One count per selected clause, in selection order.
    pub clauses: Vec<MonitorClauseCounts>,
}

impl MonitorCounts {
    /// The number of definite breaches across the selected clauses.
    pub fn violations(&self) -> u64 {
        self.clauses
            .iter()
            .fold(0, |total, clause| total.saturating_add(clause.breaches))
    }

    /// Add a breach newly decided by the terminal reading.
    pub fn record_finish(&mut self, clause: usize, status: &ClauseStatus) {
        if let ClauseStatus::Settled(record, settlement) = status {
            if let Some(counts) = self.clauses.get_mut(clause) {
                counts.record(record, settlement);
            }
        }
    }
}

/// The members one call changes in a slot, as they were before it, kept
/// until the call commits (FR-643: a refused or cancelled call leaves the
/// session unchanged).
struct Prior<'a> {
    /// The original record is moved here only if this call replaces it.
    record: Option<MonitorRecord>,
    settlement: Option<MonitorSettlement>,
    limited: Option<&'static str>,
    usage: MonitorUsage,
    /// The mark of an unsettled clause's state before the call.
    mark: Option<ClauseMark>,
    /// The state of a clause the call settled, which it would drop.
    dropped: Option<ClauseState<'a>>,
    progress: Option<ClauseProgressMark>,
}

fn replace_record(current: &mut MonitorRecord, prior: &mut Prior<'_>, record: MonitorRecord) {
    if prior.record.is_some() {
        *current = record;
    } else {
        prior.record = Some(std::mem::replace(current, record));
    }
}

/// FR-643's stepping monitor.
pub struct MonitorSession<'a> {
    package: &'a CheckedPackage,
    request: MonitorOpen<'a>,
    limits: MonitorLimits,
    authentication: Option<Arc<PackageAuthentication>>,
    samples: bool,
    ledger: Option<ProgressLedger>,
    /// The number of positions seen.
    seen: u64,
    gaps: u64,
    /// The newest accepted stamp.
    newest: Option<u64>,
    timed_newest: Option<ExactRational>,
    through: Option<ExactRational>,
    assertion: Option<ProgressAssertion>,
    slots: Vec<Slot<'a>>,
    /// The accepted `step` and `assert_*` calls so far; a refused or cancelled
    /// call does not count (FR-643 "MonitorSettlement").
    calls: u64,
}

/// The retained-state limit `state` is over, as its setting and value.
fn over_limit(limits: &MonitorLimits, state: &ClauseState<'_>) -> Option<(&'static str, u64)> {
    if state.retained() > limits.retained_positions {
        Some((RETAINED_POSITIONS_SETTING, limits.retained_positions))
    } else {
        None
    }
}

/// The stop an `incomplete` report settles its clause on. A deadline or cancel
/// stop is an interruption: it settles nothing, and the call that met it leaves
/// the session unchanged.
fn settling_stop(report: &ClauseRunReport) -> Result<bool, Failure> {
    let ClauseDisposition::Temporal(TemporalVerdict::Incomplete(stop)) = &report.disposition else {
        return Ok(false);
    };
    match stop.cause {
        StopCause::Deadline => Err(StageFailure::Cancelled(CancelCause::Deadline)),
        StopCause::Cancelled => Err(StageFailure::Cancelled(CancelCause::Requested)),
        StopCause::ValueLimit
        | StopCause::StorageLimit
        | StopCause::SearchLimit
        | StopCause::LiveFrames
        | StopCause::InputLimit => Ok(true),
    }
}

fn observation(member: &'static str, cause: &'static str) -> Failure {
    StageFailure::Refused(MonitorRefusal::Observation { member, cause })
}

fn cancelled(cancel: &Cancel) -> Result<(), Failure> {
    match cancel.cause() {
        Some(cause) => Err(StageFailure::Cancelled(cause)),
        None => Ok(()),
    }
}

fn copy_position<'p>(
    position: &AdmittedPosition<'p>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<AdmittedPosition<'p>, Stop> {
    let value = match &position.value {
        AdmittedValue::Sample(value) => AdmittedValue::Sample(value.checked_copy(bounds, storage)?),
        AdmittedValue::Snapshot(bytes) => AdmittedValue::Snapshot(bytes),
    };
    Ok(AdmittedPosition {
        reference: position.reference.clone(),
        stamp: position.stamp,
        order_key: position.order_key.clone(),
        value,
        absent: position.absent.clone(),
    })
}

fn limit_report(setting: &'static str, value: u64) -> ClauseRunReport {
    let verdict = TemporalVerdict::ProgressLimitReached(ProgressLimitReached {
        limit: NODE_COUNT_LIMIT,
        value,
        setting,
    });
    ClauseRunReport {
        binding: None,
        basis: verdict.basis(),
        disposition: ClauseDisposition::Temporal(verdict),
        ..pending_report()
    }
}

/// The cap carried by the retained-position limit report in a checkpoint.
#[implements("FR-643-AC-28")]
fn retained_limit_value(checkpoint: &Json) -> Option<u64> {
    let members = checkpoint.as_object()?;
    if members.len() != 3
        || checkpoint["limit"].as_str() != Some(NODE_COUNT_LIMIT)
        || checkpoint["setting"].as_str() != Some(RETAINED_POSITIONS_SETTING)
    {
        return None;
    }
    checkpoint["value"].as_u64()
}

/// The `limited` mark of a clause whose call reached a bound or was
/// interrupted (FR-643 "Usage"); its report carries the stop record itself.
const STOP_LIMIT: &str = "stop";

/// The `incomplete` report of a clause whose call stopped with `stop`.
fn stop_report(stop: Box<StopRecord>) -> ClauseRunReport {
    let verdict = TemporalVerdict::Incomplete(stop);
    ClauseRunReport {
        binding: None,
        basis: verdict.basis(),
        disposition: ClauseDisposition::Temporal(verdict),
        ..pending_report()
    }
}

/// The checkpoint form of a stop: its cause, setting, bound and needed
/// amount. Location, call stack, position and the build-specific step count
/// are diagnostics of the run that stopped and are not checkpointed.
fn stop_json(stop: &StopRecord) -> Json {
    let needed = stop.needed.map(|needed| match needed.amount {
        Needed::Exact(amount) => {
            json!({"kind": "exact", "amount": amount, "unit": needed.unit.as_str()})
        }
        Needed::AtLeast(amount) => {
            json!({"kind": "at-least", "amount": amount, "unit": needed.unit.as_str()})
        }
        Needed::Unrepresentable => json!({"kind": "unrepresentable", "unit": needed.unit.as_str()}),
    });
    json!({
        "cause": stop.cause.as_str(),
        "setting": stop.setting,
        "bound": stop.bound,
        "needed": needed,
    })
}

/// The settings a stop can name, as the static spelling the record holds.
fn stop_setting(name: &str) -> Option<&'static str> {
    if let Some(setting) = Setting::from_name(name) {
        return Some(setting.name());
    }
    let candidates = LimitKind::ALL.into_iter().map(limit_setting).chain([
        LIVE_FRAMES_SETTING,
        DEADLINE_SETTING,
        fsl_replay_spine::route::STORAGE_SETTINGS.builder,
        fsl_replay_spine::route::STORAGE_SETTINGS.pending,
    ]);
    candidates.into_iter().find(|candidate| *candidate == name)
}

/// The stop [`stop_json`] wrote.
fn stop_of(value: &Json) -> Option<Box<StopRecord>> {
    const UNITS: [StopUnit; 9] = [
        StopUnit::Bits,
        StopUnit::Digits,
        StopUnit::Places,
        StopUnit::Bytes,
        StopUnit::Scalars,
        StopUnit::Edges,
        StopUnit::Occurrences,
        StopUnit::Frames,
        StopUnit::Count,
    ];
    let cause = StopCause::from_code(value["cause"].as_str()?)?;
    let setting = match &value["setting"] {
        Json::Null => None,
        name => Some(stop_setting(name.as_str()?)?),
    };
    let bound = match &value["bound"] {
        Json::Null => None,
        bound => Some(bound.as_u64()?),
    };
    let needed = match &value["needed"] {
        Json::Null => None,
        needed => {
            let unit = UNITS
                .into_iter()
                .find(|unit| Some(unit.as_str()) == needed["unit"].as_str())?;
            let amount = match needed["kind"].as_str()? {
                "exact" => Needed::Exact(needed["amount"].as_u64()?),
                "at-least" => Needed::AtLeast(needed["amount"].as_u64()?),
                "unrepresentable" => Needed::Unrepresentable,
                _ => return None,
            };
            Some(StopNeeded { amount, unit })
        }
    };
    Some(Box::new(StopRecord {
        cause,
        setting,
        bound,
        needed,
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    }))
}

/// The reading `report` is, as a settlement records it (FR-643 "MonitorSettlement"):
/// the finite-window basis when the report has one, else the report's own;
/// `horizon` is the seen horizon; the position is the failing activation of a
/// violation, else the first position of the decision support.
#[implements("FR-643-AC-7", "FR-643-AC-10")]
fn reading_of(report: &ClauseRunReport, horizon: u64) -> DecidingReading {
    let basis = report
        .finite_window
        .as_ref()
        .map_or(report.basis, |window| window.basis());
    let position = match &report.disposition {
        ClauseDisposition::Temporal(
            TemporalVerdict::Violated { at } | TemporalVerdict::Undefined { at, .. },
        ) => Some(*at),
        ClauseDisposition::Temporal(TemporalVerdict::SharedWindowUndefined(window)) => {
            window.undefined_position()
        }
        _ => report
            .finite_window
            .as_ref()
            .and_then(|window| match window {
                fsl_replay::spine::FiniteWindowReportView::Owned(window) => {
                    window.support.iter().map(|support| support.position).min()
                }
                fsl_replay::spine::FiniteWindowReportView::Shared(window) => window
                    .evaluation
                    .support_positions()
                    .map(|(position, _)| position)
                    .min(),
            }),
    };
    DecidingReading {
        basis,
        horizon: MonitorStamp::Tick(horizon),
        position,
        through: None,
    }
}

#[implements("FR-643-AC-4")]
fn reading_json(reading: &DecidingReading) -> Json {
    let horizon = match &reading.horizon {
        MonitorStamp::Tick(tick) => json!(tick),
        MonitorStamp::Exact(_) => json!(reading.horizon.to_string()),
    };
    let mut value = json!({
        "basis": reading.basis.as_str(),
        "horizon": horizon,
        "position": reading.position,
    });
    if let Some(through) = reading.through {
        value["through"] = json!(MonitorStamp::Exact(through).to_string());
    }
    value
}

#[implements("FR-643-AC-4")]
fn reading_from(value: &Json, kind: MonitorTraceKind) -> Result<DecidingReading, Failure> {
    let basis = serde_json::from_value(value["basis"].clone()).map_err(|_| state_mismatch())?;
    let horizon = match kind {
        MonitorTraceKind::Timed => {
            MonitorStamp::timed(value["horizon"].as_str().ok_or_else(state_mismatch)?)
                .map_err(|_| state_mismatch())?
        }
        MonitorTraceKind::Finite | MonitorTraceKind::Progressed | MonitorTraceKind::Timestamped => {
            if value.get("through").is_some() {
                return Err(state_mismatch());
            }
            MonitorStamp::Tick(value["horizon"].as_u64().ok_or_else(state_mismatch)?)
        }
    };
    Ok(DecidingReading {
        basis,
        horizon,
        position: match &value["position"] {
            Json::Null => None,
            position => Some(position.as_u64().ok_or_else(state_mismatch)?),
        },
        through: value
            .get("through")
            .map(|value| {
                match MonitorStamp::timed(value.as_str().ok_or_else(state_mismatch)?)
                    .map_err(|_| state_mismatch())?
                {
                    MonitorStamp::Exact(value) => Ok(value),
                    MonitorStamp::Tick(_) => Err(state_mismatch()),
                }
            })
            .transpose()?,
    })
}

fn state_mismatch() -> Failure {
    let fields = BTreeMap::from([
        ("reason", "monitor-state-mismatch".to_owned()),
        ("stage", "admit".to_owned()),
    ]);
    StageFailure::Refused(MonitorRefusal::State {
        failure: Box::new(refused(Code::InvalidRuntimeInput, "invalid-value", fields)),
    })
}

fn state_fault(what: &'static str) -> Failure {
    StageFailure::Fault(InternalFault::new("monitor", what))
}

/// The failure of a kernel `stop` of the route: a cancellation as itself, an
/// allocator failure as the native allocation it is, and any other stop as
/// its portable record. A semantic refusal is no stop and breaks the
/// admission's own contract.
fn stopped(context: &fsl_eval::context::EvalContext<'_>, stop: Stop) -> Failure {
    if let Stop::Cancelled { cause } = stop {
        return StageFailure::Cancelled(cause);
    }
    match context.portable_stop(stop, None) {
        Ok(record) => StageFailure::Refused(MonitorRefusal::Stopped(*record)),
        Err(NotAStop(Stop::Physical(PhysicalStop::Allocation { requested_bytes }))) => {
            StageFailure::Refused(MonitorRefusal::NativeConstruction(
                NativeConstructionFailure::Allocation {
                    requested: requested_bytes,
                    location: None,
                },
            ))
        }
        Err(_) => state_fault("a-stop-of-the-route-is-portable"),
    }
}

/// A carried clause state's refusal as the session's failure.
fn clause_failure(
    refusal: ClauseRefusal,
    context: &mut fsl_eval::context::EvalContext<'_>,
) -> Failure {
    match refusal {
        ClauseRefusal::PopulationRefused { position, refusal } => {
            let Ok(position) = usize::try_from(position) else {
                return state_fault("population-refusal-position-fits");
            };
            let bounds = context.bounds();
            let spelling = fsl_foundation::diagnostic::Spelling::new(bounds, context.pending());
            let record = match fsl_foundation::diagnostic::kernel_refusal_record(
                &refusal, None, &spelling,
            ) {
                Ok(Some(record)) => record,
                Ok(None) => return state_fault("population-refusal-has-a-catalog-record"),
                Err(stop) => return stopped(context, stop),
            };
            let mut fields = record.fields().clone();
            fields.insert("position", position.to_string());
            StageFailure::Refused(MonitorRefusal::Admission {
                position,
                failure: Box::new(refused(
                    Code::CardinalityOutOfBound,
                    record.code().cause(),
                    fields,
                )),
            })
        }
        ClauseRefusal::NativeConstruction(outcome) => {
            StageFailure::Refused(MonitorRefusal::NativeConstruction(outcome))
        }
        ClauseRefusal::Cancelled(cause) => StageFailure::Cancelled(cause),
        ClauseRefusal::Stopped(stop) => StageFailure::Refused(MonitorRefusal::Stopped(stop)),
        ClauseRefusal::Encoding(EncodingRefusal::Limit(limit)) => StageFailure::Limit(limit),
        ClauseRefusal::Encoding(EncodingRefusal::Allocation { requested }) => {
            StageFailure::Refused(MonitorRefusal::NativeConstruction(
                NativeConstructionFailure::Allocation {
                    requested,
                    location: None,
                },
            ))
        }
        ClauseRefusal::Encoding(EncodingRefusal::NoEncoding(_)) => {
            state_fault("a-letter-has-an-encoding")
        }
        ClauseRefusal::Contradiction(refusal) => {
            StageFailure::Refused(MonitorRefusal::Contradiction(refusal))
        }
        ClauseRefusal::ClockBinding { clause } => {
            StageFailure::Refused(MonitorRefusal::ClauseRefused {
                clause,
                failure: Box::new(refused(
                    Code::InvalidRuntimeInput,
                    "invalid-value",
                    BTreeMap::from([("member", "binding".to_owned())]),
                )),
            })
        }
        ClauseRefusal::StateMismatch => state_mismatch(),
        ClauseRefusal::Fault(fault) => StageFailure::Fault(fault),
    }
}

/// Compare only the native writer's public disposition and basis, including its witness payload.
fn same_disposition(before: &ClauseRunReport, after: &ClauseRunReport) -> Result<bool, Failure> {
    // A settled report is shared between calls; its evidence was compared
    // when it changed and does not need to be serialized on each observation.
    if std::ptr::eq(before, after) {
        return Ok(true);
    }
    fsl_replay::same_clause_run_disposition(before, after, None)
        .map_err(|_| state_fault("clause-disposition-has-its-wire-form"))
}

impl<'a> MonitorSession<'a> {
    /// The number of observations accepted by this session.
    ///
    /// This count includes observations accepted before a checkpoint, so a
    /// resumed session can continue assigning positions in the original
    /// trace.
    pub fn observations_seen(&self) -> u64 {
        self.seen
    }

    /// FR-643: open a session over `request`'s clauses.
    ///
    /// # Errors
    ///
    /// A refusal for an unknown clause, a clause whose subject does not fit
    /// the others, a kind its profile does not read (FR-645
    /// `trace-kind-mismatch`), or a missing binding or selection.
    #[implements("FR-643-AC-10", "FR-643-AC-15")]
    pub fn open(
        package: &'a CheckedPackage,
        request: MonitorOpen<'a>,
        limits: &MonitorLimits,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Self, Failure> {
        cancelled(cancel)?;
        if request.clauses.is_empty() {
            return Err(observation("clauses", "invalid-value"));
        }
        if request.kind.carries_progress() && request.binding.is_none() {
            return Err(observation("binding", "missing-member"));
        }
        if request.ledger.is_some() && !request.kind.carries_progress() {
            return Err(observation("ledger", "invalid-value"));
        }
        let mut samples = None;
        let mut observed_root = false;
        for clause in &request.clauses {
            cancelled(cancel)?;
            let Some(node) = Self::node_in(package, &clause.name) else {
                return Err(StageFailure::Refused(MonitorRefusal::UnknownClause {
                    name: clause.name.clone(),
                }));
            };
            let model = matches!(node.clause().over().1, ValueType::Reference(_));
            observed_root |= fsl_eval::temporal::observed_root_atom(node.clause()).is_some();
            let fits = if model {
                clause.over.is_some()
            } else {
                clause.over.is_none()
            };
            if !fits {
                let cause = if model {
                    "wrong-role-mapping"
                } else {
                    "invalid-value"
                };
                return Err(StageFailure::Refused(MonitorRefusal::ClauseRefused {
                    clause: clause.name.clone(),
                    failure: Box::new(refused(Code::InvalidRuntimeInput, cause, BTreeMap::new())),
                }));
            }
            if *samples.get_or_insert(!model) != !model {
                return Err(observation("clauses", "invalid-value"));
            }
        }
        let first = request.clauses[0].name.clone();
        // The observed-position root needs its configured clock even when its
        // finite trace carries no separate clock assertion.
        let authentication = if observed_root
            || request.kind.carries_progress()
            || request.kind == MonitorTraceKind::Timed
        {
            Some(Arc::new(
                authenticate_emission(
                    package,
                    request.temporal_selections,
                    request.packages,
                    &limits.spine,
                    cancel,
                )
                .map_err(|failure| Runs::emission_failure(&request.clauses, failure, &first))?,
            ))
        } else {
            None
        };
        let mut session = Self {
            package,
            samples: samples.unwrap_or(false),
            ledger: request.ledger.clone(),
            request,
            limits: *limits,
            authentication,
            seen: 0,
            gaps: 0,
            newest: None,
            timed_newest: None,
            through: None,
            assertion: None,
            slots: Vec::new(),
            calls: 0,
        };
        session.check_kind(context)?;
        session.slots = session.fresh_slots(cancel, context)?;
        cancelled(cancel)?;
        Ok(session)
    }

    fn node_in(package: &'a CheckedPackage, name: &str) -> Option<&'a CheckedTemporalClauseNode> {
        package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == name)
    }

    fn node(&self, name: &str) -> Result<&'a CheckedTemporalClauseNode, Failure> {
        Self::node_in(self.package, name).ok_or_else(|| state_fault("session-clause-is-declared"))
    }

    #[implements("FR-643-AC-10")]
    fn timed_refusal(
        &self,
        reason: &'static str,
        message: String,
        position: Option<u64>,
    ) -> Failure {
        let graph = self.package.checker_record();
        let locus = Self::node_in(self.package, &self.request.clauses[0].name)
            .and_then(|node| {
                graph
                    .checked()
                    .occurrences()
                    .resolve(&node.identity().clone(), node.claim())
            })
            .and_then(|location| graph.region(location));
        StageFailure::Refused(MonitorRefusal::Trace(Box::new(
            fsl_replay::spine::TraceRefusal {
                stage: fsl_replay::spine::ClauseRunStage::Admit,
                reason,
                profile: TemporalProfile::Timed.identity(),
                expected: Vec::new(),
                supplied: None,
                position,
                message,
                locus,
            },
        )))
    }

    #[implements("FR-643-AC-10")]
    fn timed_stamp(&self, stamp: Option<&MonitorStamp>) -> Result<Option<ExactRational>, Failure> {
        if self.request.kind != MonitorTraceKind::Timed {
            return Ok(None);
        }
        let stamp = match stamp {
            Some(MonitorStamp::Exact(stamp)) if stamp.numerator() >= 0 => *stamp,
            None => return Err(observation("stamp", "missing-member")),
            Some(_) => return Err(observation("stamp", "invalid-value")),
        };
        // A through record closes its stamp: a later observation must be
        // strictly above it, while an earlier observation's stamp may repeat.
        if let Some(through) = self
            .through
            .filter(|through| exact_cmp(stamp, *through).is_le())
        {
            return Err(self.timed_refusal(
                "timed-stamps-decrease",
                format!(
                    "stamp {} at position {} is not above the through {} that closed the stamps up to it",
                    MonitorStamp::Exact(stamp),
                    self.seen,
                    MonitorStamp::Exact(through)
                ),
                Some(self.seen),
            ));
        }
        if let Some(previous) = self
            .timed_newest
            .filter(|last| exact_cmp(stamp, *last).is_lt())
        {
            return Err(self.timed_refusal(
                "timed-stamps-decrease",
                format!(
                    "stamp {} at position {} is below the stamp {} before it",
                    MonitorStamp::Exact(stamp),
                    self.seen,
                    MonitorStamp::Exact(previous)
                ),
                Some(self.seen),
            ));
        }
        Ok(Some(stamp))
    }

    /// FR-645: refuse a clause whose profile does not read the kind, before
    /// any observation.
    fn check_kind(&self, context: &mut fsl_eval::context::EvalContext<'_>) -> Result<(), Failure> {
        let probe = self.probe_trace();
        for clause in &self.request.clauses {
            let checked = authenticate_package_trace(
                self.package,
                &clause.name,
                &probe,
                self.authentication
                    .as_deref()
                    .map(PackageAuthentication::temporal),
                context,
            );
            if let Err(disposition) = checked {
                return Err(request_failure(&clause.name, &disposition)
                    .unwrap_or_else(|| state_fault("trace-authentication-refuses-at-admit")));
            }
        }
        Ok(())
    }

    /// An empty trace of the session's kind.
    #[implements("FR-643-AC-10")]
    fn probe_trace(&self) -> TraceInput {
        let progress = ProgressAssertion {
            watermark: 0,
            completeness: ProgressCompleteness::Incomplete,
            scope: ProgressClosure::Open,
            execution: ProgressClosure::Open,
        };
        match (self.request.kind, self.request.binding.clone()) {
            (MonitorTraceKind::Timed, binding) => TraceInput::Timed {
                prefix: Vec::new(),
                repeat: Vec::new(),
                period: None,
                through: None,
                binding: binding.map(Box::new),
            },
            (MonitorTraceKind::Progressed, Some(binding)) => TraceInput::Progressed {
                trace: Vec::new(),
                progress,
                lower_boundary: self.request.lower_boundary,
                binding,
            },
            (MonitorTraceKind::Timestamped, binding) => TraceInput::Timestamped {
                observations: Vec::<TimestampedObservation>::new(),
                progress,
                window: Box::new(TimestampedWindow {
                    binding,
                    authoritative_origin: matches!(
                        self.request.lower_boundary,
                        ProgressLowerBoundary::AuthoritativeOrigin
                    ),
                    cover: self.request.cover,
                    missing_valuations: Vec::new(),
                    late: Default::default(),
                }),
            },
            _ => TraceInput::Finite(Vec::new()),
        }
    }

    /// The opening request of `clause`'s carried state (FR-820).
    #[implements("FR-255-AC-62")]
    fn clause_open(&self, clause: &MonitorClause) -> ClauseOpen<'a> {
        ClauseOpen {
            kind: self.request.kind.clause_kind(),
            lower_boundary: self.request.lower_boundary,
            binding: self.request.binding.clone(),
            cover: self.request.cover,
            ledger: self.request.ledger.clone(),
            sources: self.request.sources,
            authentication: self.authentication.clone(),
            packages: self.request.packages,
            over: clause.over.clone(),
            limits: self.limits.clause,
        }
    }

    fn fresh_slots(
        &self,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Vec<Slot<'a>>, Failure> {
        self.request
            .clauses
            .iter()
            .map(|clause| {
                cancelled(cancel)?;
                let node = self.node(&clause.name)?;
                let mut state =
                    ClauseState::open(self.package, node, &self.clause_open(clause), context)
                        .map_err(|refusal| clause_failure(refusal, context))?;
                state.track_breaches();
                state.limit_identities(self.limits.retained_identities);
                let observed_root = self.request.kind == MonitorTraceKind::Progressed
                    && fsl_eval::temporal::observed_root_atom(node.clause()).is_some();
                let progress = observed_root.then(|| state.progress_tracker());
                Ok(Slot {
                    record: record_of(
                        self.package,
                        self.request.sources,
                        &clause.name,
                        pending_report(),
                    )?,
                    settlement: None,
                    state: Some(state),
                    decided_state: None,
                    progress,
                    limited: None,
                    later: Vec::new(),
                    counts: MonitorClauseCounts {
                        breaches: 0,
                        breaches_complete: true,
                    },
                    announced: false,
                    usage: MonitorUsage::default(),
                })
            })
            .collect()
    }

    /// The position an observation names, checked against the kind and the
    /// retained watermark.
    #[implements("FR-643-AC-10")]
    fn admit_observation<'o>(
        &self,
        observation_in: &MonitorObservation<'o>,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AdmittedPosition<'o>, Failure> {
        let kind = self.request.kind;
        for missing in observation_in.missing {
            if kind != MonitorTraceKind::Timestamped || missing.position != self.seen {
                return Err(observation("missing", "invalid-value"));
            }
            let atom = usize::try_from(missing.atom)
                .map_err(|_| observation("missing", "invalid-value"))?;
            for clause in &self.request.clauses {
                if !matches!(
                    self.node(&clause.name)?
                        .clause()
                        .formula()
                        .nodes()
                        .get(atom),
                    Some(FormulaNode::Holds | FormulaNode::Aggregate)
                ) {
                    return Err(observation("missing", "invalid-value"));
                }
            }
        }
        let stamp = match (&observation_in.stamp, kind) {
            (Some(MonitorStamp::Exact(_)), MonitorTraceKind::Timed) => self.seen,
            (Some(MonitorStamp::Tick(tick)), MonitorTraceKind::Timestamped) => *tick,
            (None, MonitorTraceKind::Timestamped) => {
                return Err(observation("stamp", "missing-member"))
            }
            (Some(MonitorStamp::Exact(_)), MonitorTraceKind::Timestamped) => {
                return Err(observation("stamp", "wrong-value-kind"))
            }
            (None, _) => self.seen,
            (Some(_), _) => return Err(observation("stamp", "unknown-member")),
        };
        if observation_in.order_key.is_some() && kind != MonitorTraceKind::Timestamped {
            return Err(observation("order_key", "unknown-member"));
        }
        let clock = || {
            self.request
                .binding
                .as_ref()
                .map(|binding| binding.clock_name.to_string())
                .unwrap_or_default()
        };
        for assertion in self.retained() {
            if assertion.scope == ProgressClosure::Closed {
                return Err(StageFailure::Refused(MonitorRefusal::Contradiction(
                    Box::new(ProgressRefusal::from(ProgressContradiction {
                        dimension: ContradictedDimension::Closure,
                        clock: clock(),
                        retained: ProgressValue::DecisionScope(ProgressClosure::Closed),
                        asserted: ProgressValue::DecisionScope(ProgressClosure::Open),
                    })),
                )));
            }
            if stamp <= assertion.watermark {
                if let Some(ledger) = &self.ledger {
                    let identity = match observation_in.position {
                        MonitorPosition::Snapshot(bytes) => {
                            document_reference(bytes).map(|document| {
                                fsl_replay_spine::spine::trace_input::document_identity(&document)
                            })
                        }
                        MonitorPosition::Sample(_) => None,
                    };
                    let order = observation_in
                        .order_key
                        .as_ref()
                        .map(|key| (key.authority.as_str(), key.key));
                    let fingerprint = std::cell::OnceCell::new();
                    for (binding, entry) in ledger.entries() {
                        let Some(boundary) = entry.expired_position(stamp, |retained, key| {
                            if order != key.map(|key| (key.authority.as_str(), key.key)) {
                                return false;
                            }
                            match observation_in.position {
                                MonitorPosition::Snapshot(_) => {
                                    identity.as_ref() == Some(&retained.identity)
                                }
                                MonitorPosition::Sample(text) => {
                                    let supplied = fingerprint.get_or_init(|| {
                                        let absent = observation_in
                                            .missing
                                            .iter()
                                            .map(|entry| entry.atom)
                                            .collect::<Vec<_>>();
                                        fsl_replay_clause::spine::clause::sample_fingerprint_with(
                                            text, &absent,
                                        )
                                        .ok()
                                    });
                                    supplied.as_ref().is_some_and(|fingerprint| {
                                        retained.fingerprint.as_ref() == Some(fingerprint)
                                    })
                                }
                            }
                        }) else {
                            continue;
                        };
                        let identity = identity.unwrap_or_else(|| match observation_in.position {
                            MonitorPosition::Snapshot(_) => "observation".to_owned(),
                            MonitorPosition::Sample(_) => "record sample".to_owned(),
                        });
                        return Err(StageFailure::Refused(MonitorRefusal::Contradiction(
                            Box::new(ProgressRefusal::from(ProgressContradiction {
                                dimension: ContradictedDimension::Completeness,
                                clock: binding.clock.clone(),
                                retained: ProgressValue::MonitorBoundary {
                                    package: binding.package.clone(),
                                    occurrence: binding.occurrence,
                                    profile: binding.profile.clone(),
                                    first_position: boundary.first_position,
                                },
                                asserted: ProgressValue::Position(Box::new(ObservedPosition {
                                    identity,
                                    stamp,
                                    fingerprint: None,
                                })),
                            })),
                        )));
                    }
                }
                return Err(StageFailure::Refused(MonitorRefusal::Contradiction(
                    Box::new(ProgressRefusal::from(ProgressContradiction {
                        dimension: ContradictedDimension::Watermark,
                        clock: clock(),
                        retained: ProgressValue::Watermark(assertion.watermark),
                        asserted: ProgressValue::Watermark(stamp),
                    })),
                )));
            }
        }
        let (reference, value) = match (observation_in.position, self.samples) {
            (MonitorPosition::Sample(text), true) => {
                let reference = fsl_replay::spine::sample_position(text);
                let record = self
                    .request
                    .clauses
                    .first()
                    .and_then(|clause| Self::node_in(self.package, &clause.name))
                    .and_then(|node| match &node.clause().over().1 {
                        ValueType::Composite(record) => Some(record.clone()),
                        _ => None,
                    })
                    .ok_or_else(|| state_fault("sample-clause-has-a-record-subject"))?;
                let bounds = context.bounds();
                let admitted = admit_record_sample(
                    self.package.checked().scope().types(),
                    &record,
                    text.as_bytes(),
                    bounds,
                    context.builder(),
                );
                let sample: Value = match admitted {
                    Ok(sample) => sample,
                    Err(RecordFailure::Record(mut record)) => {
                        record.fields.insert("position", self.seen.to_string());
                        return Err(StageFailure::Refused(MonitorRefusal::Admission {
                            position: usize::try_from(self.seen).unwrap_or(usize::MAX),
                            failure: Box::new(AdmissionFailure::Refused(Box::new(record))),
                        }));
                    }
                    Err(RecordFailure::Stopped(stop)) => {
                        return Err(stopped(context, stop));
                    }
                };
                (reference, AdmittedValue::Sample(sample))
            }
            (MonitorPosition::Snapshot(bytes), false) => {
                let reference = document_reference(bytes)
                    .ok_or_else(|| observation("position", "missing-member"))?;
                if std::str::from_utf8(bytes).is_err() {
                    return Err(observation("position", "invalid-value"));
                }
                (reference, AdmittedValue::Snapshot(bytes))
            }
            _ => return Err(observation("position", "wrong-value-kind")),
        };
        Ok(AdmittedPosition {
            reference,
            stamp,
            order_key: observation_in.order_key.clone(),
            value,
            absent: observation_in
                .missing
                .iter()
                .map(|entry| entry.atom)
                .collect(),
        })
    }

    /// FR-643: take one observation.
    ///
    /// A refused, cancelled or failed step leaves the session as it was.
    ///
    /// # Errors
    ///
    /// A refusal of the observation (order, form, admission) or of a clause.
    #[implements("FR-643-AC-10", "FR-643-AC-4", "FR-643-AC-15")]
    pub fn step(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<MonitorStep, Failure> {
        self.step_with_checkpoint(observation, cancel, context, &|| {})
    }

    /// Record a refused input whose diagnostic the streaming ingress publishes.
    pub fn note_refused_record(&mut self) {
        self.gaps = self.gaps.saturating_add(1);
    }

    /// Take a snapshot of counts over the admitted prefix.
    pub fn counts(&self) -> MonitorCounts {
        MonitorCounts {
            checked: self.seen,
            gaps: self.gaps,
            clauses: self.slots.iter().map(|slot| slot.counts).collect(),
        }
    }

    /// Take an observation, sampling the caller's clock before committing it.
    pub fn step_with_checkpoint(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        checkpoint: &dyn Fn(),
    ) -> Result<MonitorStep, Failure> {
        self.step_with_slot_reservation(observation, cancel, context, checkpoint, &mut |_, _| {})
    }

    /// Test-support entry point for a deterministic later-slot allocation refusal.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    #[implements("FR-643-AC-29")]
    pub fn step_with_test_slot_allocation_failure(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        failed_slot: usize,
    ) -> Result<MonitorStep, Failure> {
        self.step_with_slot_reservation(observation, cancel, context, &|| {}, &mut |slot, mark| {
            if slot == failed_slot {
                mark.fail_snapshot_environment_reservation();
            }
        })
    }

    /// Test-support failure at a later clause's phase-two tape reservation.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    #[implements("FR-643-AC-29")]
    pub fn step_with_test_later_slot_tape_allocation_failure(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        failed_slot: usize,
    ) -> Result<MonitorStep, Failure> {
        self.step_with_slot_reservation(observation, cancel, context, &|| {}, &mut |slot, mark| {
            if slot == failed_slot {
                mark.fail_tape_append_reservation();
            }
        })
    }

    /// Test-support failure of a timestamped carried-progress reservation.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    #[implements("FR-643-AC-29")]
    pub fn step_with_test_timestamped_progress_allocation_failure(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        failed_slot: usize,
    ) -> Result<MonitorStep, Failure> {
        self.step_with_slot_reservation(observation, cancel, context, &|| {}, &mut |slot, mark| {
            if slot == failed_slot {
                mark.fail_timestamped_progress_reservation();
            }
        })
    }

    #[implements("FR-643-AC-29")]
    fn step_with_slot_reservation<F>(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        checkpoint: &dyn Fn(),
        reserve_slot: &mut F,
    ) -> Result<MonitorStep, Failure>
    where
        F: FnMut(usize, &mut ClauseMark),
    {
        cancelled(cancel)?;
        let timed_stamp = self.timed_stamp(observation.stamp.as_ref())?;
        let position = self.admit_observation(&observation, context)?;
        let bounds = context.bounds();
        let mut positions: Vec<Option<AdmittedPosition<'_>>> = (0..self.slots.len())
            .map(|_| copy_position(&position, bounds, context.pending()).map(Some))
            .collect::<Result<_, _>>()
            .map_err(|stop| stopped(context, stop))?;
        let stamp = position.stamp;
        let seen = self.seen.saturating_add(1);
        let previous = self.timed_newest;
        let previous_through = self.through;
        if timed_stamp.is_some() {
            self.timed_newest = timed_stamp;
            self.through = None;
        }
        let advanced = self.advance_with_slot_reservation(
            seen,
            self.assertion,
            false,
            Some(&position),
            cancel,
            context,
            checkpoint,
            reserve_slot,
            |index, state, mark, _, context| {
                let Some(position) = positions.get_mut(index).and_then(Option::take) else {
                    return Err(ClauseRefusal::Fault(InternalFault::new(
                        "monitor",
                        "position-copy-exists",
                    )));
                };
                match timed_stamp {
                    Some(stamp) => state.advance_timed_marked(position, stamp, context, mark),
                    None => state.advance_marked(position, context, mark),
                }
            },
        );
        let (priors, ledger) = match advanced {
            Ok(advanced) => advanced,
            Err(failure) => {
                self.timed_newest = previous;
                self.through = previous_through;
                return Err(failure);
            }
        };
        let previous_newest = self.newest;
        let previous_seen = self.seen;
        self.seen = seen;
        self.newest = Some(self.newest.map_or(stamp, |newest| newest.max(stamp)));
        let step = match self.commit(priors, ledger) {
            Ok(step) => step,
            Err(failure) => {
                self.seen = previous_seen;
                self.newest = previous_newest;
                self.timed_newest = previous;
                self.through = previous_through;
                return Err(failure);
            }
        };
        if !observation.missing.is_empty() {
            self.gaps = self.gaps.saturating_add(1);
        }
        Ok(step)
    }

    /// Take a timed completeness boundary without adding an observation.
    ///
    /// # Errors
    ///
    /// A non-timed kind, a regressing boundary, or a cancelled call.
    #[implements("FR-643-AC-10", "FR-643-AC-4", "FR-643-AC-15")]
    pub fn assert_through(
        &mut self,
        through: ExactRational,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<MonitorStep, Failure> {
        self.assert_through_with_checkpoint(through, cancel, context, &|| {})
    }

    /// Assert a timed boundary, sampling the caller's clock before commit.
    pub fn assert_through_with_checkpoint(
        &mut self,
        through: ExactRational,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        checkpoint: &dyn Fn(),
    ) -> Result<MonitorStep, Failure> {
        cancelled(cancel)?;
        if self.request.kind != MonitorTraceKind::Timed {
            return Err(observation("through", "invalid-request"));
        }
        if through.numerator() < 0 {
            return Err(observation("through", "invalid-value"));
        }
        if let Some(last) = self
            .timed_newest
            .filter(|last| exact_cmp(through, *last).is_lt())
        {
            return Err(self.timed_refusal(
                "timed-through-before-last-stamp",
                format!(
                    "through {} is below the last stamp {}",
                    MonitorStamp::Exact(through),
                    MonitorStamp::Exact(last)
                ),
                None,
            ));
        }
        if let Some(previous) = self
            .through
            .filter(|previous| exact_cmp(through, *previous).is_lt())
        {
            return Err(self.timed_refusal(
                "timed-stamps-decrease",
                format!(
                    "stamp {} at position {} is below the stamp {} before it",
                    MonitorStamp::Exact(through),
                    self.seen,
                    MonitorStamp::Exact(previous)
                ),
                Some(self.seen),
            ));
        }
        let previous = self.through;
        self.through = Some(through);
        match self.advance(
            self.seen,
            None,
            false,
            None,
            cancel,
            context,
            checkpoint,
            |_, state, _, _, context| state.assert_through(through, context),
        ) {
            Ok((priors, ledger)) => match self.commit(priors, ledger) {
                Ok(step) => Ok(step),
                Err(failure) => {
                    self.through = previous;
                    Err(failure)
                }
            },
            Err(failure) => {
                self.through = previous;
                Err(failure)
            }
        }
    }

    /// FR-643: take a progress assertion.
    ///
    /// # Errors
    ///
    /// A refusal for a kind that carries no progress, or the contradiction
    /// FR-502 finds; the session is unchanged.
    #[implements("FR-643-AC-15")]
    pub fn assert_progress(
        &mut self,
        progress: ProgressAssertion,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<MonitorStep, Failure> {
        self.assert_progress_with_checkpoint(progress, cancel, context, &|| {})
    }

    /// Assert progress, sampling the caller's clock before commit.
    pub fn assert_progress_with_checkpoint(
        &mut self,
        progress: ProgressAssertion,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        checkpoint: &dyn Fn(),
    ) -> Result<MonitorStep, Failure> {
        cancelled(cancel)?;
        if !self.request.kind.carries_progress() {
            return Err(observation("progress", "unknown-member"));
        }
        if let Some(contradiction) = self.regression(progress) {
            return Err(StageFailure::Refused(MonitorRefusal::Contradiction(
                Box::new(ProgressRefusal::from(contradiction)),
            )));
        }
        let previous_assertion = self.assertion;
        let (priors, ledger) = self.advance(
            self.seen,
            Some(progress),
            true,
            None,
            cancel,
            context,
            checkpoint,
            |_, state, mark, _, context| state.assert_progress_marked(&progress, context, mark),
        )?;
        self.assertion = Some(progress);
        match self.commit(priors, ledger) {
            Ok(step) => Ok(step),
            Err(failure) => {
                self.assertion = previous_assertion;
                Err(failure)
            }
        }
    }

    /// Advance every unsettled clause's state by `call`, settling each clause
    /// its profile decides or a limit ends. Each slot is advanced in place and
    /// its prior members kept until the call commits: a refused or cancelled
    /// call puts every slot back, so the session is unchanged, and no slot is
    /// copied whole.
    fn advance<F>(
        &mut self,
        seen: u64,
        assertion: Option<ProgressAssertion>,
        retain_ledger: bool,
        position: Option<&AdmittedPosition<'_>>,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        checkpoint: &dyn Fn(),
        call: F,
    ) -> Result<(Vec<Prior<'a>>, Option<ProgressLedger>), Failure>
    where
        F: FnMut(
            usize,
            &mut ClauseState<'a>,
            &mut ClauseMark,
            &Cancel,
            &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<fsl_replay::spine::Advance, ClauseRefusal>,
    {
        self.advance_with_slot_reservation(
            seen,
            assertion,
            retain_ledger,
            position,
            cancel,
            context,
            checkpoint,
            &mut |_, _| {},
            call,
        )
    }

    #[implements("FR-643-AC-29")]
    fn advance_with_slot_reservation<F, R>(
        &mut self,
        seen: u64,
        assertion: Option<ProgressAssertion>,
        retain_ledger: bool,
        position: Option<&AdmittedPosition<'_>>,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        checkpoint: &dyn Fn(),
        reserve_slot: &mut R,
        mut call: F,
    ) -> Result<(Vec<Prior<'a>>, Option<ProgressLedger>), Failure>
    where
        F: FnMut(
            usize,
            &mut ClauseState<'a>,
            &mut ClauseMark,
            &Cancel,
            &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<fsl_replay::spine::Advance, ClauseRefusal>,
        R: FnMut(usize, &mut ClauseMark),
    {
        #[cfg(feature = "test-support")]
        begin_mark_prior_construction_profile();
        let mut priors = Vec::new();
        #[cfg(feature = "test-support")]
        with_mark_prior_allocations(|| priors.reserve_exact(self.slots.len()));
        #[cfg(not(feature = "test-support"))]
        priors.reserve_exact(self.slots.len());
        let mut ledger = self.ledger.clone();
        let advanced = self
            .advance_slots(
                (seen, assertion, retain_ledger),
                cancel,
                context,
                &mut call,
                position,
                &mut priors,
                &mut ledger,
                reserve_slot,
            )
            .and_then(|_| {
                checkpoint();
                cancelled(cancel)
            });
        #[cfg(feature = "test-support")]
        finish_mark_prior_construction_profile();
        match advanced {
            Ok(()) => Ok((priors, ledger)),
            Err(failure) => {
                self.rollback(priors);
                Err(failure)
            }
        }
    }

    /// Put back the members each slot had before the call `priors` records.
    #[implements("FR-643-AC-29")]
    fn rollback(&mut self, priors: Vec<Prior<'a>>) {
        for (slot, prior) in self.slots.iter_mut().zip(priors) {
            if let Some(record) = prior.record {
                slot.record = record;
            }
            slot.settlement = prior.settlement;
            slot.limited = prior.limited;
            slot.usage = prior.usage;
            slot.later.clear();
            match (prior.progress, slot.progress.as_mut()) {
                (Some(mark), Some(progress)) => progress.restore(mark),
                (Some(_), None) => unreachable!("a marked progress tracker remains in its slot"),
                (None, _) => slot.progress = None,
            }
            if let Some(state) = prior.dropped {
                slot.state = Some(state);
            }
            if let Some(mark) = prior.mark {
                if slot.settlement.is_none() {
                    slot.decided_state = None;
                }
                if let Some(state) = slot.state.as_mut() {
                    state.restore(mark);
                }
            }
        }
    }

    /// [`Self::advance`]'s pass over the slots, recording each slot's prior
    /// members in `priors` before it changes the slot.
    #[implements("FR-643-AC-10", "FR-643-AC-11", "FR-350-AC-35", "FR-643-AC-29")]
    #[implements("FR-255-AC-62", "FR-643-AC-16")]
    fn advance_slots<F, R>(
        &mut self,
        (seen, assertion, retain_ledger): (u64, Option<ProgressAssertion>, bool),
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        call: &mut F,
        position: Option<&AdmittedPosition<'_>>,
        priors: &mut Vec<Prior<'a>>,
        ledger: &mut Option<ProgressLedger>,
        reserve_slot: &mut R,
    ) -> Result<(), Failure>
    where
        F: FnMut(
            usize,
            &mut ClauseState<'a>,
            &mut ClauseMark,
            &Cancel,
            &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<fsl_replay::spine::Advance, ClauseRefusal>,
        R: FnMut(usize, &mut ClauseMark),
    {
        let step = self
            .calls
            .checked_add(1)
            .ok_or_else(|| state_fault("counted-calls-fit-in-u64"))?;
        let last = seen.saturating_sub(1);
        let closed_event_positions = retain_ledger
            && self.request.kind == MonitorTraceKind::Progressed
            && matches!(assertion, Some(ProgressAssertion {
                scope: ProgressClosure::Closed,
                execution: ProgressClosure::Closed,
                completeness: ProgressCompleteness::Complete { through },
                ..
            }) if through >= last);
        // Prepare every state-owned snapshot payload and row reservation
        // before any clause state advances. A later slot's refusal can then
        // roll back the transaction without following an earlier clause's
        // semantic mutation with an unprepared snapshot allocation.
        for index in 0..self.slots.len() {
            cancelled(cancel)?;
            let slot = &mut self.slots[index];
            let mut mark_result = None;
            #[cfg(feature = "test-support")]
            with_mark_prior_allocations(|| {
                mark_result = Some(
                    slot.state
                        .as_ref()
                        .map(|state| match position {
                            Some(position) => state.mark_for_observation(position.stamp, context),
                            None => state.mark(context),
                        })
                        .transpose()
                        .map_err(|refusal| clause_failure(refusal, context)),
                );
            });
            #[cfg(not(feature = "test-support"))]
            {
                mark_result = Some(
                    slot.state
                        .as_ref()
                        .map(|state| match position {
                            Some(position) => state.mark_for_observation(position.stamp, context),
                            None => state.mark(context),
                        })
                        .transpose()
                        .map_err(|refusal| clause_failure(refusal, context)),
                );
            }
            let mark = mark_result.expect("mark construction was measured or executed")?;
            #[cfg(feature = "test-support")]
            with_mark_prior_allocations(|| {
                priors.push(Prior {
                    record: None,
                    settlement: slot.settlement.clone(),
                    limited: slot.limited,
                    usage: slot.usage.clone(),
                    mark,
                    dropped: None,
                    progress: slot.progress.as_ref().map(ClauseProgress::mark),
                });
            });
            #[cfg(not(feature = "test-support"))]
            priors.push(Prior {
                record: None,
                settlement: slot.settlement.clone(),
                limited: slot.limited,
                usage: slot.usage.clone(),
                mark,
                dropped: None,
                progress: slot.progress.as_ref().map(ClauseProgress::mark),
            });
            if let Some(mark) = priors.last_mut().and_then(|prior| prior.mark.as_mut()) {
                reserve_slot(index, mark);
                if let (Some(state), Some(position)) = (slot.state.as_mut(), position) {
                    state
                        .preflight_snapshot_marked(position, context, mark)
                        .map_err(|refusal| clause_failure(refusal, context))?;
                }
            }
        }
        for index in 0..self.slots.len() {
            cancelled(cancel)?;
            let name = self.request.clauses[index].name.as_str();
            let clause = self.node(name)?.clause();
            let profile = clause.profile();
            let closed_event_clause = closed_event_positions
                && profile == TemporalProfile::EventPositionFalseExtension
                && matches!(clause.activation(), Activation::Each { .. });
            let observed_root = self.request.kind == MonitorTraceKind::Progressed
                && fsl_eval::temporal::observed_root_atom(clause).is_some();
            let slot = &mut self.slots[index];
            let reading_ledger = ledger.clone();
            if let Some(progress) = slot.progress.as_mut() {
                let progress_mark = priors
                    .get_mut(index)
                    .and_then(|prior| prior.progress.as_mut())
                    .ok_or_else(|| state_fault("progress-tracker-has-transaction-mark"))?;
                if let Some(position) = position {
                    let capacity = self.limits.clause.covered_positions;
                    if progress.retained() >= capacity {
                        return Err(StageFailure::Limit(LimitExceeded::new(
                            Setting::ProgressCoveredPositions,
                            capacity,
                            u128::from(progress.retained()) + 1,
                        )));
                    }
                    if observed_root {
                        progress
                            .observe_record_position(position, progress_mark)
                            .map_err(|refusal| clause_failure(refusal, context))?;
                    } else {
                        progress
                            .observe(position, progress_mark)
                            .map_err(|refusal| clause_failure(refusal, context))?;
                    }
                }
                if let Some(assertion) = assertion.filter(|_| retain_ledger) {
                    let source = self
                        .request
                        .sources
                        .first()
                        .ok_or_else(|| state_fault("progress-has-package-source"))?;
                    let node = Self::node_in(self.package, name)
                        .ok_or_else(|| state_fault("progress-has-clause"))?;
                    let binding = LedgerBinding {
                        package: source.identity().identity.clone(),
                        clause: node.identity().clone(),
                        occurrence: node.claim().ordinal(),
                        clock: node.clause().clock().to_owned(),
                        profile: node.clause().profile().identity().to_owned(),
                    };
                    let fresh = ProgressLedger::new();
                    let updated = progress
                        .admit(
                            ledger.as_ref().unwrap_or(&fresh),
                            &binding,
                            assertion,
                            (
                                self.limits.retained_identities,
                                self.limits.clause.covered_positions,
                            ),
                            progress_mark,
                        )
                        .map_err(|disposition| match &*disposition {
                            ClauseDisposition::ProgressContradiction(_) => {
                                StageFailure::Refused(MonitorRefusal::Contradiction(
                                    (*disposition)
                                        .into_progress_refusal()
                                        .expect("matched progress refusal disposition"),
                                ))
                            }
                            ClauseDisposition::Temporal(TemporalVerdict::ProgressLimitReached(
                                limit,
                            )) => StageFailure::Limit(LimitExceeded::new(
                                Setting::ProgressCoveredPositions,
                                limit.value,
                                u128::from(limit.value) + 1,
                            )),
                            ClauseDisposition::TemporalRefusal(
                                fsl_replay::spine::TemporalTraceRefusal::NativeConstruction(
                                    NativeConstructionFailure::KernelStop(stop),
                                ),
                            ) => StageFailure::Stopped(stop.clone()),
                            ClauseDisposition::TemporalRefusal(
                                fsl_replay::spine::TemporalTraceRefusal::NativeConstruction(
                                    outcome,
                                ),
                            ) => StageFailure::Refused(MonitorRefusal::NativeConstruction(
                                outcome.clone(),
                            )),
                            ClauseDisposition::EvaluateFault(_) => StageFailure::Fault(
                                (*disposition)
                                    .into_evaluation_fault()
                                    .expect("matched evaluation fault disposition"),
                            ),
                            _ => state_fault("progress-admission-has-typed-result"),
                        })?;
                    cancelled(cancel)?;
                    *ledger = Some(updated);
                }
            }
            let Some(state) = slot.state.as_mut() else {
                // FR-643 "Usage": a settled clause charges nothing more.
                slot.usage = slot.usage.idle();
                continue;
            };
            state.carry_ledger(if observed_root && retain_ledger {
                ledger.clone()
            } else {
                reading_ledger
            });
            let mark = priors
                .get_mut(index)
                .and_then(|prior| prior.mark.as_mut())
                .ok_or_else(|| state_fault("live-clause-has-transaction-mark"))?;
            let advanced = call(index, state, mark, cancel, context)
                .map_err(|refusal| clause_failure(refusal, context))?;
            let prepared_position_failure = mark.take_prepared_position_failure();
            let snapshot_failed = position.is_some()
                && prepared_position_failure
                    .as_ref()
                    .is_some_and(|(slot, _)| state.failed_admission_at_slot(*slot));
            slot.usage = slot.usage.charged(advanced.report.usage.clone());
            if seen == 0 {
                continue;
            }
            // An observation reports the current prefix but asserts no new
            // watermark. Only the caller's progress assertion is retained.
            if retain_ledger && slot.progress.is_none() {
                if let Some(updated) = &advanced.report.ledger {
                    *ledger = Some(updated.clone());
                }
            }
            // FR-350-AC-35: a listed snapshot the clause refuses to admit is
            // the trace position's own admission failure, as the whole-trace
            // run reports it, not a clause-level refusal.
            // The clause's own admit refusal (an `over` that names no object,
            // FR-330-AC-3) stays a clause refusal.
            if snapshot_failed
                && matches!(
                    &advanced.report.disposition,
                    ClauseDisposition::Admit(failure)
                        if !matches!(failure, AdmissionFailure::Fault(_))
                )
            {
                if let Some((_, failure)) = prepared_position_failure {
                    return Err(StageFailure::Refused(MonitorRefusal::Admission {
                        position: usize::try_from(
                            state
                                .failed_admission_position()
                                .unwrap_or_else(|| u64::try_from(last).unwrap_or(u64::MAX)),
                        )
                        .unwrap_or(usize::MAX),
                        failure,
                    }));
                }
            }
            let horizon = match (profile, self.request.kind, assertion) {
                (TemporalProfile::TimestampedEventFiniteWindow, _, Some(a)) => a.watermark,
                (
                    TemporalProfile::FixedSampleFalseExtension,
                    MonitorTraceKind::Progressed,
                    Some(a),
                ) => match a.completeness {
                    ProgressCompleteness::Complete { through } => {
                        a.watermark.min(through).max(last)
                    }
                    ProgressCompleteness::Incomplete => last,
                },
                _ => last,
            };
            let through = self.through.filter(|_| position.is_none());
            let timed_horizon = through.or(self.timed_newest);
            let breach_reading = |report: &ClauseRunReport| {
                let mut reading = reading_of(report, horizon);
                if let Some(horizon) = timed_horizon {
                    reading.horizon = MonitorStamp::Exact(horizon);
                    reading.through = through;
                }
                reading
            };
            let later = |report: &Arc<ClauseRunReport>| {
                let record =
                    record_of(self.package, self.request.sources, name, Arc::clone(report))?;
                let settlement = MonitorSettlement {
                    step,
                    trigger: SettleTrigger::Decided,
                    reading: Some(breach_reading(report)),
                };
                Ok::<_, Failure>((record, settlement))
            };
            if slot.settlement.is_some() {
                // FR-643 "Later breaches": the settled report stays, and each
                // breach the call found is a status of its own.
                slot.later = advanced
                    .breaches
                    .iter()
                    .map(later)
                    .collect::<Result<_, _>>()?;
                let limit = if settling_stop(&advanced.report)? {
                    Some(Arc::clone(&advanced.report))
                } else {
                    over_limit(&self.limits, state)
                        .map(|(setting, value)| Arc::new(limit_report(setting, value)))
                };
                let ended = limit.is_some() || advanced.finished;
                if let Some(report) = limit {
                    slot.later.push((
                        record_of(self.package, self.request.sources, name, report)?,
                        MonitorSettlement {
                            step,
                            trigger: SettleTrigger::Limit,
                            reading: None,
                        },
                    ));
                }
                if ended {
                    if let Some(prior) = priors.get_mut(index) {
                        prior.dropped = slot.state.take();
                    }
                }
                continue;
            }
            let record = record_of(
                self.package,
                self.request.sources,
                name,
                Arc::clone(&advanced.report),
            )?;
            replace_record(
                &mut slot.record,
                priors.get_mut(index).expect("slot prior was pushed"),
                record,
            );
            // Explicit closure can decide a whole clause from its closed B(k)
            // report. The carried evaluator also supplies open-scope decisions.
            let decided = if closed_event_clause
                && matches!(
                    advanced.report.disposition,
                    ClauseDisposition::Temporal(TemporalVerdict::Holds)
                )
                && advanced
                    .report
                    .finite_window
                    .as_ref()
                    .is_some_and(|window| {
                        window.basis() == fsl_replay::SettlementBasis::ClosedScope
                    }) {
                Some(&advanced.report)
            } else {
                advanced.decided.as_ref()
            };
            // Whether the settled clause is read on for its later breaches.
            let mut follows = false;
            let settled = if let Some(decided) = decided {
                slot.decided_state = Some(
                    state
                        .to_bytes(context)
                        .map_err(|refusal| clause_failure(refusal, context))?,
                );
                let mut reading = breach_reading(decided);
                let following = state
                    .follow_breaches(&advanced, context)
                    .map_err(|refusal| clause_failure(refusal, context))?;
                if let Some(breaches) = following {
                    reading.position = breaches.first;
                    slot.later = breaches
                        .reports
                        .iter()
                        .map(later)
                        .collect::<Result<_, _>>()?;
                    follows = !breaches.finished;
                }
                Some((SettleTrigger::Decided, Some(reading)))
            } else if settling_stop(&advanced.report)? {
                // FR-643 "Usage": a bound a call reached is deterministic,
                // so the clause settles `incomplete` on that stop.
                slot.limited = Some(STOP_LIMIT);
                Some((SettleTrigger::Limit, None))
            } else {
                // FR-643 "Retained state": a clause whose state would hold
                // more values than its limit settles
                // `incomplete`, and its state is dropped.
                match over_limit(&self.limits, state) {
                    Some((setting, value)) => {
                        let record = record_of(
                            self.package,
                            self.request.sources,
                            name,
                            limit_report(setting, value),
                        )?;
                        replace_record(
                            &mut slot.record,
                            priors.get_mut(index).expect("slot prior was pushed"),
                            record,
                        );
                        slot.limited = Some(setting);
                        Some((SettleTrigger::Limit, None))
                    }
                    None => None,
                }
            };
            if let Some((trigger, reading)) = settled {
                if self.request.kind.carries_progress() && slot.progress.is_none() {
                    let progress = state.progress_tracker();
                    let capacity = fsl_eval::temporal::DEFAULT_COVERED_POSITIONS;
                    if progress.retained() > capacity {
                        return Err(StageFailure::Limit(LimitExceeded::new(
                            Setting::ProgressCoveredPositions,
                            capacity,
                            u128::from(progress.retained()),
                        )));
                    }
                    slot.progress = Some(progress);
                }
                slot.settlement = Some(MonitorSettlement {
                    step,
                    trigger,
                    reading,
                });
                if !follows {
                    if let Some(prior) = priors.get_mut(index) {
                        prior.dropped = slot.state.take();
                    }
                }
            }
        }
        Ok(())
    }

    /// FR-502: what `next` retreats from in the assertion the session retains.
    fn regression(&self, next: ProgressAssertion) -> Option<ProgressContradiction> {
        self.retained()
            .into_iter()
            .find_map(|held| self.retreat(held, next))
    }

    /// The assertions the session retains for Order (FR-643): its own latest
    /// one and the ledger's entry for each selected clause's binding, which
    /// includes the opening ledger.
    fn retained(&self) -> Vec<ProgressAssertion> {
        let mut held: Vec<ProgressAssertion> = self.assertion.into_iter().collect();
        let (Some(ledger), Some(source)) = (&self.ledger, self.request.sources.first()) else {
            return held;
        };
        for clause in &self.request.clauses {
            let Some(node) = Self::node_in(self.package, &clause.name) else {
                continue;
            };
            let binding = LedgerBinding {
                package: source.identity().identity.clone(),
                clause: node.identity().clone(),
                occurrence: node.claim().ordinal(),
                clock: node.clause().clock().to_owned(),
                profile: node.clause().profile().identity().to_owned(),
            };
            if let Some(entry) = ledger.entry(&binding) {
                held.push(ProgressAssertion {
                    watermark: entry.watermark(),
                    completeness: entry.completeness(),
                    scope: entry.scope(),
                    execution: entry.execution(),
                });
            }
        }
        held
    }

    /// What `next` retreats from in `held`.
    fn retreat(
        &self,
        held: ProgressAssertion,
        next: ProgressAssertion,
    ) -> Option<ProgressContradiction> {
        let clock = self
            .request
            .binding
            .as_ref()
            .map(|binding| binding.clock_name.to_string())
            .unwrap_or_default();
        let contradiction = |dimension, retained, asserted| {
            Some(ProgressContradiction {
                dimension,
                clock,
                retained,
                asserted,
            })
        };
        if next.watermark < held.watermark {
            return contradiction(
                ContradictedDimension::Watermark,
                ProgressValue::Watermark(held.watermark),
                ProgressValue::Watermark(next.watermark),
            );
        }
        // FR-861: the owner's history-free revision check decides whether the
        // assertion retreats; the session holds no covered set, so it lists none.
        let (held_upper, held_state) = owner_reading(held.completeness);
        let (next_upper, next_state) = owner_reading(next.completeness);
        let retreats = filament_observation::authority::completeness::check_revision(
            held_upper,
            held_state,
            &NoHolding,
            next_upper.or(held_upper),
            next_state,
            &[],
        )
        .is_err();
        if retreats {
            return contradiction(
                ContradictedDimension::Completeness,
                ProgressValue::Completeness(held.completeness),
                ProgressValue::Completeness(next.completeness),
            );
        }
        if held.scope == ProgressClosure::Closed && next.scope == ProgressClosure::Open {
            return contradiction(
                ContradictedDimension::Closure,
                ProgressValue::DecisionScope(held.scope),
                ProgressValue::DecisionScope(next.scope),
            );
        }
        if held.execution == ProgressClosure::Closed && next.execution == ProgressClosure::Open {
            return contradiction(
                ContradictedDimension::Closure,
                ProgressValue::SurroundingExecution(held.execution),
                ProgressValue::SurroundingExecution(next.execution),
            );
        }
        None
    }

    #[implements("FR-643-AC-7", "FR-644-AC-7")]
    fn commit(
        &mut self,
        priors: Vec<Prior<'a>>,
        ledger: Option<ProgressLedger>,
    ) -> Result<MonitorStep, Failure> {
        let comparison = (|| {
            let mut changed = Vec::new();
            for (index, slot) in self.slots.iter().enumerate() {
                let before_record = priors
                    .get(index)
                    .and_then(|before| before.record.as_ref())
                    .unwrap_or(&slot.record);
                let same = match priors.get(index) {
                    Some(before)
                        if slot.announced
                            && slot.later.is_empty()
                            && before.settlement == slot.settlement =>
                    {
                        same_disposition(before_record.report(), slot.record.report())?
                    }
                    _ => false,
                };
                if !same {
                    changed.push(slot.record.clause.clone());
                }
            }
            Ok::<_, Failure>(changed)
        })();
        let changed = match comparison {
            Ok(changed) => changed,
            Err(failure) => {
                self.rollback(priors);
                return Err(failure);
            }
        };
        drop(priors);
        if ledger.is_some() {
            self.ledger = ledger;
        }
        self.calls += 1;
        let mut statuses = Vec::with_capacity(self.slots.len());
        for slot in &mut self.slots {
            if let Some(state) = &mut slot.state {
                state.evict_identities();
            }
            slot.announced = true;
            let clause = slot.record.clause.clone();
            let later = std::mem::take(&mut slot.later);
            // The settled status itself is new only in the call that settled
            // the clause; later breaches then follow it.
            let settled_now = slot
                .settlement
                .as_ref()
                .is_none_or(|settlement| settlement.step == self.calls);
            if let Some(settlement) = slot
                .settlement
                .as_ref()
                .filter(|settlement| settlement.step == self.calls)
            {
                slot.counts.record(&slot.record, settlement);
            }
            for (record, settlement) in &later {
                slot.counts.record(record, settlement);
            }
            if later.is_empty() || settled_now {
                statuses.push((clause.clone(), Self::status_of(slot)));
            }
            statuses.extend(later.into_iter().map(|(record, settlement)| {
                let record = record.with_usage(slot.usage.clone());
                (clause.clone(), ClauseStatus::Settled(record, settlement))
            }));
        }
        Ok(MonitorStep { statuses, changed })
    }

    fn status_of(slot: &Slot<'_>) -> ClauseStatus {
        match &slot.settlement {
            Some(settlement) => ClauseStatus::Settled(
                slot.record.clone().with_usage(slot.usage.clone()),
                settlement.clone(),
            ),
            None => ClauseStatus::Pending(slot.record.clone().with_usage(slot.usage.clone())),
        }
    }

    /// FR-643: end the session and return FR-283's outcome over the trace.
    ///
    /// It adds no closure: a finite trace has one reading per profile and a
    /// progress-carrying trace is closed as its latest assertion says.
    ///
    /// # Errors
    ///
    /// A cancelled call.
    #[implements("FR-643-AC-15")]
    pub fn finish(self, cancel: &Cancel) -> Result<crate::monitor::MonitorOutcome, Failure> {
        let (settlements, ledger) = self.prepare_finish(cancel)?;
        Ok(crate::monitor::MonitorOutcome {
            records: self.slots.into_iter().map(|slot| slot.record).collect(),
            settlements,
            ledger,
        })
    }

    /// Finish a streaming route or report its previously admitted prefix if
    /// the finish window is cancelled. Preserve the original slot records
    /// until the finish publication decision is made.
    #[implements("FR-644-AC-37", "FR-643-AC-15")]
    pub fn finish_or_cancelled(
        self,
        cancel: &Cancel,
    ) -> Result<
        (
            crate::monitor::MonitorOutcome,
            Option<filament_exact::CancelCause>,
        ),
        Failure,
    > {
        self.finish_or_cancelled_with_checkpoint(cancel, &|| {})
    }

    /// Sample the caller's clock before publishing the terminal monitor result.
    pub fn finish_or_cancelled_with_checkpoint(
        self,
        cancel: &Cancel,
        checkpoint: &dyn Fn(),
    ) -> Result<
        (
            crate::monitor::MonitorOutcome,
            Option<filament_exact::CancelCause>,
        ),
        Failure,
    > {
        let (settlements, ledger) = match self.prepare_finish(cancel) {
            Ok(finished) => finished,
            Err(StageFailure::Cancelled(cause)) => {
                return self.cancelled(cause).map(|result| (result, Some(cause)))
            }
            Err(failure) => return Err(failure),
        };
        checkpoint();
        if let Some(cause) = cancel.cause() {
            return self.cancelled(cause).map(|result| (result, Some(cause)));
        }
        Ok((
            crate::monitor::MonitorOutcome {
                records: self.slots.into_iter().map(|slot| slot.record).collect(),
                settlements,
                ledger,
            },
            None,
        ))
    }

    /// Finish the stream and return breach statuses decided only at its end,
    /// or the previously admitted prefix when finish is cancelled.
    ///
    /// # Errors
    /// A fault or resource stop of the final reading or report construction.
    #[implements("FR-643-AC-21", "FSpec-FR-114-AC-7")]
    pub fn finish_with_breaches(
        self,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        checkpoint: &dyn Fn(),
    ) -> Result<
        (
            crate::monitor::MonitorOutcome,
            Option<CancelCause>,
            MonitorStep,
        ),
        Failure,
    > {
        let mut step = MonitorStep {
            statuses: Vec::new(),
            changed: Vec::new(),
        };
        let reading = self.finish_statuses(cancel, context, &mut step);
        if let Some(cause) = cancel.cause() {
            step.statuses.clear();
            step.changed.clear();
            return self
                .cancelled(cause)
                .map(|outcome| (outcome, Some(cause), step));
        }
        reading?;
        let (outcome, stopped) = self.finish_or_cancelled_with_checkpoint(cancel, checkpoint)?;
        if stopped.is_some() {
            step.statuses.clear();
            step.changed.clear();
        }
        Ok((outcome, stopped, step))
    }

    fn finish_statuses(
        &self,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
        step: &mut MonitorStep,
    ) -> Result<(), Failure> {
        let settlement = MonitorSettlement {
            step: self.calls,
            trigger: SettleTrigger::Finish,
            reading: None,
        };
        for (slot, clause) in self.slots.iter().zip(&self.request.clauses) {
            cancelled(cancel)?;
            let Some(state) = &slot.state else {
                continue;
            };
            let reports = state
                .finish_breaches(context)
                .map_err(|refusal| clause_failure(refusal, context))?;
            if reports.is_empty() {
                if slot.settlement.is_none()
                    && slot.record.category == filament_semantic_value::catalog::Category::Violation
                {
                    step.changed.push(clause.name.clone());
                    step.statuses.push((
                        clause.name.clone(),
                        ClauseStatus::Settled(slot.record.clone(), settlement.clone()),
                    ));
                }
                continue;
            }
            step.changed.push(clause.name.clone());
            for report in reports {
                let record = record_of(self.package, self.request.sources, &clause.name, report)?;
                step.statuses.push((
                    clause.name.clone(),
                    ClauseStatus::Settled(record, settlement.clone()),
                ));
            }
        }
        Ok(())
    }

    fn prepare_finish(
        &self,
        cancel: &Cancel,
    ) -> Result<(Vec<MonitorSettlement>, Option<ProgressLedger>), Failure> {
        cancelled(cancel)?;
        let mut settlements = Vec::with_capacity(self.slots.len());
        for slot in &self.slots {
            cancelled(cancel)?;
            settlements.push(slot.settlement.clone().unwrap_or(MonitorSettlement {
                step: self.calls,
                trigger: SettleTrigger::Finish,
                reading: None,
            }));
        }
        let ledger = self
            .request
            .kind
            .carries_progress()
            .then(|| self.ledger.clone())
            .flatten();
        cancelled(cancel)?;
        Ok((settlements, ledger))
    }

    /// FR-853: end a session whose caller's handle tripped with `cause`,
    /// without `finish`. A clause settled before keeps its record and
    /// settlement; a clause still open is `incomplete` with basis `unsettled`,
    /// settled `cancelled` with `cause` at the number of counted calls.
    ///
    /// # Errors
    ///
    /// A fault building an open clause's record.
    pub fn cancelled(
        self,
        cause: filament_exact::CancelCause,
    ) -> Result<crate::monitor::MonitorOutcome, Failure> {
        let step = self.calls;
        let mut records = Vec::with_capacity(self.slots.len());
        let mut settlements = Vec::with_capacity(self.slots.len());
        for slot in self.slots {
            if let Some(settlement) = slot.settlement {
                records.push(slot.record);
                settlements.push(settlement);
                continue;
            }
            let verdict = TemporalVerdict::Cancelled(cause);
            let report = ClauseRunReport {
                binding: None,
                basis: verdict.basis(),
                disposition: ClauseDisposition::Temporal(verdict),
                ..pending_report()
            };
            records.push(record_of(
                self.package,
                self.request.sources,
                &slot.record.clause,
                report,
            )?);
            settlements.push(MonitorSettlement {
                step,
                trigger: SettleTrigger::Cancelled(cause),
                reading: None,
            });
        }
        let ledger = self
            .request
            .kind
            .carries_progress()
            .then(|| self.ledger.clone())
            .flatten();
        Ok(crate::monitor::MonitorOutcome {
            records,
            settlements,
            ledger,
        })
    }

    /// The package as its checkpoint form: each source's identity and each
    /// temporal clause's checked node identity in its closed text spelling.
    fn package_identity(
        &self,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Json, Failure> {
        let bounds = context.bounds();
        let sources: Vec<Json> = self
            .request
            .sources
            .iter()
            .map(|source| {
                let identity = source.identity();
                json!({"authority": identity.authority, "identity": identity.identity})
            })
            .collect();
        let mut clauses = Vec::new();
        for node in self.package.checked().temporal_clauses() {
            let spelling = match node_key_to_text(node.identity(), bounds, context.pending()) {
                Ok(text) => text,
                Err(stop) => return Err(stopped(context, stop)),
            };
            clauses.push(Json::String(spelling.as_str().to_owned()));
        }
        Ok(json!({"sources": sources, "clauses": clauses}))
    }

    /// The content the session reads, as its checkpoint form: a SHA-256
    /// digest of each source's text and of each domain package's canonical
    /// bytes, so an edit under unchanged names does not resume (ADR-013 §2).
    fn integrity_identity(&self) -> Result<Json, Failure> {
        let digest = |bytes: &[u8]| Json::String(format!("{:x}", Sha256::digest(bytes)));
        let sources: Vec<Json> = self
            .request
            .sources
            .iter()
            .map(|source| digest(source.text().as_bytes()))
            .collect();
        let mut domain_packages = serde_json::Map::new();
        for (identity, document) in self.request.packages.iter() {
            // The canonical form of an admitted document is bounded by the
            // bytes it was read from, escapes included.
            let limit = self
                .request
                .packages
                .source_bytes(identity)
                .unwrap_or(0)
                .saturating_mul(6)
                .saturating_add(64);
            let bytes = filament_canonical::to_vec(
                document.value(),
                filament_canonical::Limits::new(limit),
            )
            .map_err(|_| state_fault("domain-package-has-a-canonical-form"))?;
            domain_packages.insert(identity.clone(), digest(&bytes));
        }
        Ok(json!({"sources": sources, "domain_packages": domain_packages}))
    }

    /// The timestamp cover and the clock selections the session reads under.
    fn reading_identity(&self) -> Result<Json, Failure> {
        // An absent cover reads as the exact one.
        let cover = match self.request.cover.unwrap_or(TimestampedCover::Exact) {
            TimestampedCover::Exact => json!("exact"),
            TimestampedCover::Counter { uncertainty } => json!({"counter": uncertainty}),
            TimestampedCover::Bounded { uncertainty } => json!({"bounded": uncertainty}),
        };
        let selections = self
            .request
            .temporal_selections
            .iter()
            .map(|selection| {
                Ok(json!({
                    "source": serde_json::to_value(&selection.source)?,
                    "start": selection.declaration_span.start,
                    "end": selection.declaration_span.end,
                    "clock": serde_json::to_value(&selection.clock)?,
                    "definition": serde_json::to_value(&selection.definition)?,
                    "trace": selection.trace.as_deref(),
                }))
            })
            .collect::<Result<Vec<_>, serde_json::Error>>()
            .map_err(|_| state_fault("clock-selections-serialize"))?;
        Ok(json!({"cover": cover, "temporal_selections": selections}))
    }

    /// The trace binding as its checkpoint form.
    fn binding_identity(&self) -> Result<Json, Failure> {
        let Some(binding) = &self.request.binding else {
            return Ok(Json::Null);
        };
        let parameters = serde_json::to_value(&binding.parameters)
            .map_err(|_| state_fault("binding-parameters-serialize"))?;
        Ok(json!({
            "profile": binding.profile,
            "clock_name": binding.clock_name,
            "parameters": parameters,
        }))
    }

    fn boundary_identity(&self) -> &'static str {
        match self.request.lower_boundary {
            ProgressLowerBoundary::AuthoritativeOrigin => "authoritative_origin",
            ProgressLowerBoundary::HistoryCutoff => "history_cutoff",
        }
    }

    fn selections(&self) -> Json {
        Json::Array(
            self.request
                .clauses
                .iter()
                .map(|clause| {
                    json!({"name": clause.name, "over": clause.over.as_ref().map(|over|
                        json!({"population": over.population, "key": over.key}))})
                })
                .collect(),
        )
    }

    /// FR-643: the session's checkpoint: the request's identity, the counted
    /// calls, the progress and ledger, each settled clause's settlement with
    /// the state that decided it, and each unsettled clause's FR-820 state
    /// bytes, which hold the values it retains.
    ///
    /// # Errors
    ///
    /// An internal fault when the ledger, the binding or a state cannot be
    /// written; no state is returned that lacks any of them.
    #[implements("FR-643-AC-4", "FR-643-AC-28")]
    pub fn checkpoint(
        &self,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<MonitorState, Failure> {
        let bounds = context.bounds();
        let ledger = match &self.ledger {
            Some(ledger) => write_ledger(ledger, bounds, context.pending())
                .map_err(|stop| stopped(context, stop))?
                .map_err(|_| state_fault("ledger-has-its-wire-form"))?,
            None => Json::Null,
        };
        let text = |bytes: Vec<u8>| {
            String::from_utf8(bytes).map_err(|_| state_fault("clause-state-is-text"))
        };
        let clauses = self
            .slots
            .iter()
            .map(|slot| {
                let state = match &slot.state {
                    Some(state) => Some(text(state.to_bytes(context).map_err(|refusal| clause_failure(refusal, context))?)?),
                    None => None,
                };
                let decided = slot.decided_state.clone().map(text).transpose()?;
                Ok(json!({
                    "state": state,
                    "decided_state": decided,
                    "progress_state": slot.progress.as_ref()
                        .map(|progress| progress.to_bytes().map_err(|refusal| clause_failure(refusal, context)).and_then(text))
                        .transpose()?,
                    "settled_step": slot.settlement.as_ref().map(|s| s.step),
                    "trigger": slot.settlement.as_ref().map(|s| s.trigger.as_str()),
                    "reading": slot.settlement.as_ref()
                        .and_then(|s| s.reading.as_ref()).map(reading_json),
                    "limited": slot.limited,
                    "incomplete": match &slot.record.report().disposition {
                        ClauseDisposition::Temporal(TemporalVerdict::Incomplete(incomplete))
                            if slot.limited == Some(STOP_LIMIT) => stop_json(incomplete),
                        ClauseDisposition::Temporal(TemporalVerdict::ProgressLimitReached(limit))
                            if slot.limited == Some(RETAINED_POSITIONS_SETTING) => json!({
                                "limit": limit.limit,
                                "setting": limit.setting,
                                "value": limit.value,
                            }),
                        _ => Json::Null,
                    },
                    "announced": slot.announced,
                    "counts": slot.counts,
                }))
            })
            .collect::<Result<Vec<_>, Failure>>()?;
        let mut document = json!({
            "format": STATE_FORMAT,
            "package": self.package_identity(context)?,
            "integrity": self.integrity_identity()?,
            "reading": self.reading_identity()?,
            "selections": self.selections(),
            "kind": self.request.kind.name(),
            "binding": self.binding_identity()?,
            "lower_boundary": self.boundary_identity(),
            "seen": self.seen,
            "gaps": self.gaps,
            "newest": self.newest,
            "calls": self.calls,
            "assertion": self.assertion.map(assertion_json),
            "ledger": ledger,
            "clauses": clauses,
        });
        if self.request.kind == MonitorTraceKind::Timed {
            document["timed"] = serde_json::to_value(TimedCheckpoint {
                newest: self.timed_newest,
                through: self.through,
            })
            .map_err(|_| state_fault("timed-state-serializes"))?;
        }
        if self.request.kind.carries_progress() {
            let coverage: Vec<_> = self
                .ledger
                .iter()
                .flat_map(ProgressLedger::entries)
                .map(|(_, entry)| LedgerWindowCheckpoint {
                    order: entry.monitor_order().collect(),
                    boundary: entry.monitor_boundary(),
                })
                .collect();
            document["ledger_window"] = serde_json::to_value(coverage)
                .map_err(|_| state_fault("ledger-window-serializes"))?;
        }
        serde_json::to_vec(&document)
            .map(MonitorState)
            .map_err(|_| state_fault("state-serializes"))
    }

    /// FR-643: resume from `state` under the same package and request.
    ///
    /// # Errors
    ///
    /// `monitor-state-mismatch` for an invalid checkpoint, an earlier
    /// retained-position limit report without its original cap, or a state
    /// whose package, clause selections, kind or binding differ from
    /// `package` and `request`.
    #[ix_trace_rs::string_edge]
    #[implements("FR-643-AC-4", "FR-643-AC-15", "FR-643-AC-28")]
    pub fn resume(
        package: &'a CheckedPackage,
        state: &MonitorState,
        request: MonitorOpen<'a>,
        limits: &MonitorLimits,
        cancel: &Cancel,
        context: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Self, Failure> {
        let mut session = Self::open(package, request, limits, cancel, context)?;
        let bounds = context.bounds();
        let document: Json = serde_json::from_slice(&state.0).map_err(|_| state_mismatch())?;
        cancelled(cancel)?;
        let object = document.as_object().ok_or_else(state_mismatch)?;
        const MEMBERS: [&str; 15] = [
            "format",
            "package",
            "integrity",
            "reading",
            "selections",
            "kind",
            "binding",
            "lower_boundary",
            "seen",
            "gaps",
            "newest",
            "calls",
            "assertion",
            "ledger",
            "clauses",
        ];
        let timed = session.request.kind == MonitorTraceKind::Timed;
        let carries_progress = session.request.kind.carries_progress();
        let legacy = object.get("format").and_then(Json::as_str) == Some(LEGACY_STATE_FORMAT);
        if object.len() != MEMBERS.len() + usize::from(timed) + usize::from(carries_progress)
            || MEMBERS.iter().any(|member| !object.contains_key(*member))
            || timed != object.contains_key("timed")
            || carries_progress != object.contains_key("ledger_window")
            || (!legacy && object["format"] != STATE_FORMAT)
        {
            return Err(state_mismatch());
        }
        let same = object["package"] == session.package_identity(context)?
            && object["integrity"] == session.integrity_identity()?
            && object["reading"] == session.reading_identity()?
            && object["selections"] == session.selections()
            && object["kind"] == json!(session.request.kind.name())
            && object["binding"] == session.binding_identity()?
            && object["lower_boundary"] == json!(session.boundary_identity());
        if !same {
            return Err(state_mismatch());
        }
        session.seen = object["seen"].as_u64().ok_or_else(state_mismatch)?;
        session.gaps = object["gaps"].as_u64().ok_or_else(state_mismatch)?;
        if timed {
            let Object(timing): Object<TimedCheckpoint> =
                serde_json::from_value(object["timed"].clone()).map_err(|_| state_mismatch())?;
            session.timed_newest = timing.newest;
            session.through = timing.through;
            if (session.seen == 0) != session.timed_newest.is_none()
                || session
                    .timed_newest
                    .is_some_and(|stamp| stamp.numerator() < 0)
                || session.through.is_some_and(|through| {
                    through.numerator() < 0
                        || session
                            .timed_newest
                            .is_some_and(|stamp| exact_cmp(through, stamp).is_lt())
                })
            {
                return Err(state_mismatch());
            }
        }
        session.newest = match &object["newest"] {
            Json::Null => None,
            newest => Some(newest.as_u64().ok_or_else(state_mismatch)?),
        };
        session.calls = object["calls"].as_u64().ok_or_else(state_mismatch)?;
        if session.calls == u64::MAX
            || session.calls < session.seen
            || (session.request.kind == MonitorTraceKind::Finite && session.calls != session.seen)
        {
            return Err(state_mismatch());
        }
        session.assertion = match &object["assertion"] {
            Json::Null => None,
            value => Some(assertion_of(value).ok_or_else(state_mismatch)?),
        };
        if let ledger @ Json::Object(_) = &object["ledger"] {
            session.ledger = Some(
                read_ledger(
                    &serde_json::to_vec(ledger).map_err(|_| state_mismatch())?,
                    bounds,
                    context.pending(),
                )
                .map_err(|stop| stopped(context, stop))?
                .map_err(|_: fsl_replay::shared_wire::LocatedReason| state_mismatch())?,
            );
        }
        if carries_progress {
            let coverage: Vec<LedgerWindowCheckpoint> =
                serde_json::from_value(object["ledger_window"].clone())
                    .map_err(|_| state_mismatch())?;
            if coverage.len() != session.ledger.as_ref().map_or(0, ProgressLedger::len) {
                return Err(state_mismatch());
            }
            if let Some(ledger) = session.ledger.as_ref() {
                let entries = ledger
                    .entries()
                    .zip(coverage)
                    .map(|((binding, entry), window)| {
                        let opening_seen = session
                            .request
                            .ledger
                            .as_ref()
                            .and_then(|opening| opening.entry(binding))
                            .and_then(|entry| {
                                entry.monitor_positions().map(|(_, ordinal)| ordinal).max()
                            })
                            .map_or(0, |last| last.saturating_add(1));
                        let mut entry = entry
                            .clone()
                            .with_monitor_positions(
                                window.order,
                                window.boundary,
                                session.seen.max(opening_seen),
                            )
                            .ok_or_else(state_mismatch)?;
                        entry.limit_monitor_coverage(limits.retained_identities);
                        Ok::<_, Failure>((binding.clone(), entry))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                session.ledger = Some(ProgressLedger::from_entries(entries));
            }
        }
        let clauses = object["clauses"].as_array().ok_or_else(state_mismatch)?;
        if clauses.len() != session.request.clauses.len() {
            return Err(state_mismatch());
        }
        for (index, saved) in clauses.iter().enumerate() {
            cancelled(cancel)?;
            const SLOT_MEMBERS: &[&str] = &[
                "state",
                "decided_state",
                "progress_state",
                "settled_step",
                "trigger",
                "reading",
                "limited",
                "incomplete",
                "announced",
                "counts",
            ];
            let members = saved.as_object().ok_or_else(state_mismatch)?;
            if members.len() != SLOT_MEMBERS.len()
                || SLOT_MEMBERS
                    .iter()
                    .any(|member| !members.contains_key(*member))
            {
                return Err(state_mismatch());
            }
            let clause = session.request.clauses[index].clone();
            let node = session.node(&clause.name)?;
            let open = session.clause_open(&clause);
            let step = saved["settled_step"].as_u64();
            let trigger = saved["trigger"].as_str();
            if (trigger.is_none()
                && (!saved["trigger"].is_null() || !saved["settled_step"].is_null()))
                || (trigger.is_some() && step.is_none_or(|step| step == 0 || step > session.calls))
            {
                return Err(state_mismatch());
            }
            let slot = &mut session.slots[index];
            slot.announced = saved["announced"].as_bool().ok_or_else(state_mismatch)?;
            slot.counts =
                serde_json::from_value(saved["counts"].clone()).map_err(|_| state_mismatch())?;
            if trigger.is_none() && (slot.counts.breaches != 0 || !slot.counts.breaches_complete) {
                return Err(state_mismatch());
            }
            let progress_state = saved.get("progress_state").ok_or_else(state_mismatch)?;
            let observed_root = session.request.kind == MonitorTraceKind::Progressed
                && fsl_eval::temporal::observed_root_atom(node.clause()).is_some();
            let needs_progress = session.request.kind.carries_progress()
                && (observed_root || saved["trigger"].as_str().is_some());
            if needs_progress != progress_state.is_string()
                || (!needs_progress && !progress_state.is_null())
            {
                return Err(state_mismatch());
            }
            slot.progress = match progress_state {
                Json::Null => None,
                Json::String(bytes) => Some(
                    ClauseProgress::from_bytes(
                        bytes.as_bytes(),
                        session.request.kind.clause_kind(),
                        session.seen,
                        if observed_root {
                            session.limits.clause.covered_positions
                        } else {
                            fsl_eval::temporal::DEFAULT_COVERED_POSITIONS
                        },
                    )
                    .map_err(|refusal| clause_failure(refusal, context))?,
                ),
                _ => return Err(state_mismatch()),
            };
            let mut deciding_progress = None;
            match saved["trigger"].as_str() {
                None => {
                    let bytes = saved["state"].as_str().ok_or_else(state_mismatch)?;
                    let mut state =
                        ClauseState::from_bytes(package, node, &open, bytes.as_bytes(), context)
                            .map_err(|refusal| clause_failure(refusal, context))?;
                    if state.position_count() != session.seen
                        || timed
                            && state.timed_bounds() != Some((session.timed_newest, session.through))
                    {
                        return Err(state_mismatch());
                    }
                    state.limit_identities(session.limits.retained_identities);
                    state.evict_identities();
                    slot.record = record_of(
                        package,
                        session.request.sources,
                        &clause.name,
                        state.report(),
                    )?;
                    slot.state = Some(state);
                }
                Some("limit") if saved["limited"].as_str() == Some(STOP_LIMIT) => {
                    let incomplete = stop_of(&saved["incomplete"]).ok_or_else(state_mismatch)?;
                    slot.record = record_of(
                        package,
                        session.request.sources,
                        &clause.name,
                        stop_report(incomplete),
                    )?;
                    slot.limited = Some(STOP_LIMIT);
                    slot.state = None;
                    slot.settlement = Some(MonitorSettlement {
                        step: step.ok_or_else(state_mismatch)?,
                        trigger: SettleTrigger::Limit,
                        reading: None,
                    });
                }
                Some("limit")
                    if !legacy && saved["limited"].as_str() == Some(RETAINED_POSITIONS_SETTING) =>
                {
                    let value =
                        retained_limit_value(&saved["incomplete"]).ok_or_else(state_mismatch)?;
                    if !saved["state"].is_null()
                        || !saved["decided_state"].is_null()
                        || !saved["reading"].is_null()
                        || slot.counts.breaches != 0
                        || slot.counts.breaches_complete
                    {
                        return Err(state_mismatch());
                    }
                    slot.record = record_of(
                        package,
                        session.request.sources,
                        &clause.name,
                        limit_report(RETAINED_POSITIONS_SETTING, value),
                    )?;
                    slot.limited = Some(RETAINED_POSITIONS_SETTING);
                    slot.state = None;
                    slot.settlement = Some(MonitorSettlement {
                        step: step.ok_or_else(state_mismatch)?,
                        trigger: SettleTrigger::Limit,
                        reading: None,
                    });
                }
                Some("decided") => {
                    let bytes = saved["decided_state"].as_str().ok_or_else(state_mismatch)?;
                    let decided =
                        ClauseState::from_bytes(package, node, &open, bytes.as_bytes(), context)
                            .map_err(|refusal| clause_failure(refusal, context))?;
                    let reading = reading_from(&saved["reading"], session.request.kind)?;
                    if timed {
                        let (last, through) = decided.timed_bounds().ok_or_else(state_mismatch)?;
                        let horizon = through.or(last).ok_or_else(state_mismatch)?;
                        if decided.position_count() > session.seen
                            || reading.horizon != MonitorStamp::Exact(horizon)
                            || reading.through != through
                            || last.is_some_and(|last| {
                                session
                                    .timed_newest
                                    .is_none_or(|newest| exact_cmp(last, newest).is_gt())
                            })
                            || through.is_some_and(|through| match session.through {
                                Some(latest) => exact_cmp(through, latest).is_gt(),
                                None => session
                                    .timed_newest
                                    .is_none_or(|latest| exact_cmp(through, latest).is_ge()),
                            })
                        {
                            return Err(state_mismatch());
                        }
                    }
                    deciding_progress = Some(decided.progress_tracker());
                    slot.record = record_of(
                        package,
                        session.request.sources,
                        &clause.name,
                        decided.report(),
                    )?;
                    slot.decided_state = Some(bytes.as_bytes().to_vec());
                    slot.state = match &saved["state"] {
                        Json::Null => None,
                        Json::String(live) => {
                            let mut live = ClauseState::from_bytes(
                                package,
                                node,
                                &open,
                                live.as_bytes(),
                                context,
                            )
                            .map_err(|refusal| clause_failure(refusal, context))?;
                            if !live.follows_breaches()
                                || live.position_count() != session.seen
                                || timed
                                    && live.timed_bounds()
                                        != Some((session.timed_newest, session.through))
                            {
                                return Err(state_mismatch());
                            }
                            live.limit_identities(session.limits.retained_identities);
                            live.evict_identities();
                            live.resume_later_breaches();
                            Some(live)
                        }
                        _ => return Err(state_mismatch()),
                    };
                    slot.settlement = Some(MonitorSettlement {
                        step: step.ok_or_else(state_mismatch)?,
                        trigger: SettleTrigger::Decided,
                        reading: Some(reading),
                    });
                }
                Some(_) => return Err(state_mismatch()),
            }
            if slot.record.category == filament_semantic_value::catalog::Category::Violation
                && slot.settlement.is_some()
                && slot.counts.breaches == 0
            {
                return Err(state_mismatch());
            }
            if let Some(progress) = &slot.progress {
                let active_progress = if observed_root && deciding_progress.is_none() {
                    slot.state.as_ref().map(ClauseState::progress_tracker)
                } else {
                    None
                };
                let source = session.request.sources.first().ok_or_else(state_mismatch)?;
                let binding = LedgerBinding {
                    package: source.identity().identity.clone(),
                    clause: node.identity().clone(),
                    occurrence: node.claim().ordinal(),
                    clock: node.clause().clock().to_owned(),
                    profile: node.clause().profile().identity().to_owned(),
                };
                progress
                    .validate_checkpoint(
                        deciding_progress.as_ref().or(active_progress.as_ref()),
                        session.ledger.as_ref(),
                        session.request.ledger.as_ref(),
                        &binding,
                    )
                    .map_err(|refusal| clause_failure(refusal, context))?;
            }
        }
        cancelled(cancel)?;
        Ok(session)
    }
}

/// The owner's `(upper bound, state)` reading of one completeness assertion
/// (FR-944 "Completeness").
fn owner_reading(
    completeness: ProgressCompleteness,
) -> (
    Option<i128>,
    filament_observation::authority::completeness::State,
) {
    use filament_observation::authority::completeness::State;
    match completeness {
        ProgressCompleteness::Complete { through } => (Some(i128::from(through)), State::Complete),
        ProgressCompleteness::Incomplete => (None, State::Incomplete),
    }
}

/// A retained assessment that holds no member: the session keeps only the
/// assertion, so the owner's check reads the boundary and state alone.
struct NoHolding;

impl filament_observation::authority::completeness::RetainedHolding for NoHolding {
    type Key = str;

    fn held(
        &self,
        _key: &str,
    ) -> Option<filament_observation::authority::completeness::HeldFact<'_>> {
        None
    }
}
