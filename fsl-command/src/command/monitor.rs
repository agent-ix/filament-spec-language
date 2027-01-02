// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-644: the `native-monitor/1` request and the record stream it runs. The
//! command compiles the program once, opens FR-643's [`MonitorSession`] and
//! hands the caller one event per clause status change, then a summary.
//! Nothing here writes to the process streams.

use fsl_replay_base::limits::ValueLimitsExt;
use std::collections::BTreeMap;
use std::path::{Component, Path};

use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use fsl_analyze::analyze::document::{Negotiate, RegistryEntry, SettledRun};
use fsl_analyze::analyze::Engine;
use fsl_analyze::monitor::{MonitorClause, MonitorRefusal, MonitorSettlement, SettleTrigger};
use fsl_analyze::monitor_session::{
    ClauseStatus, MonitorObservation, MonitorOpen, MonitorPosition, MonitorSession, MonitorStamp,
    MonitorState, MonitorStep, MonitorTraceKind,
};
use fsl_analyze::provider::ProviderOptions;
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::source::Source;
use fsl_replay::shared_wire::LocatedReason;
use fsl_replay::spine::{
    read_cover, read_lower_boundary, read_progress_assertion, read_sample_text, OverObject,
    ProgressLowerBoundary, TimestampedMissingValuation, TimestampedOrderKey,
};
use fsl_replay_spine::spine::{read_ledger, read_trace_binding, write_ledger};
use ix_trace_rs::implements;
use serde_json::{json, Value};

mod protocol;

use super::analyze::deadline::{self, DeadlineCheckpoint, RouteDeadline};
use super::limits::{CommandLimits, MonitorPreparationLimits};
use super::settle::Settle;
use super::{
    check_sources, intake_with_limit, request_integer_division, request_with_overrides,
    require_native_header, wire, DependentLimit, FileCounts, NativeResult, RequestOverrides,
    RequestRouteEvidence, Result, RunCause, RunError, RunLimits, RunResult,
};

/// The format of one event.
pub const EVENT_FORMAT: &str = fsl_foundation::wire_format::WireFormat::MonitorEvent.as_str();
/// The format of the summary.
pub const SUMMARY_FORMAT: &str = fsl_foundation::wire_format::WireFormat::MonitorSummary.as_str();
/// The format of the batch result.
pub const RUN_FORMAT: &str = fsl_foundation::wire_format::WireFormat::MonitorRun.as_str();
/// FR-644's published draft 2020-12 schema for `filament.monitor-event/1`.
pub const MONITOR_EVENT_SCHEMA_1: &str =
    include_str!("../../schemas/filament-monitor-event-1.schema.json");
/// FR-644's published draft 2020-12 structural schema for `filament.monitor-summary/1`.
/// Also apply [`validate_summary_context`] with the actual request kind.
pub const MONITOR_SUMMARY_SCHEMA_1: &str =
    include_str!("../../schemas/filament-monitor-summary-1.schema.json");

/// One `filament.monitor-event/1` object.
#[derive(Clone, Debug)]
pub struct MonitorEvent {
    value: Value,
}

impl MonitorEvent {
    /// The event as its JSON object.
    pub fn as_value(&self) -> &Value {
        &self.value
    }

    /// The event's canonical RFC 8785 bytes.
    pub fn to_bytes(
        &self,
    ) -> std::result::Result<Vec<u8>, fsl_foundation::canonical_json::CanonicalJsonError> {
        fsl_foundation::canonical_json::encode(&self.value)
    }
}

impl std::fmt::Display for MonitorEvent {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let bytes = self.to_bytes().map_err(|_| std::fmt::Error)?;
        let text = core::str::from_utf8(&bytes).map_err(|_| std::fmt::Error)?;
        formatter.write_str(text)
    }
}

/// A request-kind mismatch after structural monitor-summary schema validation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum MonitorSummaryContextError {
    /// The caller did not supply the schema's root object.
    #[error("monitor summary must be an object")]
    ExpectedObject,
    /// A progress-carrying request's summary omitted its ledger member.
    #[error("progress-carrying monitor summary requires ledger")]
    MissingLedger,
    /// A request without progress supplied a ledger member, including null.
    #[error("monitor summary kind forbids ledger")]
    UnexpectedLedger,
}

impl MonitorSummaryContextError {
    /// The presence constraint applies to the summary's root object.
    #[implements("FR-644-AC-12")]
    pub const fn pointer(self) -> &'static str {
        ""
    }
}

/// Validate request-dependent presence after `MONITOR_SUMMARY_SCHEMA_1` validation.
/// The request kind is supplied by the caller; the summary does not encode it.
/// Structural schema validation remains required for member types and unknown fields.
///
/// # Errors
/// Returns the typed root mismatch for an object or ledger-presence violation.
#[implements("FR-644-AC-12")]
pub fn validate_summary_context(
    summary: &Value,
    kind: MonitorTraceKind,
) -> std::result::Result<(), MonitorSummaryContextError> {
    let members = summary
        .as_object()
        .ok_or(MonitorSummaryContextError::ExpectedObject)?;
    match (kind.carries_progress(), members.contains_key("ledger")) {
        (true, false) => Err(MonitorSummaryContextError::MissingLedger),
        (false, true) => Err(MonitorSummaryContextError::UnexpectedLedger),
        _ => Ok(()),
    }
}

/// The `filament.monitor-summary/1` object and the exit code FR-285 assigns
/// the most severe final category.
#[derive(Debug)]
pub struct MonitorSummary {
    value: Value,
    outcome: fsl_replay::OutcomeDocument,
    route: Option<RequestRouteEvidence>,
    /// The exit code of the run.
    pub exit_code: u8,
}

impl MonitorSummary {
    /// Executed monitor route available independently of the summary JSON.
    #[implements("NFR-141-AC-35")]
    pub fn route_evidence(&self) -> Option<RequestRouteEvidence> {
        self.route
    }

    /// FR-644: the summary of a request carrying `items`, with each item's
    /// FR-621 record and the FR-635 registry, and the exit code counting a
    /// settled item's category beside the clauses'.
    fn with_items(mut self, mut settled: SettledRun) -> Self {
        if let Some(members) = self.value.as_object_mut() {
            members.insert("items".to_owned(), Value::Array(settled.take_items()));
            members.insert(
                "registry".to_owned(),
                Value::Array(settled.registry.iter().map(RegistryEntry::wire).collect()),
            );
        }
        self.exit_code = severity_exit([self.exit_code, settled.exit_code].into_iter());
        self
    }

    /// The FR-286 `monitor` outcome document of the run (category and last
    /// stage).
    pub fn outcome(&self) -> &fsl_replay::OutcomeDocument {
        &self.outcome
    }

    /// The summary as its JSON object.
    pub fn as_value(&self) -> &Value {
        &self.value
    }

    /// The summary's canonical RFC 8785 bytes.
    pub fn to_bytes(
        &self,
    ) -> std::result::Result<Vec<u8>, fsl_foundation::canonical_json::CanonicalJsonError> {
        fsl_foundation::canonical_json::encode(&self.value)
    }
}

fn invalid(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: member.to_owned(),
        reason: reason.into(),
    }
}

fn invalid_target(reason: impl Into<String>) -> RunCause {
    RunCause::MonitorTargetRequest {
        reason: reason.into(),
    }
}

fn exact_rational(
    value: fsl_package_base::number::ExactRational,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<filament_exact::Rational> {
    let numerator = filament_exact::Integer::from(value.numerator());
    let denominator = filament_exact::Integer::from(value.denominator());
    filament_exact::Rational::from_parts(
        &numerator,
        &denominator,
        exec.bounds(),
    )
    .map_err(|stop| super::stop_cause(stop, |stop| exec.stop_record(stop)))
}

/// The request-stage cause a session refusal stands for.
#[implements("FR-285-AC-3")]
fn cause_of(failure: StageFailure<MonitorRefusal>) -> RunCause {
    match failure {
        StageFailure::Refused(refusal) => RunCause::MonitorRefused(Box::new(refusal)),
        StageFailure::Cancelled(cause) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
        }
        StageFailure::Stopped(stop) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
        }
        StageFailure::Fault(_) => RunCause::MonitorFault,
        // FR-285: a reached limit is incomplete and names its setting.
        StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Compile(Box::new(
                fsl_replay::spine::CompileRefusal::Limit(limit),
            ))))
        }
        StageFailure::RefusedWithPayload(refusal, _) => RunCause::MonitorRefused(refusal),
    }
}

fn report_value(
    status: &ClauseStatus,
    output: &mut fsl_foundation::budget::OutputAdmission,
    context: &fsl_eval::context::EvalContext<'_>,
) -> Result<(Value, Value, Value)> {
    let wire = fsl_foundation::identity_text::WireLimits::new(context.bounds(), context.builder());
    let bytes = fsl_replay::spine::write_clause_run_result_for_with_admission(
        status.record().report(),
        None,
        None,
        output,
        &wire,
    )
    .map_err(|error| match error {
        fsl_replay::spine::NativeRunResultError::Stopped(record) => {
            super::ctx_stop_record(*context.adopt_record(record))
        }
        fsl_replay::spine::NativeRunResultError::Unrecorded(stop) => {
            super::package_run::route_stop(context, stop)
        }
        fsl_replay::spine::NativeRunResultError::Witness(
            fsl_replay::CauseCodecError::Stopped(stop)
            | fsl_replay::CauseCodecError::ProofBasisIdentityCopy(stop)
            | fsl_replay::CauseCodecError::IdentityComparison(stop)
            | fsl_replay::CauseCodecError::ValueWire(
                fsl_foundation::value_wire::ValueWireError::Stopped(stop),
            ),
        ) => super::package_run::route_stop(context, stop),
        other => RunCause::clause_output(other),
    })?;
    let document: Value = serde_json::from_slice(bytes.as_ref()).map_err(RunCause::Output)?;
    let take = |member: &str| document.get(member).cloned().unwrap_or(Value::Null);
    Ok((take("disposition"), take("basis"), take("ledger")))
}

fn event(
    record: usize,
    position: Option<u64>,
    clause: &str,
    status: &ClauseStatus,
    output: &mut fsl_foundation::budget::OutputAdmission,
    context: &fsl_eval::context::EvalContext<'_>,
) -> Result<Value> {
    let (disposition, basis, _) = report_value(status, output, context)?;
    let mut event = json!({
        "format": EVENT_FORMAT,
        "checking": "not-checked",
        "record": record,
        "position": position,
        "clause": clause,
        "settled": status.is_settled(),
        "category": disposition.get("category").cloned().unwrap_or(Value::Null),
        "basis": basis,
        "disposition": disposition,
    });
    if let (Some(settlement), Some(members)) = (status.settlement(), event.as_object_mut()) {
        members.insert("settlement".to_owned(), settlement_value(settlement));
    }
    Ok(event)
}

/// FR-644: a settlement as its closed JSON object, counts as decimal strings.
#[implements("FR-644-AC-6")]
fn settlement_value(settlement: &MonitorSettlement) -> Value {
    let mut members = serde_json::Map::new();
    members.insert("step".to_owned(), json!(settlement.step.to_string()));
    members.insert("trigger".to_owned(), json!(settlement.trigger.as_str()));
    if let SettleTrigger::Cancelled(cause) = settlement.trigger {
        members.insert("cause".to_owned(), json!(cancel_cause(cause)));
    }
    if let (SettleTrigger::Decided, Some(reading)) = (settlement.trigger, &settlement.reading) {
        members.insert("basis".to_owned(), json!(reading.basis.as_str()));
        members.insert("horizon".to_owned(), json!(reading.horizon.to_string()));
        if let Some(through) = reading.through {
            members.insert(
                "through".to_owned(),
                json!(MonitorStamp::Exact(through).to_string()),
            );
        }
        members.insert(
            "position".to_owned(),
            json!(reading.position.map(|position| position.to_string())),
        );
    }
    Value::Object(members)
}

/// FR-276's wire spelling of a cancellation cause.
fn cancel_cause(cause: filament_exact::CancelCause) -> &'static str {
    match cause {
        filament_exact::CancelCause::Requested => "requested",
        filament_exact::CancelCause::Deadline => "deadline",
    }
}

/// The event of a session refusal: FR-643's record as the disposition.
fn session_refusal_event(
    record: usize,
    position: Option<u64>,
    refusal: &MonitorRefusal,
) -> Result<Value> {
    let document = refusal.document();
    let disposition =
        crate::outcome_format::outcome_document_value(&document).map_err(RunCause::Output)?;
    Ok(json!({
        "format": EVENT_FORMAT,
        "checking": "not-checked",
        "record": record,
        "position": position,
        "clause": Value::Null,
        "settled": false,
        "category": document.category().as_str(),
        "basis": "unavailable",
        "disposition": disposition,
    }))
}

fn refusal_event(record: usize, position: Option<u64>, member: &str, reason: &str) -> Value {
    json!({
        "format": EVENT_FORMAT,
        "checking": "not-checked",
        "record": record,
        "position": position,
        "clause": Value::Null,
        "settled": false,
        "category": "refusal",
        "basis": "unavailable",
        "disposition": {
            "stage": "request",
            "category": "refusal",
            "cause": "invalid-request",
            "member": member,
            "message": reason,
        },
    })
}

#[cfg(test)]
mod schema_tests {
    use ix_trace_rs::trace;
    use serde_json::Value;

    use super::*;

    /// FR-644-AC-12 (TC-3115): the request-refusal event is written by the
    /// stream's event builder and matches its golden canonical line.
    #[trace("TC-3115", "FR-644-AC-12")]
    #[test]
    fn request_refusal_event_matches_its_golden_and_schema() {
        let value = refusal_event(0, None, "unknown", "unknown record member");
        let event = MonitorEvent {
            value: value.clone(),
        };
        let bytes = event.to_bytes().expect("the event is canonical JSON");
        assert_eq!(
            bytes,
            include_bytes!("../../tests/fixtures/monitor-golden/FR-644-AC-2.jsonl")
                .strip_suffix(b"\n")
                .expect("golden line ends in newline")
        );
        let schema_value: Value =
            serde_json::from_str(MONITOR_EVENT_SCHEMA_1).expect("schema JSON is valid");
        let compiled = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema_value)
            .expect("event schema compiles");
        assert!(compiled.is_valid(&value));
        let mut malformed = value.clone();
        malformed["disposition"]
            .as_object_mut()
            .unwrap()
            .remove("member");
        assert!(!compiled.is_valid(&malformed));
        let mut wrong_locus = value;
        wrong_locus["clause"] = json!("E");
        assert!(!compiled.is_valid(&wrong_locus));
    }

    /// FR-644-AC-12 (TC-3115): the summary wrapper writes the canonical
    /// bytes held by the monitor golden corpus.
    #[trace("TC-3115", "FR-644-AC-12")]
    #[test]
    fn summary_matches_its_golden_and_schema() {
        let value = json!({
            "format": SUMMARY_FORMAT,
            "checking": "not-checked",
            "clauses": [],
            "records": 0,
            "refused": 0,
            "checked": 0,
            "violations": 0,
            "gaps": 0,
        });
        let summary = MonitorSummary {
            value,
            route: None,
            outcome: fsl_replay::OutcomeDocument::new(
                fsl_replay::Operation::Monitor,
                Some(fsl_replay::OutcomeStage::S6a),
                Category::Success,
            ),
            exit_code: 0,
        };
        let bytes = summary.to_bytes().expect("the summary is canonical JSON");
        assert_eq!(
            bytes,
            include_bytes!("../../tests/fixtures/monitor-golden/summary-empty.jsonl")
                .strip_suffix(b"\n")
                .expect("golden line ends in newline")
        );
        let schema_value: Value =
            serde_json::from_str(MONITOR_SUMMARY_SCHEMA_1).expect("schema JSON is valid");
        let compiled = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema_value)
            .expect("summary schema compiles");
        let parsed: Value = serde_json::from_slice(&bytes).expect("summary JSON");
        assert!(compiled.is_valid(&parsed));
        assert!(!compiled.is_valid(&Value::Null));
        assert_eq!(
            validate_summary_context(&Value::Null, MonitorTraceKind::Finite),
            Err(MonitorSummaryContextError::ExpectedObject)
        );
        for kind in [MonitorTraceKind::Finite, MonitorTraceKind::Timed] {
            validate_summary_context(&parsed, kind).expect("no ledger for this request kind");
        }
        for kind in [MonitorTraceKind::Progressed, MonitorTraceKind::Timestamped] {
            let error = validate_summary_context(&parsed, kind)
                .expect_err("progress summary needs a ledger member");
            assert_eq!(error, MonitorSummaryContextError::MissingLedger);
            assert_eq!(error.pointer(), "");
        }
        let mut with_ledger = parsed.clone();
        with_ledger["ledger"] = Value::Null;
        assert!(
            compiled.is_valid(&with_ledger),
            "generic schema cannot infer request kind"
        );
        for kind in [MonitorTraceKind::Finite, MonitorTraceKind::Timed] {
            let error = validate_summary_context(&with_ledger, kind)
                .expect_err("even null is forbidden for this request kind");
            assert_eq!(error, MonitorSummaryContextError::UnexpectedLedger);
            assert_eq!(error.pointer(), "");
        }
        for kind in [MonitorTraceKind::Progressed, MonitorTraceKind::Timestamped] {
            validate_summary_context(&with_ledger, kind)
                .expect("existing nullable progress-ledger spelling");
        }
        let mut extra = parsed;
        extra["ledger_extra"] = json!([]);
        assert!(!compiled.is_valid(&extra));
    }
}

/// The exit code of a stream that refused a record and took none: it judged
/// nothing, so it does not succeed.
#[implements("FR-644-AC-38")]
fn nothing_admitted(refused: u64, admitted: u64) -> Option<u8> {
    (refused > 0 && admitted == 0)
        .then(|| filament_semantic_value::catalog::Category::Refusal.exit_code())
}

/// The code of the most severe category according to the shared catalog.
fn severity_exit(codes: impl Iterator<Item = u8>) -> u8 {
    Category::most_severe(codes).unwrap_or(0)
}

/// One record of the stream, read.
enum Record {
    Observation(Box<Observed>),
    Progress(fsl_foundation::progress::ProgressAssertion),
    Through(fsl_package_base::number::ExactRational),
    Checkpoint(String),
    End,
}

struct Observed {
    position: Position,
    stamp: Option<MonitorStamp>,
    order_key: Option<TimestampedOrderKey>,
    missing: Vec<TimestampedMissingValuation>,
}

enum Position {
    Snapshot(Vec<u8>),
    Sample(String),
}

fn timed_record_number(
    value: &Value,
    member: &str,
) -> std::result::Result<fsl_package_base::number::ExactRational, LocatedReason> {
    let refuse = |reason: &str| LocatedReason::new(member, reason);
    let text = value
        .as_str()
        .ok_or_else(|| refuse("is a canonical exact rational string"))?;
    match MonitorStamp::timed(text).map_err(|error| refuse(&error.to_string()))? {
        MonitorStamp::Exact(number) if number.numerator() >= 0 => Ok(number),
        _ => Err(refuse("is a non-negative exact rational")),
    }
}

/// The record in `line`, or the member and reason it is refused for.
#[implements("FR-644-AC-6", "FR-643-AC-10")]
fn read_record(
    line: &[u8],
    snapshots: &BTreeMap<String, Vec<u8>>,
    kind: MonitorTraceKind,
) -> std::result::Result<Record, LocatedReason> {
    let refuse = |member: &str, reason: &str| LocatedReason::new(member, reason);
    // Inspect raw names before Value can discard a duplicate. The shared
    // reader charges its arena against the already supplied record bytes.
    let bound = u64::try_from(line.len()).map_err(|error| refuse("record", &error.to_string()))?;
    filament_canonical::read(line, bound).map_err(|error| {
        if let filament_canonical::ReadError::DuplicateName { offset, .. } = error {
            let member = line.get(offset..).and_then(|bytes| {
                <String as serde::Deserialize>::deserialize(
                    &mut serde_json::Deserializer::from_slice(bytes),
                )
                .ok()
            });
            refuse(
                member.as_deref().unwrap_or("record"),
                "duplicate JSON member",
            )
        } else {
            refuse("record", &error.to_string())
        }
    })?;
    let value: Value =
        serde_json::from_slice(line).map_err(|error| refuse("record", &error.to_string()))?;
    let Value::Object(members) = value else {
        return Err(refuse("record", "a record is one JSON object"));
    };
    let allowed: &[&str] = if members.contains_key("observation") {
        &["observation", "stamp", "order_key", "missing"]
    } else {
        &["progress", "checkpoint", "end", "through"]
    };
    if let Some(unknown) = members
        .keys()
        .find(|name| !allowed.contains(&name.as_str()))
    {
        return Err(refuse(unknown, "is not a member of this record"));
    }
    if let Some(position) = members.get("observation") {
        let missing = match members.get("missing") {
            None => Vec::new(),
            Some(_) if kind != MonitorTraceKind::Timestamped => {
                return Err(refuse(
                    "missing",
                    "is only allowed on timestamped observations",
                ));
            }
            Some(Value::Array(entries)) => entries
                .iter()
                .enumerate()
                .map(|(index, entry)| {
                    let path = format!("missing[{index}]");
                    let Value::Object(entry) = entry else {
                        return Err(refuse(&path, "is {position, atom}"));
                    };
                    if let Some(name) = entry
                        .keys()
                        .find(|name| !["position", "atom"].contains(&name.as_str()))
                    {
                        return Err(refuse(
                            &format!("{path}.{name}"),
                            "unknown missing entry member",
                        ));
                    }
                    let read = |name| {
                        entry.get(name).and_then(Value::as_u64).ok_or_else(|| {
                            refuse(&format!("{path}.{name}"), "is a non-negative u64 integer")
                        })
                    };
                    Ok(TimestampedMissingValuation {
                        position: read("position")?,
                        atom: read("atom")?,
                    })
                })
                .collect::<std::result::Result<Vec<_>, _>>()?,
            Some(_) => return Err(refuse("missing", "is an array")),
        };
        let position = match position {
            Value::String(key) => Position::Snapshot(
                snapshots
                    .get(key)
                    .cloned()
                    .ok_or_else(|| refuse("observation", "names a key `observations` lacks"))?,
            ),
            Value::Object(object) if object.len() == 1 => {
                if let Some(snapshot) = object.get("snapshot") {
                    Position::Snapshot(
                        serde_json::to_vec(snapshot)
                            .map_err(|error| refuse("observation", &error.to_string()))?,
                    )
                } else if let Some(sample) = object.get("sample") {
                    let raw = serde_json::value::to_raw_value(sample)
                        .map_err(|error| refuse("observation", &error.to_string()))?;
                    Position::Sample(
                        read_sample_text(&raw, "observation")
                            .map_err(|error| refuse("observation", &error.reason))?,
                    )
                } else {
                    return Err(refuse("observation", "is a key, a snapshot or a sample"));
                }
            }
            _ => return Err(refuse("observation", "is a key, a snapshot or a sample")),
        };
        let stamp = match members.get("stamp") {
            None if kind == MonitorTraceKind::Timed => {
                return Err(refuse("stamp", "is required on a timed observation"))
            }
            None => None,
            Some(stamp) if kind == MonitorTraceKind::Timed => {
                Some(MonitorStamp::Exact(timed_record_number(stamp, "stamp")?))
            }
            Some(stamp) => {
                Some(MonitorStamp::Tick(stamp.as_u64().ok_or_else(|| {
                    refuse("stamp", "is a non-negative integer tick")
                })?))
            }
        };
        let order_key = match members.get("order_key") {
            None => None,
            Some(Value::Object(key)) if key.len() == 2 => Some(TimestampedOrderKey {
                authority: key
                    .get("authority")
                    .and_then(Value::as_str)
                    .ok_or_else(|| refuse("order_key", "needs an authority string"))?
                    .to_owned(),
                key: key
                    .get("key")
                    .and_then(Value::as_i64)
                    .ok_or_else(|| refuse("order_key", "needs an integer key"))?,
            }),
            Some(_) => return Err(refuse("order_key", "is {authority, key}")),
        };
        return Ok(Record::Observation(Box::new(Observed {
            position,
            stamp,
            order_key,
            missing,
        })));
    }
    if members.len() != 1 {
        return Err(refuse(
            "record",
            "is exactly one of observation, progress, checkpoint or end",
        ));
    }
    if let Some(progress) = members.get("progress") {
        let wire: fsl_replay::spine::ProgressWire = serde_json::from_value(progress.clone())
            .map_err(|error| refuse("progress", &error.to_string()))?;
        return read_progress_assertion(&wire)
            .map(Record::Progress)
            .map_err(|error| refuse("progress", &error.reason));
    }
    if let Some(path) = members.get("checkpoint") {
        let path = path
            .as_str()
            .ok_or_else(|| refuse("checkpoint", "is a relative path"))?;
        let local = Path::new(path);
        let escapes = path.is_empty()
            || local
                .components()
                .any(|part| !matches!(part, Component::Normal(_) | Component::CurDir));
        if escapes {
            return Err(refuse(
                "checkpoint",
                "is a path below the request directory",
            ));
        }
        return Ok(Record::Checkpoint(path.to_owned()));
    }
    if let Some(through) = members.get("through") {
        if kind != MonitorTraceKind::Timed {
            return Err(refuse("through", "is only allowed on the timed kind"));
        }
        return Ok(Record::Through(timed_record_number(through, "through")?));
    }
    match members.get("end") {
        Some(Value::Bool(true)) => Ok(Record::End),
        _ => Err(refuse(
            "end",
            "is true; the stream ends, the trace takes no closure",
        )),
    }
}

/// FR-644 "Provider-routed items": the request's `items` with the
/// `subject`, `documents` and `deadline_ms` beside them, each read as FR-620
/// reads it in a `native-analyze/1` request; `None` for a request without
/// `items`, which carries neither subject nor documents; `require_certified` is read the
/// same way (FR-1052).
#[implements("FR-1052-AC-14")]
fn read_routed(
    intake: &mut super::Intake<'_>,
    request: &mut wire::MonitorRequest,
    caller: &CommandLimits,
    has_target: bool,
    authenticates: bool,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> Result<Option<super::analyze::RoutedItems>> {
    let Some(items) = request.items.take() else {
        // FR-255: a monitor run without routed items takes no engine setting,
        // and an emit setting only where its trace is authenticated against an
        // emission; the request is read, so the refusal is made here, before work.
        caller
            .require_no_routed_only_with_target(has_target, authenticates)
            .map_err(|unavailable| invalid("limits", unavailable.to_string()))?;
        let beside = [
            ("subject", request.subject.is_some()),
            ("documents", !request.documents.is_empty()),
            ("require_certified", request.require_certified.is_some()),
        ];
        return match beside.iter().find(|(_, present)| *present) {
            Some((member, _)) => Err(invalid(member, "is read only beside items")),
            None => Ok(None),
        };
    };
    if items.is_empty() {
        return Err(invalid("items", "is a non-empty array of analysis items"));
    }
    let mut limits = super::analyze::analyze_limits(
        &wire::AnalyzeRequestLimitOverrides::default(),
        Some(request.deadline_ms.map_or(caller.deadline_ms(), |given| {
            given.min(caller.deadline_ms())
        })),
    );
    caller.apply_to_analyze(&mut limits);
    super::analyze::refuse_engine_conflict(Some(&items), &limits)?;
    super::analyze::validate_items(Some(&items))?;
    let (documents, population_paths) =
        super::analyze::read_documents(intake, &request.documents, Some(&items))?;
    let subject = super::analyze::read_subject(request.subject.take(), &documents)?;
    let certification =
        super::analyze::read_certification_override(request.require_certified.take())?;
    Ok(Some(super::analyze::RoutedItems {
        evidence_mode,
        bounds: intake.bounds().clone(),
        storage: intake.storage().clone(),
        certification,
        documents,
        population_paths,
        subject,
        memory: Vec::new(),
        items: Some(items),
        limits,
        deadline_ms: request.deadline_ms,
        invocation: None,
        source_observation: None,
        request: Vec::new(),
    }))
}

/// Keep the emitter's original limit fields or stop at the monitor boundary.
#[implements("FR-283-AC-20")]
#[implements("FR-286-AC-20", "FR-644-AC-8")]
fn monitor_emission_cause(refusal: fsl_package::EmitRefusal) -> RunCause {
    use fsl_package::EmitRefusal;

    match refusal {
        EmitRefusal::OutputLimit(limit) => RunCause::MonitorEmissionLimit {
            limit: Box::new(limit),
            locus: None,
        },
        EmitRefusal::UseLocationLimit { limit, locus } => RunCause::MonitorEmissionLimit {
            limit: Box::new(limit),
            locus: Some(locus),
        },
        EmitRefusal::Stopped(stop) => RunCause::MonitorEmissionStop { stop: *stop },
        EmitRefusal::Cancelled { cause } => RunCause::MonitorEmissionStop {
            stop: filament_exact::Stop::Cancelled { cause },
        },
        refusal => RunCause::AnalyzeEmission(fsl_analyze::analyze::GraphUnavailable::EmitRefused(
            Box::new(refusal),
        )),
    }
}

/// Give monitor emission refusals their emission-stage projection while
/// retaining every non-emission failure from item settlement unchanged.
#[implements("FR-286-AC-20", "FR-644-AC-8")]
fn monitor_settlement_cause(cause: RunCause) -> RunCause {
    match cause {
        RunCause::AnalyzeEmission(fsl_analyze::analyze::GraphUnavailable::EmitRefused(refusal)) => {
            monitor_emission_cause(*refusal)
        }
        cause => cause,
    }
}

/// What a monitor run needs besides the compiled unit.
struct Inputs {
    clauses: Vec<MonitorClause>,
    kind: MonitorTraceKind,
    lower_boundary: ProgressLowerBoundary,
    binding: Option<fsl_eval::temporal::evidence::TraceBinding>,
    cover: Option<fsl_replay::spine::TimestampedCover>,
    ledger: Option<fsl_eval::temporal::ProgressLedger>,
    state: Option<MonitorState>,
    snapshots: BTreeMap<String, Vec<u8>>,
    /// The provider-routed `items` and what they read, when the request
    /// carries `items` (FR-644 "Provider-routed items").
    routed: Option<super::analyze::RoutedItems>,
}

#[implements("FR-644-AC-6")]
fn read_inputs(
    intake: &mut super::Intake<'_>,
    mut request: wire::MonitorRequest,
    caller: &CommandLimits,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    package: &fsl_package::CheckedPackage,
    target_preparer: &mut Option<&mut TargetPreparer<'_>>,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<Inputs> {
    let trace = request
        .trace
        .take()
        .ok_or_else(|| invalid("trace", "is required without protocol"))?;
    let clauses = request
        .clauses
        .take()
        .ok_or_else(|| invalid("clauses", "is required without protocol"))?;
    let target = request
        .target
        .take()
        .map(|raw| {
            serde_json::from_str::<wire::MonitorTargetWire>(raw.get())
                .map_err(|_| invalid_target("invalid MonitorTarget"))
        })
        .transpose()?;
    if let Some(target) = target.as_ref() {
        if !matches!(
            target.unit.as_str(),
            "step" | "event" | "sample" | "position"
        ) {
            match package.checker_record().time_unit_scale(
                &target.unit,
                exec.bounds(),
                exec.storage().budget(),
            ) {
                Ok(_) => {}
                Err(fsl_semantics::check::TimeUnitCause::Stopped(stop)) => {
                    return Err(super::stop_cause(stop, |stop| exec.stop_record(stop)));
                }
                Err(_) => return Err(invalid_target("invalid MonitorTarget")),
            }
        }
    }
    let max_activations = caller.monitor_max_activations();
    let target = match (target, max_activations) {
        (Some(target), Some(max_activations)) => Some((target, max_activations)),
        (Some(_), None) => {
            return Err(invalid_target(
                "monitor.max_activations is required when target is present",
            ));
        }
        (None, Some(_)) => {
            return Err(invalid(
                "limits",
                "setting `monitor.max_activations` is unavailable without target",
            ));
        }
        (None, None) => None,
    };
    let has_target = target.is_some();
    // FR-522: a clock-bearing trace is authenticated against an emission.
    let authenticates = !matches!(trace.kind, wire::MonitorKindWire::Finite);
    let routed = read_routed(
        intake,
        &mut request,
        caller,
        has_target,
        authenticates,
        evidence_mode,
    )?;
    let target = target
        .map(
            |(target, max_activations)| -> Result<fsl_replay::MonitorTarget> {
                Ok(fsl_replay::MonitorTarget {
                    counter: target.counter,
                    unit: target.unit,
                    width_bits: target.width_bits,
                    uncertainty: exact_rational(target.uncertainty, exec)?,
                    max_event_rate: target
                        .max_event_rate
                        .map(|value| exact_rational(value, exec))
                        .transpose()?,
                    max_reading_gap: target.max_reading_gap,
                    max_activations,
                })
            },
        )
        .transpose()?;
    if let Some(target) = target.as_ref() {
        let Some(prepare) = target_preparer.as_mut() else {
            return Err(invalid_target(
                "a driver target-preparation handoff is required",
            ));
        };
        prepare(package, target, caller).map_err(|cause| *cause)?;
    }
    let kind = match trace.kind {
        wire::MonitorKindWire::Finite => MonitorTraceKind::Finite,
        wire::MonitorKindWire::Progressed => MonitorTraceKind::Progressed,
        wire::MonitorKindWire::Timestamped => MonitorTraceKind::Timestamped,
        wire::MonitorKindWire::Timed => MonitorTraceKind::Timed,
    };
    let lower_boundary = trace.lower_boundary.map_or(
        ProgressLowerBoundary::AuthoritativeOrigin,
        read_lower_boundary,
    );
    let mut snapshots = BTreeMap::new();
    for (key, file) in request.observations.iter().flatten() {
        let remaining = intake.remaining;
        snapshots.insert(key.clone(), intake.file(file, remaining)?);
    }
    let ledger = request
        .ledger
        .as_deref()
        .map(|path| {
            let bytes = intake.file(path, intake.remaining)?;
            read_ledger(&bytes, exec.bounds(), exec.storage().budget())
                .map_err(|stop| super::stop_cause(stop, |stop| exec.stop_record(stop)))?
                .map_err(|error| invalid(&error.at, error.reason))
        })
        .transpose()?;
    let state = request
        .state
        .as_deref()
        .map(|path| {
            intake
                .file(path, intake.remaining)
                .map(MonitorState::from_bytes)
        })
        .transpose()?;
    let clauses = clauses
        .iter()
        .map(|clause| MonitorClause {
            name: clause.name.clone(),
            over: clause.over.as_ref().map(|over| OverObject {
                population: over.reference.population.clone(),
                key: over.reference.key.clone(),
            }),
        })
        .collect();
    Ok(Inputs {
        clauses,
        kind,
        lower_boundary,
        binding: trace.binding.map(read_trace_binding),
        cover: trace.cover.map(read_cover),
        ledger,
        state,
        snapshots,
        routed,
    })
}

/// Where a run reads its records from.
enum Records<'r> {
    /// The request's `records` file.
    Batch,
    /// The caller's stream.
    Stream(Box<dyn Iterator<Item = Result<Vec<u8>>> + 'r>),
}

struct DriveRequest<'a> {
    directory: &'a Path,
    bytes: &'a [u8],
    dependent_bytes: usize,
    caller: &'a CommandLimits,
    /// FR-640: the batch run's caller overrides, for the clock selections.
    overrides: &'a RequestOverrides<'a>,
    deadline: &'a RouteDeadline<'a>,
}

/// Drive one stream. `lines` yields the records; `sink` gets each event.
#[implements("FR-644-AC-8", "FSpec-FR-322-AC-666")]
fn drive(
    request_input: DriveRequest<'_>,
    source: Records<'_>,
    sink: &mut dyn FnMut(&MonitorEvent),
    settle: &Settle<'_, '_>,
    cancel: &Cancel,
    mut target_preparer: Option<&mut TargetPreparer<'_>>,
) -> Result<MonitorSummary> {
    let DriveRequest {
        directory,
        bytes,
        dependent_bytes,
        caller,
        overrides,
        deadline,
    } = request_input;
    let mut request: wire::MonitorRequest = request_with_overrides(bytes, overrides)?;
    let evidence_mode = super::analyze::read_evidence_mode(request.evidence.take())?;
    let integer_division = request_integer_division(request.integer_division.take())?;
    let records_file = request.records.clone();
    let protocol = request.protocol.take();
    if protocol.is_some() {
        protocol::refuse_temporal_members(&request)?;
    }
    match (matches!(source, Records::Batch), &records_file) {
        (true, None) => {
            return Err(invalid(
                "records",
                "a native-monitor/1 request run through run needs a records file",
            ));
        }
        (false, Some(_)) => {
            return Err(invalid(
                "records",
                "a records file is read by run; monitor reads the stream it is given",
            ));
        }
        _ => {}
    }
    let mut intake = intake_with_limit(
        directory,
        FileCounts {
            programs: request.libraries.len().saturating_add(1),
            models: request.models.len(),
            observations: request
                .observations
                .as_ref()
                .map_or(0, BTreeMap::len)
                .saturating_add(request.documents.len()),
            extensions: 0,
        },
        dependent_bytes,
        // `run` has an option that raises the ceiling; `monitor` has none.
        Some(match source {
            Records::Batch => DependentLimit::CallerConfigured,
            Records::Stream(_) => DependentLimit::Fixed,
        }),
        None,
    )?
    .with_cancel(cancel);
    let program = intake.source(&request.program.source, "program.source")?;
    require_native_header(program.source())?;
    let compile = wire::CompileRequest {
        deadline_ms: None,
        models: Some(std::mem::take(&mut request.models)),
        program: wire::CompileProgram {
            sources: Vec::new(),
            extraction: false,
        },
        refinement_internals: None,
        libraries: Some(std::mem::take(&mut request.libraries)),
        extensions: Vec::new(),
        clocks: Some(std::mem::take(&mut request.clocks)),
        output: None,
        handoff: None,
        integer_division: None,
        call_site: None,
        check_mode: filament_semantic_value::checking::CheckMode::Linked,
    };
    let program_source = program.source().clone();
    check_sources(
        &compile,
        None,
        &mut intake,
        std::slice::from_ref(&program),
        false,
        caller.spine(),
        integer_division,
        None,
        super::SourceClockSelections::Complete,
        |intake, checked, selections, _, packages, libraries, _, _, _, catalog, _| {
            if let Some(protocol) = protocol {
                // FR-644 "Protocol obligations": `documents` and `subject` are
                // read as FR-620 reads them in a `native-analyze/1` request.
                let (documents, _) =
                    super::analyze::read_documents(intake, &request.documents, None)?;
                let subject = super::analyze::read_subject(request.subject.take(), &documents)?;
                let records: Box<dyn Iterator<Item = Result<Vec<u8>>> + '_> = match source {
                    Records::Batch => {
                        Box::new(file_lines(intake, records_file.as_deref())?.into_iter())
                    }
                    Records::Stream(records) => records,
                };
                return protocol::run(
                    protocol::Open {
                        protocol,
                        package: checked.package(),
                        packages: &packages,
                        selections,
                        catalog,
                        documents,
                        subject,
                        evidence_mode,
                        caller,
                        settle,
                    },
                    records,
                    sink,
                    cancel,
                    deadline,
                );
            }
            // A missing integer-division selection refuses during compilation;
            // defer reading observations until that stage has succeeded.
            // Keep the reader's route limits and storage while allowing
            // `read_inputs` to borrow the intake mutably for its decoded data.
            let exec_bounds = intake.bounds().clone();
            let exec = fsl_foundation::exec::Exec::route_root(
                &exec_bounds,
                fsl_foundation::exec::StorageOwner::new(
                    intake.storage().clone(),
                    fsl_replay_spine::route::BUILDER_BYTES_SETTING,
                ),
            );
            let inputs = read_inputs(
                intake,
                request,
                caller,
                evidence_mode,
                checked.package(),
                &mut target_preparer,
                &exec,
            )?;
            drop(exec);
            let records: Box<dyn Iterator<Item = Result<Vec<u8>>> + '_> = match source {
                Records::Batch => {
                    Box::new(file_lines(intake, records_file.as_deref())?.into_iter())
                }
                Records::Stream(records) => records,
            };
            // FR-644 "Provider-routed items": the items settle after the
            // program compiles and before the first record is read.
            let items = inputs
                .routed
                .as_ref()
                .map(|routed| {
                    // Settlement owns the source-aware package emission and
                    // its single caller allowance; translate its emitter
                    // refusal at this monitor boundary.
                    super::analyze::settle_items(
                        checked.package(),
                        &packages,
                        std::iter::once(&program).chain(libraries.iter().copied()),
                        selections,
                        routed,
                        settle,
                    )
                    .map_err(monitor_settlement_cause)
                })
                .transpose()?;
            let mut sources: Vec<Source> = vec![program_source];
            sources.extend(libraries.iter().map(|library| library.source().clone()));
            let limits = caller.monitor_limits();
            let open = || MonitorOpen {
                clauses: inputs.clauses.clone(),
                kind: inputs.kind,
                lower_boundary: inputs.lower_boundary,
                binding: inputs.binding.clone(),
                cover: inputs.cover,
                ledger: inputs.ledger.clone(),
                packages: &packages,
                sources: &sources,
                temporal_selections: selections,
            };
            let package = checked.package();
            // The caller's `value.*` settings bound what the session reads.
            let values = <filament_exact::ValueLimits as ValueLimitsExt>::with_entries(
                *intake.bounds().limits(),
                caller.value_entries(),
            );
            let session_bounds = fsl_replay_spine::route::route_bounds(values, cancel);
            let mut context = fsl_replay_spine::route::route_ctx(
                &session_bounds,
                filament_eval::StorageLimits::default(),
            )
            .with_live_occurrences(caller.resolved().live_occurrences);
            let start =
                |under: &Cancel, context: &mut fsl_eval::context::EvalContext<'_>| match &inputs
                    .state
                {
                    Some(state) => {
                        MonitorSession::resume(package, state, open(), &limits, under, context)
                    }
                    None => MonitorSession::open(package, open(), &limits, under, context),
                };
            // Open or resume uses the route's original cancellation handle.
            let session = start(cancel, &mut context).map_err(cause_of)?;
            deadline.poll();
            deadline.finish_window_for_stream();
            super::poll_cancel(cancel)?;
            let exec = intake.exec();
            stream(
                directory,
                session,
                &inputs,
                records,
                inputs
                    .clauses
                    .iter()
                    .map(|clause| clause.name.clone())
                    .collect(),
                sink,
                cancel,
                &mut context,
                deadline,
                &exec,
            )
            .map(|summary| match items {
                Some(settled) => summary.with_items(settled),
                None => summary,
            })
        },
    )
}

/// Run the records through `session` and write the summary.
#[implements("FR-644-AC-6")]
#[implements("FR-644-AC-7", "FR-644-AC-12")]
#[implements("FR-853-AC-1", "FR-853-AC-2", "FR-853-AC-3")]
fn stream(
    directory: &Path,
    mut session: MonitorSession<'_>,
    inputs: &Inputs,
    records: Box<dyn Iterator<Item = Result<Vec<u8>>> + '_>,
    names: Vec<String>,
    sink: &mut dyn FnMut(&MonitorEvent),
    cancel: &Cancel,
    context: &mut fsl_eval::context::EvalContext<'_>,
    root: &RouteDeadline<'_>,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<MonitorSummary> {
    let mut output = super::package_run::output_owner();
    // The session's cancellation handle is already tripped when a prefix is
    // rendered. Give serialization a fresh bounded context so writing that
    // prefix does not turn the recorded cancellation back into a route error.
    let render_cancel = Cancel::new();
    let render_bounds =
        fsl_replay_spine::route::route_bounds(*context.bounds().limits(), &render_cancel);
    let render_context =
        fsl_replay_spine::route::route_ctx(&render_bounds, filament_eval::StorageLimits::default());
    let mut observed = session.observations_seen();
    let mut read = 0_u64;
    let mut refused = 0_u64;
    let mut admitted = 0_u64;
    let mut emit = |value: Value| {
        sink(&MonitorEvent { value });
    };
    let mut records = records.enumerate();
    // FR-853: the handle is read before each record, after each step and when
    // the iterator ends; a tripped handle wins over the end of the iterator.
    let mut stopped = None;
    let mut end_record = None;
    loop {
        if let Some(cause) = cancel.cause() {
            stopped = Some(cause);
            break;
        }
        let Some((index, line)) = records.next() else {
            break;
        };
        let line = line?;
        let keep_reading = root.run_stream_window(|window| -> Result<bool> {
            if let Some(cause) = cancel.cause() {
                stopped = Some(cause);
                return Ok(false);
            }
            read += 1;
            let position = observed.checked_sub(1);
            let decoded = read_record(&line, &inputs.snapshots, inputs.kind);
            window.poll();
            if let Some(cause) = cancel.cause() {
                read -= 1;
                stopped = Some(cause);
                return Ok(false);
            }
            let record = match decoded {
                Ok(record) => record,
                Err(LocatedReason { at: member, reason }) => {
                    window.commit_at(DeadlineCheckpoint::MonitorRecord(index));
                    if let Some(cause) = cancel.cause() {
                        read -= 1;
                        stopped = Some(cause);
                        return Ok(false);
                    }
                    refused += 1;
                    session.note_refused_record();
                    emit(refusal_event(index, position, &member, &reason));
                    return Ok(true);
                }
            };
            let stepped = match record {
                Record::End => {
                    window.commit_at(DeadlineCheckpoint::MonitorRecord(index));
                    if let Some(cause) = cancel.cause() {
                        read -= 1;
                        stopped = Some(cause);
                    } else {
                        end_record = Some(index);
                    }
                    return Ok(false);
                }
                Record::Checkpoint(path) => {
                    let target = directory.join(&path);
                    let checkpoint = session.checkpoint(context).map_err(cause_of)?;
                    window.poll();
                    match super::output_file::replace_checkpoint(
                        &target,
                        checkpoint.as_bytes(),
                        cancel,
                        &|| {
                            window.commit_at(DeadlineCheckpoint::MonitorRecord(index));
                        },
                    ) {
                        Err(_) if cancel.cause().is_some() => {
                            read -= 1;
                            stopped = cancel.cause();
                            return Ok(false);
                        }
                        outcome => outcome?,
                    }
                    return Ok(true);
                }
                Record::Progress(progress) => {
                    session.assert_progress_with_checkpoint(progress, cancel, context, &|| {
                        window.commit_at(DeadlineCheckpoint::MonitorRecord(index));
                    })
                }
                Record::Through(through) => {
                    session.assert_through_with_checkpoint(through, cancel, context, &|| {
                        window.commit_at(DeadlineCheckpoint::MonitorRecord(index));
                    })
                }
                Record::Observation(item) => {
                    let position = match &item.position {
                        Position::Snapshot(bytes) => MonitorPosition::Snapshot(bytes),
                        Position::Sample(text) => MonitorPosition::Sample(text),
                    };
                    let step = session.step_with_checkpoint(
                        MonitorObservation {
                            position,
                            stamp: item.stamp.clone(),
                            order_key: item.order_key.clone(),
                            missing: &item.missing,
                        },
                        cancel,
                        context,
                        &|| {
                            window.commit_at(DeadlineCheckpoint::MonitorRecord(index));
                        },
                    );
                    if step.is_ok() {
                        observed = session.observations_seen();
                    }
                    step
                }
            };
            match stepped {
                Ok(step) => {
                    admitted += 1;
                    let position = observed.checked_sub(1);
                    for value in step_events(index, position, &step, &mut output, context)? {
                        emit(value);
                    }
                }
                Err(StageFailure::Refused(refusal)) => {
                    window.commit_at(DeadlineCheckpoint::MonitorRecord(index));
                    if let Some(cause) = cancel.cause() {
                        read -= 1;
                        stopped = Some(cause);
                        return Ok(false);
                    }
                    refused += 1;
                    session.note_refused_record();
                    // FR-350-AC-35: an admission refusal sits at the position it names.
                    let at = match &refusal {
                        MonitorRefusal::Admission { position, .. } => u64::try_from(*position).ok(),
                        _ => position,
                    };
                    emit(session_refusal_event(index, at, &refusal)?);
                }
                // FR-853: a step the cancellation interrupts is atomic: the
                // session is unchanged, and the record is not counted as read.
                Err(StageFailure::Cancelled(cause)) => {
                    read -= 1;
                    stopped = Some(cause);
                    return Ok(false);
                }
                Err(other) => return Err(cause_of(other)),
            }
            Ok(true)
        })?;
        if !keep_reading {
            break;
        }
    }
    // This is the terminal cancellation decision. finish consumes the
    // session, so a second read of the live handle there could discard all
    // admitted records and settlements instead of reporting the prefix.
    let mut counts = session.counts();
    let (outcome, terminal_stop, finished) = root
        .run_stream_window(|window| {
            if let Some(cause) = stopped {
                session
                    .cancelled(cause)
                    .map(|result| (result, Some(cause), None))
            } else {
                session
                    .finish_with_breaches(cancel, context, &|| {
                        window.commit_at(DeadlineCheckpoint::RunPublication);
                    })
                    .map(|(result, stopped, step)| (result, stopped, Some(step)))
            }
        })
        .map_err(cause_of)?;
    if let Some(step) = finished {
        let record = end_record.unwrap_or_else(|| usize::try_from(read).unwrap_or(usize::MAX));
        for (name, status) in step.statuses {
            if let Some(index) = names.iter().position(|clause| clause == &name) {
                counts.record_finish(index, &status);
            }
            let position = match &status.record().report().disposition {
                fsl_replay::spine::ClauseDisposition::Temporal(
                    fsl_replay::spine::TemporalVerdict::Violated { at }
                    | fsl_replay::spine::TemporalVerdict::Undefined { at, .. },
                ) => Some(*at),
                _ => observed.checked_sub(1),
            };
            emit(event(
                record,
                position,
                &name,
                &status,
                &mut output,
                &render_context,
            )?);
        }
    }
    let stopped = terminal_stop;
    let mut clauses = Vec::new();
    let mut codes = Vec::new();
    for ((name, (record, settlement)), counts) in names
        .iter()
        .zip(outcome.records.iter().zip(&outcome.settlements))
        .zip(&counts.clauses)
    {
        let status = ClauseStatus::Pending(record.clone());
        let (disposition, basis, _) = report_value(&status, &mut output, &render_context)?;
        codes.push(record.category.exit_code());
        clauses.push(json!({
            "clause": name,
            "checking": "not-checked",
            "settled": !matches!(
                settlement.trigger,
                SettleTrigger::Finish | SettleTrigger::Cancelled(_)
            ),
            "category": disposition.get("category").cloned().unwrap_or(Value::Null),
            "basis": basis,
            "disposition": disposition,
            "settlement": settlement_value(settlement),
            "breaches": counts.breaches,
            "breaches_complete": counts.breaches_complete,
        }));
    }
    let ledger = match &outcome.ledger {
        Some(ledger) => write_ledger(ledger, &render_bounds, exec.storage().budget())
            .map_err(|stop| super::stop_cause(stop, |stop| exec.stop_record(stop)))?
            .map_err(|error| invalid(&error.at, error.reason))?,
        None => Value::Null,
    };
    let lifecycle = outcome.document().unwrap_or_else(|_| {
        fsl_replay::OutcomeDocument::new(
            fsl_replay::Operation::Monitor,
            None,
            filament_semantic_value::catalog::Category::InternalFailure,
        )
    });
    let mut value = json!({
        "format": SUMMARY_FORMAT,
        "checking": "not-checked",
        "clauses": clauses,
        "records": read,
        "refused": refused,
        "checked": counts.checked,
        "violations": counts.violations(),
        "gaps": counts.gaps,
    });
    if inputs.kind.carries_progress() {
        value
            .as_object_mut()
            .expect("summary is an object")
            .insert("ledger".to_owned(), ledger);
    }
    if let (Some(cause), Some(members)) = (stopped, value.as_object_mut()) {
        members.insert("cancelled".to_owned(), json!(cancel_cause(cause)));
    }
    Ok(MonitorSummary {
        value,
        outcome: lifecycle,
        route: Some(if inputs.kind == MonitorTraceKind::Timestamped {
            RequestRouteEvidence::TimestampedMonitorSession
        } else {
            RequestRouteEvidence::MonitorSession
        }),
        exit_code: severity_exit(codes.into_iter().chain(nothing_admitted(refused, admitted))),
    })
}

fn step_events(
    record: usize,
    position: Option<u64>,
    step: &MonitorStep,
    output: &mut fsl_foundation::budget::OutputAdmission,
    context: &fsl_eval::context::EvalContext<'_>,
) -> Result<Vec<Value>> {
    let mut events = Vec::new();
    for (name, status) in step
        .statuses
        .iter()
        .filter(|(name, _)| step.changed.contains(name))
    {
        events.push(event(record, position, name, status, output, context)?);
    }
    Ok(events)
}

fn file_lines(intake: &mut super::Intake<'_>, path: Option<&str>) -> Result<Vec<Result<Vec<u8>>>> {
    let Some(path) = path else {
        return Ok(Vec::new());
    };
    let bytes = intake.file(path, intake.remaining)?;
    // The final newline ends the last record; it does not open another. An
    // empty file is an empty stream, and a blank line inside it is one
    // malformed record (FR-644 "Behavior").
    let body = bytes.strip_suffix(b"\n").unwrap_or(&bytes);
    if bytes.is_empty() {
        return Ok(Vec::new());
    }
    Ok(body
        .split(|byte| *byte == b'\n')
        .map(|line| Ok(line.to_vec()))
        .collect())
}

/// How `command::monitor` settles a request's provider-routed `items`
/// (FR-644 "Provider-routed items", FR-635 "One rule for every
/// provider-routing entry"): the caller's negotiator, the started process
/// providers and the run's provider options. An empty `providers` supplies
/// no additional engines to the selected starting registry.
pub struct MonitorProviders<'a> {
    /// The caller's negotiator, the one `analyze_with_providers` and
    /// `command::run` take (FR-961).
    pub negotiate: &'a mut dyn Negotiate,
    /// The driver's started process providers, each its `Process`
    /// descriptor and transport.
    pub providers: Vec<Engine>,
    /// The run's starting registry and FSpec FR-462 provider limits (FR-964).
    pub options: &'a ProviderOptions,
}

/// Driver callback for preparing the request's typed monitor target.
pub type TargetPreparer<'a> = dyn FnMut(
        &fsl_package::CheckedPackage,
        &fsl_replay::MonitorTarget,
        &CommandLimits,
    ) -> std::result::Result<(), Box<RunCause>>
    + 'a;

/// Caller limits and the driver handoff for a monitor target.
pub struct MonitorPreparation<'a> {
    caller: &'a CommandLimits,
    target_preparer: &'a mut TargetPreparer<'a>,
}

/// Admit the shape of an executable batch request without reading dependencies
/// or starting a monitor. Qualification uses the command owner's strict reader
/// to distinguish a nonfunction batch from a malformed parity input.
///
/// # Errors
/// Returns the monitor request's ordinary intake refusal for a malformed
/// envelope, missing batch members or invalid typed request fields.
#[implements("FR-563-AC-22")]
pub fn validate_batch_request(bytes: &[u8]) -> std::result::Result<(), Box<RunError>> {
    super::request_shape::admit(super::request_shape::Family::Run, bytes)
        .and_then(|_| super::request::<wire::MonitorRequest>(bytes).map(drop))
        .map_err(|cause| RunError::unlocated(fsl_replay::Operation::Monitor, cause))
}

impl<'a> MonitorPreparation<'a> {
    /// Construct the preparation handoff for one monitor request.
    pub fn new(caller: &'a CommandLimits, target_preparer: &'a mut TargetPreparer<'a>) -> Self {
        Self {
            caller,
            target_preparer,
        }
    }
}

/// FR-644: run the `native-monitor/1` request at `path` over `records`,
/// handing each event to `sink` before the next record is read. It writes
/// nothing to the process streams.
///
/// FR-635 "One rule for every provider-routing entry": the registry is
/// built from `routing.options.engine_set` (FR-964) and `routing`'s providers,
/// under its provider limits, before the request is read. The default engine
/// set starts with `Engines::fsl()`. The request's `items`, and
/// never its monitored `clauses`, settle over that registry as
/// `analyze_with_providers` settles them, negotiated by `routing`'s
/// negotiator under `cancel`, after the program compiles and before the
/// first record is read; the summary then carries their records and the
/// registry. A request without `items` calls neither the negotiator nor any
/// provider.
///
/// `caller` carries the monitor limits. FSL applies the stage settings, the
/// window and the retention bounds. It also carries the plan preparation
/// work and storage allowances ([`CommandLimits::preparation`]) to the
/// driver; the driver enforces them in its own monitor plan preparation.
///
/// # Errors
///
/// `invalid-request` naming `limits` when `caller` was built for another
/// operation, before any work.
///
/// `invalid-request` naming `providers` when a provider repeats a registered
/// `BackendId`, before the request is read; the command-error envelope's
/// cause for a request-file defect, a compile refusal, a whole-request item
/// refusal (FR-624), an `open` or `resume` refusal, before any record is
/// read.
pub fn monitor<'a>(
    path: &'a Path,
    records: impl Iterator<Item = std::io::Result<Vec<u8>>>,
    sink: &'a mut dyn FnMut(&MonitorEvent),
    routing: MonitorProviders<'a>,
    limits: RunLimits,
    caller: &'a CommandLimits,
    cancel: &'a Cancel,
) -> std::result::Result<MonitorSummary, Box<RunError>> {
    monitor_inner(MonitorExecution {
        path,
        records,
        sink,
        routing,
        limits,
        caller,
        cancel,
        target_preparer: None,
    })
}

/// Run a monitor request with the driver's typed target-preparation handoff.
/// The callback receives the checked package, request target and caller
/// limits before any trace records are read; the driver owns deriving and
/// preparing its timed plan under those limits.
#[implements("FR-255-AC-24")]
pub fn monitor_with_target_preparer<'a>(
    path: &'a Path,
    records: impl Iterator<Item = std::io::Result<Vec<u8>>>,
    sink: &'a mut dyn FnMut(&MonitorEvent),
    routing: MonitorProviders<'a>,
    limits: RunLimits,
    preparation: MonitorPreparation<'a>,
    cancel: &'a Cancel,
) -> std::result::Result<MonitorSummary, Box<RunError>> {
    let MonitorPreparation {
        caller,
        target_preparer,
    } = preparation;
    monitor_inner(MonitorExecution {
        path,
        records,
        sink,
        routing,
        limits,
        caller,
        cancel,
        target_preparer: Some(target_preparer),
    })
}

struct MonitorExecution<'a, 'prepare, InputRecords> {
    path: &'a Path,
    records: InputRecords,
    sink: &'a mut dyn FnMut(&MonitorEvent),
    routing: MonitorProviders<'a>,
    limits: RunLimits,
    caller: &'a CommandLimits,
    cancel: &'a Cancel,
    target_preparer: Option<&'prepare mut TargetPreparer<'prepare>>,
}

#[implements("FR-287-AC-15")]
fn monitor_inner<InputRecords>(
    execution: MonitorExecution<'_, '_, InputRecords>,
) -> std::result::Result<MonitorSummary, Box<RunError>>
where
    InputRecords: Iterator<Item = std::io::Result<Vec<u8>>>,
{
    deadline::with_route_deadline(
        execution.cancel,
        std::time::Duration::from_millis(
            execution.limits.deadline_ms(execution.caller.deadline_ms()),
        ),
        |opening| monitor_open(execution, opening),
    )
}

fn monitor_open<InputRecords>(
    execution: MonitorExecution<'_, '_, InputRecords>,
    opening: &RouteDeadline<'_>,
) -> std::result::Result<MonitorSummary, Box<RunError>>
where
    InputRecords: Iterator<Item = std::io::Result<Vec<u8>>>,
{
    let MonitorExecution {
        path,
        records,
        sink,
        routing,
        limits,
        caller,
        cancel,
        target_preparer,
    } = execution;
    let MonitorProviders {
        negotiate,
        providers,
        options,
    } = routing;
    super::poll_input_cancel(cancel, path)
        .map_err(|cause| RunError::unlocated(fsl_replay::Operation::Monitor, cause))?;
    caller
        .require(super::limits::LimitedOperation::Monitor)
        .map_err(|mismatch| {
            Box::new(RunError::new(
                fsl_replay::Operation::Monitor,
                invalid("limits", mismatch.to_string()),
                crate::Sources::default(),
            ))
        })?;
    let engines = super::analyze::engines_with(providers, options).map_err(|cause| {
        Box::new(RunError::new(
            fsl_replay::Operation::Monitor,
            cause,
            crate::Sources::default(),
        ))
    })?;
    let settle = Settle {
        ledger: &fsl_analyze::analyze::document::SettledLedger::default(),
        stopped: None,
        negotiator: std::cell::RefCell::new(negotiate),
        engines: &engines,
        cancel,
        deadline: Some(opening),
    };
    let operation = fsl_replay::Operation::Monitor;
    super::with_request_limits(
        operation,
        path,
        limits.request_bytes,
        cancel,
        |directory, bytes| {
            super::request_shape::admit(super::request_shape::Family::Monitor, bytes)?;
            opening.shorten(deadline::request_milliseconds(bytes)?);
            drive(
                DriveRequest {
                    directory,
                    bytes,
                    dependent_bytes: limits.dependent_bytes,
                    caller,
                    overrides: &RequestOverrides::default(),
                    deadline: opening,
                },
                Records::Stream(Box::new(records.map(|line| {
                    line.map_err(|error| RunCause::Io {
                        path: path.to_path_buf(),
                        error,
                    })
                }))),
                sink,
                &settle,
                cancel,
                target_preparer,
            )
        },
    )
}

/// FR-644 batch form: a `native-monitor/1` request whose `records` file is the
/// whole stream, run to its end as one `filament.monitor-run/1` document. Its
/// `items` settle through the run's registry and negotiator (`settle`).
#[implements("FR-350-AC-86", "FR-644-AC-37")]
pub(super) fn run_bytes(
    directory: &Path,
    bytes: &[u8],
    dependent_bytes: usize,
    overrides: &RequestOverrides<'_>,
    settle: &Settle<'_, '_>,
    deadline: &RouteDeadline<'_>,
) -> Result<RunResult> {
    deadline.poll();
    super::poll_cancel(settle.cancel)?;
    let caller = super::overrides::command_limits(
        super::overrides::RunRoute::Monitor,
        CommandLimits::monitor(MonitorPreparationLimits {
            work: u64::MAX,
            storage: u64::MAX,
        }),
        overrides,
    )?;
    let mut events = Vec::new();
    let summary = drive(
        DriveRequest {
            directory,
            bytes,
            dependent_bytes,
            caller: &caller,
            overrides,
            deadline,
        },
        Records::Batch,
        &mut |event| events.push(event.as_value().clone()),
        settle,
        settle.cancel,
        None,
    )?;
    Ok(RunResult {
        exit_code: summary.exit_code,
        value: NativeResult::monitor_document(
            json!({
                "format": RUN_FORMAT,
                "events": events,
                "summary": summary.value,
            }),
            summary.route,
        ),
        outcome: Some(summary.outcome),
        requirements: None,
        sources: crate::Sources::default(),
    })
}

/// Whether `bytes` is an envelope of the `native-monitor/1` format.
pub(super) fn is_monitor_request(bytes: &[u8]) -> bool {
    #[derive(serde::Deserialize)]
    struct Peek {
        format: String,
    }
    serde_json::from_slice::<Peek>(bytes).is_ok_and(|peek| {
        peek.format == fsl_foundation::wire_format::WireFormat::MonitorRequest.as_str()
    })
}

#[cfg(test)]
mod tests {
    use super::severity_exit;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-255-AC-83")]
    fn native_execution_limits_omitted_at_routed_monitor_request_boundary() {
        use super::*;
        use fsl_foundation::native_execution_limits::{
            NativeExecutionLimit, NativeExecutionLimitsV1,
        };

        let mut request = serde_json::from_value(json!({
            "models": [],
            "program": {"source": {
                "file": "unit.native",
                "authority": "test",
                "identity": "test:unit",
                "document": "Unit",
                "formal_revision": 1
            }},
            "items": [{"claim": "Safe"}]
        }))
        .unwrap();
        let directory = tempfile::tempdir().unwrap();
        let mut intake = super::super::intake(directory.path(), FileCounts::default()).unwrap();
        let caller = CommandLimits::monitor(MonitorPreparationLimits {
            work: 16_777_216,
            storage: 268_435_456,
        });
        let routed = read_routed(
            &mut intake,
            &mut request,
            &caller,
            false,
            false,
            fsl_foundation::evidence::EvidenceMode::default(),
        )
        .expect("routed monitor item request builds")
        .expect("the request includes a routed item");
        let engines = routed.limits.engines;
        assert!(NativeExecutionLimit::SETTINGS
            .iter()
            .all(|setting| engines.get(*setting).is_none()));
        assert_eq!(
            engines.native_execution_limits(),
            NativeExecutionLimitsV1 {
                candidate_tile_rows: 4096,
                candidate_tile_bytes: 268435456,
                staged_output_slots: 1024,
                staged_output_bytes: 268435456,
                merge_workspace_bytes: 67108864,
                parent_task_descriptors: 512,
            },
        );
    }

    #[test]
    #[trace("FR-644-AC-37")]
    fn batch_records_each_inherit_the_full_finite_window() {
        use super::*;
        use std::sync::{
            atomic::{AtomicU64, Ordering},
            Arc,
        };
        use std::time::Duration;

        struct NoNegotiation;
        impl Negotiate for NoNegotiation {
            fn negotiate(
                &mut self,
                _: &fsl_analyze::analyze::ClaimItem,
                _: &fsl_route::CandidateOutcome,
                _bounds: &filament_exact::Bounds,
                _storage: &filament_exact::StorageBudget,
                _cancel: &filament_exact::Cancel,
            ) -> std::result::Result<
                (
                    fsl_route::routing::RouteDisposition,
                    Option<fsl_analyze::analyze::DispositionDiagnostic>,
                ),
                filament_exact::Stop,
            > {
                panic!("monitor has no routed items")
            }
        }

        let directory = tempfile::tempdir().unwrap();
        std::fs::write(
            directory.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile i = \"filament.temporal.infinite-trace/v1\";\n\
             record Reading { level: Int[0, 9]; }\n\
             temporal Reaches using i over (r: Reading) clock \"steps\" on origin { eventually holds(r.level = 2) }\n",
        ).unwrap();
        std::fs::write(
            directory.path().join("records.jsonl"),
            concat!(
                "{\"unknown\":true}\n",
                "{\"unknown\":true}\n",
                "{\"observation\":{\"sample\":{\"level\":{\"integer\":\"2\"}}}}\n",
                "{\"end\":true}\n",
            ),
        )
        .unwrap();
        let bytes = serde_json::to_vec(&json!({"format":"native-monitor/1","request": {
            "models":[], "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "clauses":[{"name":"Reaches"}], "trace":{"kind":"finite"},
            "records":"records.jsonl", "deadline_ms":100
        }})).unwrap();
        let caller = CommandLimits::monitor(MonitorPreparationLimits {
            work: 16_777_216,
            storage: 268_435_456,
        });
        let cancel = Cancel::new();
        let engines =
            super::super::analyze::engines_with(Vec::new(), &ProviderOptions::default()).unwrap();
        let mut negotiator = NoNegotiation;
        let settle = Settle {
            ledger: &fsl_analyze::analyze::document::SettledLedger::default(),
            stopped: None,
            negotiator: std::cell::RefCell::new(&mut negotiator),
            engines: &engines,
            cancel: &cancel,
            deadline: None,
        };
        let elapsed = Arc::new(AtomicU64::new(0));
        let now = elapsed.clone();
        let mut events = Vec::new();
        let summary = deadline::with_fake_now(
            Arc::new(move |_| Duration::from_millis(now.load(Ordering::Relaxed))),
            || {
                deadline::with_route_deadline(&cancel, Duration::from_millis(100), |opening| {
                    drive(
                        DriveRequest {
                            directory: directory.path(),
                            bytes: &bytes,
                            dependent_bytes: RunLimits::default().dependent_bytes,
                            caller: &caller,
                            overrides: &RequestOverrides::default(),
                            deadline: opening,
                        },
                        Records::Batch,
                        &mut |event| {
                            events.push(event.as_value().clone());
                            elapsed.fetch_add(60, Ordering::Relaxed);
                        },
                        &settle,
                        &cancel,
                        None,
                    )
                })
            },
        )
        .unwrap();
        assert!(elapsed.load(Ordering::Relaxed) > 100);
        assert_eq!(cancel.cause(), None);
        assert_eq!(summary.as_value()["records"], 4, "{summary:?}");
        assert_eq!(summary.as_value()["refused"], 2);
        assert_eq!(summary.as_value()["checking"], "not-checked");
        assert!(
            events.iter().any(|event| event["settled"] == true),
            "{events:?}"
        );
        assert!(
            events
                .iter()
                .all(|event| event["checking"] == "not-checked"),
            "{events:?}"
        );
    }

    // The handle can trip between the stream's last cause() and finish's
    // own cancellation check. Feed that exact stop to the command adapter.
    #[test]
    #[trace("FR-285-AC-3")]
    fn cancellation_at_monitor_finish_is_incomplete() {
        use filament_exact::CancelCause;
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let failure = super::cause_of(super::StageFailure::Cancelled(cause));
            let error = super::RunError::new(
                fsl_replay::Operation::Monitor,
                failure,
                crate::Sources::default(),
            );
            let outcome = error.outcome_document();
            let value = error.value().unwrap();
            assert_eq!(outcome.category().exit_code(), 22);
            assert_eq!(value["code"], "cancelled", "exit 22 {value}");
            assert_eq!(outcome.diagnostics()[0].code(), "cancelled");
            assert_eq!(outcome.operation(), fsl_replay::Operation::Monitor);
            assert_eq!(
                outcome.diagnostics()[0].cause(),
                Some(super::cancel_cause(cause))
            );
        }
    }

    #[test]
    #[trace("FR-286-AC-20", "FR-644-AC-8")]
    fn source_emitter_cancellation_maps_to_emit_without_remapping_analysis_stops() {
        use super::{monitor_settlement_cause, RunCause};
        use filament_exact::{CancelCause, Stop};
        use fsl_analyze::analyze::GraphUnavailable;
        use fsl_package::EmitRefusal;

        let emitter = RunCause::AnalyzeEmission(GraphUnavailable::EmitRefused(Box::new(
            EmitRefusal::Cancelled {
                cause: CancelCause::Requested,
            },
        )));
        assert!(matches!(
            monitor_settlement_cause(emitter),
            RunCause::MonitorEmissionStop {
                stop: Stop::Cancelled {
                    cause: CancelCause::Requested,
                }
            }
        ));

        let analysis = RunCause::NativeStop(Stop::Cancelled {
            cause: CancelCause::Requested,
        });
        assert!(matches!(
            monitor_settlement_cause(analysis),
            RunCause::NativeStop(Stop::Cancelled {
                cause: CancelCause::Requested,
            })
        ));
    }

    #[trace("TC-769", "FR-285-AC-2")]
    #[test]
    fn monitor_exit_uses_the_catalog_severity_order() {
        for (codes, expected) in [([10, 22], 22), ([20, 21], 20)] {
            assert_eq!(severity_exit(codes.into_iter()), expected);
            assert_eq!(severity_exit(codes.into_iter().rev()), expected);
        }
    }
}
