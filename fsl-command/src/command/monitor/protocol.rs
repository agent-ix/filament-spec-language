// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-644 "Protocol obligations": the monitor command over a `protocol`
//! request streams recording records through one carried protocol session
//! and decides them as FR-895 does. The stream settles through the package
//! run's own FR-896 recording-mode `global-conformance` item over the
//! stream's recording, so its terminal is the finite item's.

use filament_exact::Cancel;
use fsl_analyze::analyze::document::{
    admitted_analysis_read, with_admitted_package_protocol_monitor, AdmittedProtocolMonitor,
    ItemSelection, SubjectSelection,
};
use fsl_analyze::protocol_analysis::monitor_session::{
    ProtocolEvent, ProtocolMonitor, ProtocolMonitorLimits, ProtocolMonitorOpen, ProtocolRecord,
    ProtocolSummary,
};
use fsl_analyze::protocol_analysis::recording::RecordingRefusal;
use fsl_replay::{InconclusiveCause, TerminalValue};
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::{cancel_cause, invalid, MonitorEvent, MonitorSummary, EVENT_FORMAT, SUMMARY_FORMAT};
use crate::command::analyze::deadline::{DeadlineCheckpoint, RouteDeadline};
use crate::command::analyze::{
    over_admitted_package, package_run_cause, AdmittedAttempt, RoutedItems,
};
use crate::command::settle::Settle;
use crate::command::wire;
use crate::command::{Result, RunCause};

/// What a protocol stream needs besides its records.
pub(super) struct Open<'a, 'n> {
    pub(super) protocol: wire::MonitorProtocolWire,
    pub(super) package: &'a fsl_package::CheckedPackage,
    pub(super) packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    pub(super) selections: &'a [fsl_package_base::TemporalClockSelection],
    pub(super) catalog: &'a fsl_semantics::library::bundle::DefinitionCatalog,
    /// The request's `documents`, read as FR-620 reads them.
    pub(super) documents: DocumentProvision,
    /// The request's FR-1033 `subject`, read as FR-620 reads it.
    pub(super) subject: SubjectSelection,
    /// Whether this request enables independently checked evidence.
    pub(super) evidence_mode: fsl_foundation::evidence::EvidenceMode,
    pub(super) caller: &'a crate::command::limits::CommandLimits,
    pub(super) settle: &'a Settle<'n, 'a>,
}

/// The members a protocol request does not read: the temporal request's.
#[implements("FR-644-AC-26")]
pub(super) fn refuse_temporal_members(request: &wire::MonitorRequest) -> Result<()> {
    let present = [
        ("clauses", request.clauses.is_some()),
        ("trace", request.trace.is_some()),
        ("ledger", request.ledger.is_some()),
        ("state", request.state.is_some()),
        ("target", request.target.is_some()),
        ("observations", request.observations.is_some()),
        ("items", request.items.is_some()),
        ("require_certified", request.require_certified.is_some()),
    ];
    match present.iter().find(|(_, present)| *present) {
        Some((member, _)) => Err(invalid(member, "is not read beside protocol")),
        None => Ok(()),
    }
}

/// One record of the stream, read.
enum Record {
    Observation {
        observation: Value,
        correlates: Option<usize>,
    },
    Closure {
        closure: Value,
        lifecycle: Option<Value>,
    },
    End,
}

/// A record the stream refuses without stepping the session.
struct Declined {
    member: &'static str,
    message: String,
    /// The raw line's byte count over `observation.input_bytes`: the record
    /// is refused `stage_limit_exceeded` naming that setting (FR-895-AC-69).
    over: Option<(u64, u64)>,
}

#[implements("FR-644-AC-32")]
fn read_record(line: &[u8], bound: u64) -> std::result::Result<Record, Declined> {
    let declined = |member, message: &str| Declined {
        member,
        message: message.to_owned(),
        over: None,
    };
    let actual = u64::try_from(line.len()).unwrap_or(u64::MAX);
    if actual > bound {
        return Err(Declined {
            member: "record",
            message: format!(
                "the record has {actual} bytes, over the bound {bound} of observation.input_bytes"
            ),
            over: Some((bound, actual)),
        });
    }
    // Inspect raw names before Value can discard a duplicate.
    if let Err(filament_canonical::ReadError::DuplicateName { .. }) =
        filament_canonical::read(line, bound)
    {
        return Err(declined("record", "has a duplicate JSON member"));
    }
    let Ok(Value::Object(mut members)) = serde_json::from_slice::<Value>(line) else {
        return Err(declined("record", "is a JSON object"));
    };
    for member in ["checkpoint", "progress", "through"] {
        if members.contains_key(member) {
            return Err(declined(member, "is not read by a protocol stream"));
        }
    }
    // Exactly one record: any member beside its own is refused.
    let one = |record: Record, members: serde_json::Map<String, Value>| match members.keys().next()
    {
        Some(extra) => Err(Declined {
            member: "record",
            message: format!("`{extra}` is not a member of this record"),
            over: None,
        }),
        None => Ok(record),
    };
    // `end` is admitted only as `{"end": true}`; its value is read before
    // the key leaves the record, so an `end` of any other value is refused.
    if let Some(end) = members.remove("end") {
        if end != Value::Bool(true) {
            return Err(declined("end", "is true"));
        }
        return one(Record::End, members);
    }
    if let Some(closure) = members.remove("closure") {
        let lifecycle = members.remove("lifecycle");
        return one(Record::Closure { closure, lifecycle }, members);
    }
    let Some(observation) = members.remove("observation") else {
        return Err(declined(
            "record",
            "is an observation, a closure or the end of the stream",
        ));
    };
    let correlates = match members.remove("correlates") {
        None => None,
        Some(value) => match value.as_u64().and_then(|at| usize::try_from(at).ok()) {
            Some(at) => Some(at),
            None => return Err(declined("correlates", "is a stream index")),
        },
    };
    one(
        Record::Observation {
            observation,
            correlates,
        },
        members,
    )
}

fn event(record: usize, name: &str, settled: bool, body: (&str, Value)) -> Value {
    json!({
        "format": EVENT_FORMAT,
        "checking": "not-checked",
        "record": record,
        "protocol": name,
        "settled": settled,
        body.0: body.1,
    })
}

fn refusal_body(cause: &str, member: &str, message: String) -> Value {
    json!({
        "stage": "request",
        "category": "refusal",
        "cause": cause,
        "member": member,
        "message": message,
    })
}

/// The refusal body of a record the stream declined before stepping: an
/// oversized raw line is FR-255's `stage_limit_exceeded` naming
/// `observation.input_bytes`, any other an `invalid-request`.
#[implements("FR-895-AC-69", "FR-644-AC-32")]
fn declined_body(declined: Declined) -> Value {
    let Some((bound, actual)) = declined.over else {
        return refusal_body("invalid-request", declined.member, declined.message);
    };
    let mut body = refusal_body("stage_limit_exceeded", declined.member, declined.message);
    if let Some(members) = body.as_object_mut() {
        members.insert("setting".to_owned(), json!("observation.input_bytes"));
        members.insert("bound".to_owned(), json!(bound));
        members.insert("actual".to_owned(), json!(actual));
    }
    body
}

fn member_of(refusal: &RecordingRefusal) -> String {
    refusal
        .pointer()
        .map(|pointer| pointer.trim_start_matches('/'))
        .filter(|member| !member.is_empty())
        .unwrap_or("observation")
        .to_owned()
}

fn limit_value(limit: &fsl_analyze::protocol_analysis::recording::SessionLimit) -> Value {
    json!({"limit": limit.limit, "value": limit.value, "setting": limit.setting})
}

fn terminal_value(summary: &ProtocolSummary<'_>) -> Value {
    match summary.terminal.value() {
        TerminalValue::Proved { certification, .. } => {
            json!({"result": "proved", "certification": certification.as_str()})
        }
        TerminalValue::Refuted => json!({"result": "refuted"}),
        TerminalValue::Inconclusive(cause) => {
            let cause = match cause {
                InconclusiveCause::OpenHistory => "open-history",
                other => other.as_str(),
            };
            json!({"result": "inconclusive", "cause": cause})
        }
        TerminalValue::Incomplete(cause) => {
            json!({"result": "incomplete", "cause": cause.as_str()})
        }
        TerminalValue::Declined { cause, .. } => {
            json!({"result": "declined", "cause": cause.as_str()})
        }
        _ => json!({"result": "incomplete", "cause": "failed"}),
    }
}

/// The run's one item: FR-896's recording-mode `global-conformance` item over
/// the selected protocol, with the request's recording selection members.
#[implements("FR-644-AC-28", "FR-644-AC-36")]
fn recording_item(protocol: &wire::MonitorProtocolWire) -> ItemSelection {
    ItemSelection {
        claim: Some(protocol.name.clone()),
        kind: Some("global-conformance".to_owned()),
        recording: Some(protocol.recording.clone()),
        assessed_root: protocol.assessed_root.clone(),
        execution_instance: protocol.execution_instance.clone(),
        ..ItemSelection::default()
    }
}

/// Stream `records` through a protocol session over the package run's own
/// model input and settle the stream through the run's recording item.
#[implements("FR-644-AC-27", "FR-644-AC-28", "FR-644-AC-29", "FR-644-AC-32")]
#[implements("FR-644-AC-33", "FR-644-AC-34", "FR-644-AC-35", "FR-644-AC-36")]
pub(super) fn run(
    open: Open<'_, '_>,
    records: Box<dyn Iterator<Item = Result<Vec<u8>>> + '_>,
    sink: &mut dyn FnMut(&MonitorEvent),
    cancel: &Cancel,
    root: &RouteDeadline<'_>,
) -> Result<MonitorSummary> {
    let Open {
        protocol,
        package,
        packages,
        selections,
        catalog,
        documents,
        subject,
        evidence_mode,
        caller,
        settle,
    } = open;
    let mut analyze = crate::command::analyze::analyze_limits(
        &wire::AnalyzeRequestLimitOverrides::default(),
        None,
    );
    caller.apply_to_analyze(&mut analyze);
    let limits = caller.monitor_limits();
    let monitor_limits = ProtocolMonitorLimits {
        retained_positions: limits.retained_positions,
        observation_input_bytes: limits.clause.observation.document_bytes,
    };
    let value = fsl_foundation::value_limits(|setting| {
        caller
            .value_entries()
            .find_map(|(candidate, bound)| (candidate == setting).then_some(bound))
            .or_else(|| setting.default_bound())
            .unwrap_or(0)
    });
    let bounds = fsl_replay_spine::route::route_bounds(value, cancel);
    let mut route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let routed = RoutedItems {
        evidence_mode,
        bounds: route_ctx.bounds().clone(),
        storage: route_ctx.builder().clone(),
        population_paths: Default::default(),
        certification: None,
        documents,
        subject,
        memory: Vec::new(),
        items: Some(vec![recording_item(&protocol)]),
        limits: analyze,
        deadline_ms: None,
        invocation: None,
        source_observation: None,
        request: Vec::new(),
    };
    let name = protocol.name.clone();
    let read = admitted_analysis_read(package, selections, packages, &routed.limits, settle.cancel)
        .map_err(|refusal| {
            super::super::analyze::analyze_document_cause(
                fsl_analyze::analyze::document::AnalyzeDocumentError::from(refusal),
            )
        })?;
    let attempt = over_admitted_package(
        package,
        packages,
        catalog,
        &routed,
        settle,
        &mut route_ctx,
        read,
        |run, _, route_ctx| {
            let package_name = run.package.package().name().to_owned();
            let streamed = with_admitted_package_protocol_monitor(
                run,
                &mut *settle.negotiator(),
                settle.cancel,
                |admitted| {
                    stream_admitted(
                        admitted,
                        &protocol,
                        monitor_limits,
                        records,
                        sink,
                        cancel,
                        root,
                        route_ctx,
                    )
                },
            );
            AdmittedAttempt::Settled(match streamed {
                Ok(summary) => summary,
                Err(failure) => Err(package_run_cause(failure, &package_name, route_ctx)),
            })
        },
    );
    match attempt {
        AdmittedAttempt::Settled(summary) => summary,
        // FR-644-AC-35: a protocol stream never falls back to the source route.
        AdmittedAttempt::Fallback(_) => Err(invalid(
            "protocol",
            format!("package-not-emitted: the program's package does not carry `{name}`"),
        )),
    }
}

/// Open the stream over the admitted run's model input, stream the records,
/// then settle: through the run's recording item unless a retention limit
/// settled the stream or it was cancelled.
#[implements("FR-644-AC-34", "FR-644-AC-35")]
fn stream_admitted(
    admitted: AdmittedProtocolMonitor<'_>,
    protocol: &wire::MonitorProtocolWire,
    limits: ProtocolMonitorLimits,
    records: Box<dyn Iterator<Item = Result<Vec<u8>>> + '_>,
    sink: &mut dyn FnMut(&MonitorEvent),
    cancel: &Cancel,
    root: &RouteDeadline<'_>,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<MonitorSummary> {
    let name = protocol.name.as_str();
    let input = admitted.input().ok_or_else(|| {
        invalid(
            "protocol",
            format!("protocol `{name}` is not held by the checked package"),
        )
    })?;
    let request = || ProtocolMonitorOpen {
        protocol: name,
        execution_instance: protocol.execution_instance.clone(),
        limits,
    };
    // A cancellation during open returns its original cause without a stream.
    let mut monitor = match ProtocolMonitor::open(input, request(), ctx) {
        Err(refusal) => {
            if let Some(stop) = prefix_stop(&refusal) {
                return Err(crate::command::ctx_stop(ctx, stop.clone()));
            }
            return Err(invalid("protocol", refusal.to_string()));
        }
        Ok(monitor) => monitor,
    };
    root.poll();
    root.finish_window();
    crate::command::poll_cancel(cancel)?;
    let mut counts = stream(
        &mut monitor,
        name,
        records,
        sink,
        cancel,
        ctx,
        limits.observation_input_bytes,
        root,
    )?;
    let summary = if monitor.summary().limit.is_some() || counts.stopped.is_some() {
        monitor.summary()
    } else {
        let (settled, stopped) = root.next_window().run(|window| {
            let settled = admitted.settle(monitor.recording());
            window.commit_at(DeadlineCheckpoint::ProtocolSettlement);
            (settled, cancel.cause())
        });
        match (settled, stopped) {
            (_, Some(cause)) => {
                counts.stopped = Some(cause);
                monitor.summary()
            }
            (Ok(settled), None) => monitor
                .settled_summary(settled)
                .ok_or(RunCause::AnalyzeFault)?,
            (Err(failure), None) => return Err(package_run_cause(failure, name, ctx)),
        }
    };
    Ok(written(&summary, name, &counts))
}

/// The kernel stop that prevented the record or open from completing.
fn prefix_stop(refusal: &RecordingRefusal) -> Option<&filament_exact::Stop> {
    match refusal.native_prefix() {
        Some(fsl_replay::NativeProtocolPrefixRefusal::Stopped { stop, .. }) => Some(stop),
        _ => None,
    }
}

/// What a stream read.
struct Counts {
    read: u64,
    refused: u64,
    /// Records the monitor took, its end record not counted.
    admitted: u64,
    stopped: Option<filament_exact::CancelCause>,
}

#[implements("FR-644-AC-32", "FR-644-AC-34", "FR-895-AC-69")]
#[implements("FR-644-AC-27")]
fn stream(
    monitor: &mut ProtocolMonitor<'_, '_>,
    name: &str,
    records: Box<dyn Iterator<Item = Result<Vec<u8>>> + '_>,
    sink: &mut dyn FnMut(&MonitorEvent),
    cancel: &Cancel,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
    bound: u64,
    root: &RouteDeadline<'_>,
) -> Result<Counts> {
    let mut emit = |value: Value| sink(&MonitorEvent { value });
    let mut read = 0_u64;
    let mut refused = 0_u64;
    let mut admitted = 0_u64;
    let mut stopped = None;
    let mut records = records.enumerate();
    loop {
        if let Some(cause) = cancel.cause() {
            stopped = Some(cause);
            break;
        }
        let Some((index, line)) = records.next() else {
            stopped = cancel.cause();
            break;
        };
        // An unreadable record is an I/O failure of the stream, not a refusal.
        let line = line?;
        let keep_reading = root.next_window().run(|window| -> Result<bool> {
            // FR-853: a record fetched after the handle fired is neither stepped
            // nor refused.
            if let Some(cause) = cancel.cause() {
                stopped = Some(cause);
                return Ok(false);
            }
            let decoded = read_record(&line, bound);
            window.poll();
            if let Some(cause) = cancel.cause() {
                stopped = Some(cause);
                return Ok(false);
            }
            let record = match decoded {
                Ok(Record::End) => {
                    window.commit_at(DeadlineCheckpoint::ProtocolRecord(index));
                    if let Some(cause) = cancel.cause() {
                        stopped = Some(cause);
                        return Ok(false);
                    }
                    read = read.saturating_add(1);
                    return Ok(false);
                }
                Ok(Record::Observation {
                    observation,
                    correlates,
                }) => ProtocolRecord::Observation {
                    observation,
                    correlates,
                },
                Ok(Record::Closure { closure, lifecycle }) => {
                    ProtocolRecord::Closure { closure, lifecycle }
                }
                Err(declined) => {
                    window.commit_at(DeadlineCheckpoint::ProtocolRecord(index));
                    if let Some(cause) = cancel.cause() {
                        stopped = Some(cause);
                        return Ok(false);
                    }
                    read = read.saturating_add(1);
                    refused = refused.saturating_add(1);
                    emit(event(
                        index,
                        name,
                        false,
                        ("refusal", declined_body(declined)),
                    ));
                    return Ok(true);
                }
            };
            match monitor.step_with_checkpoint(
                record,
                &|| {
                    window.commit_at(DeadlineCheckpoint::ProtocolRecord(index));
                },
                ctx,
            ) {
                Ok(events) => {
                    read = read.saturating_add(1);
                    admitted = admitted.saturating_add(1);
                    // FR-895-AC-69: the retention limit settles the stream; the
                    // command reads no later record.
                    let settled = events
                        .iter()
                        .any(|changed| matches!(changed, ProtocolEvent::Limit { .. }));
                    for changed in events {
                        emit(match changed {
                            ProtocolEvent::Row {
                                wire_changed: false,
                                ..
                            } => continue,
                            ProtocolEvent::Row { row, settled, .. } => event(
                                index,
                                name,
                                settled,
                                (
                                    "row",
                                    serde_json::to_value(row.as_ref()).unwrap_or(Value::Null),
                                ),
                            ),
                            ProtocolEvent::Limit { limit } => {
                                event(index, name, true, ("limit", limit_value(&limit)))
                            }
                        });
                    }
                    if settled {
                        return Ok(false);
                    }
                }
                Err(refusal) => {
                    if let Some(stop) = prefix_stop(&refusal) {
                        if let filament_exact::Stop::Cancelled { cause } = stop {
                            stopped = Some(*cause);
                            return Ok(false);
                        }
                        return Err(crate::command::ctx_stop(ctx, stop.clone()));
                    }
                    window.commit_at(DeadlineCheckpoint::ProtocolRecord(index));
                    if let Some(cause) = cancel.cause() {
                        stopped = Some(cause);
                        return Ok(false);
                    }
                    read = read.saturating_add(1);
                    refused = refused.saturating_add(1);
                    emit(event(
                        index,
                        name,
                        false,
                        (
                            "refusal",
                            refusal_body(
                                if refusal.is_limit() {
                                    "stage_limit_exceeded"
                                } else {
                                    refusal.code().cause()
                                },
                                &member_of(&refusal),
                                refusal.to_string(),
                            ),
                        ),
                    ));
                }
            }
            Ok(true)
        })?;
        if !keep_reading {
            break;
        }
    }
    Ok(Counts {
        read,
        refused,
        admitted,
        stopped,
    })
}

#[implements("FR-644-AC-28", "FR-644-AC-34")]
fn written(summary: &ProtocolSummary<'_>, name: &str, counts: &Counts) -> MonitorSummary {
    let mut protocol = json!({
        "name": name,
        "closure": summary.assessment.closure().state,
        "global": summary.assessment.global(),
        "obligations": summary.assessment.obligations(),
        "terminal": terminal_value(summary),
    });
    if let Some(members) = protocol.as_object_mut() {
        if let Some(limit) = &summary.limit {
            members.insert("limit".to_owned(), limit_value(limit));
        }
        if let Some(item) = summary.item {
            members.insert("item".to_owned(), item.clone());
        }
    }
    let mut value = json!({
        "format": SUMMARY_FORMAT,
        "checking": "not-checked",
        "protocol": protocol,
        "records": counts.read,
        "refused": counts.refused,
    });
    if let (Some(cause), Some(members)) = (counts.stopped, value.as_object_mut()) {
        members.insert("cancelled".to_owned(), json!(cancel_cause(cause)));
    }
    let category = summary.terminal.value().category();
    MonitorSummary {
        value,
        route: None,
        outcome: fsl_replay::OutcomeDocument::new(
            fsl_replay::Operation::Monitor,
            Some(fsl_replay::OutcomeStage::S6a),
            category,
        ),
        exit_code: super::severity_exit(
            std::iter::once(category.exit_code())
                .chain(super::nothing_admitted(counts.refused, counts.admitted)),
        ),
    }
}
