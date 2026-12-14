// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-644 "Protocol obligations": the monitor command over a `protocol`
//! request streams recording records through one carried protocol session
//! and decides them as FR-895 does.

use filament_exact::Cancel;
use fsl_analyze::analyze::document::ProtocolMonitorAdmission;
use fsl_analyze::protocol_analysis::monitor_session::{
    ProtocolEvent, ProtocolMonitor, ProtocolMonitorLimits, ProtocolMonitorOpen, ProtocolRecord,
    ProtocolSummary,
};
use fsl_analyze::protocol_analysis::recording::RecordingRefusal;
use fsl_replay::{InconclusiveCause, TerminalValue};
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::{cancel_cause, invalid, MonitorEvent, MonitorSummary, EVENT_FORMAT, SUMMARY_FORMAT};
use crate::command::wire;
use crate::command::Result;

/// What a protocol stream needs besides the checked package.
pub(super) struct Open<'a> {
    pub(super) protocol: wire::MonitorProtocolWire,
    pub(super) package: &'a fsl_package::CheckedPackage,
    pub(super) packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    pub(super) selections: &'a [fsl_package_base::TemporalClockSelection],
    pub(super) caller: &'a crate::command::limits::CommandLimits,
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
        ("subject", request.subject.is_some()),
        ("documents", !request.documents.is_empty()),
        ("deadline_ms", request.deadline_ms.is_some()),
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
}

#[implements("FR-644-AC-35")]
fn read_record(line: &[u8], bound: u64) -> std::result::Result<Record, Declined> {
    let declined = |member, message: &str| Declined {
        member,
        message: message.to_owned(),
    };
    if u64::try_from(line.len()).map_or(true, |length| length > bound) {
        return Err(declined("record", "exceeds the observation input byte bound"));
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
            return Err(declined(
                match member {
                    "checkpoint" => "checkpoint",
                    "progress" => "progress",
                    _ => "through",
                },
                "is not read by a protocol stream",
            ));
        }
    }
    // Exactly one record: any member beside its own is refused.
    let one = |record: Record, members: serde_json::Map<String, Value>| match members
        .keys()
        .next()
    {
        Some(extra) => Err(Declined {
            member: "record",
            message: format!("`{extra}` is not a member of this record"),
        }),
        None => Ok(record),
    };
    if members.remove("end") == Some(Value::Bool(true)) {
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

fn terminal_value(summary: &ProtocolSummary) -> Value {
    match summary.terminal.value() {
        TerminalValue::Proved { .. } => json!({"result": "proved", "certification": "uncertified"}),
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

/// Stream `records` through a protocol session over the admitted package and
/// return the summary.
#[implements("FR-644-AC-27", "FR-644-AC-28", "FR-644-AC-29", "FR-644-AC-32")]
#[implements("FR-644-AC-33", "FR-644-AC-34", "FR-644-AC-35")]
pub(super) fn run(
    open: Open<'_>,
    records: Box<dyn Iterator<Item = Result<Vec<u8>>> + '_>,
    sink: &mut dyn FnMut(&MonitorEvent),
    cancel: &Cancel,
) -> Result<MonitorSummary> {
    let Open {
        protocol,
        package,
        packages,
        selections,
        caller,
    } = open;
    let mut analyze = crate::command::analyze::analyze_limits(
        &wire::AnalyzeRequestLimitOverrides::default(),
        None,
    );
    caller.apply_to_analyze(&mut analyze);
    let limits = caller.monitor_limits();
    let monitor_limits = ProtocolMonitorLimits {
        retained_positions: limits.retained_positions,
        observation_input_bytes: limits.observation.document_bytes,
        accounting: limits.accounting,
    };
    let name = protocol.name.clone();
    let package_name = package.checked().package_name().to_owned();
    fsl_analyze::analyze::document::with_admitted_package_protocol_monitor(
        package,
        packages,
        selections,
        &analyze,
        |input| {
            let fresh = Cancel::new();
            let open = |under| {
                ProtocolMonitor::open(
                    input,
                    ProtocolMonitorOpen {
                        protocol: &name,
                        execution_instance: protocol.execution_instance.clone(),
                        limits: monitor_limits,
                    },
                    under,
                )
            };
            // FR-853: a tripped handle still opens the stream, so an open
            // refusal wins over the cancellation; no record is then read.
            let monitor = match open(cancel) {
                Err(refusal) if refusal.native_prefix().is_some() => open(&fresh),
                opened => opened,
            }
            .map_err(|refusal| invalid("protocol", refusal.to_string()))?;
            stream(
                monitor,
                &name,
                records,
                sink,
                cancel,
                monitor_limits.observation_input_bytes,
            )
        },
    )
    .map_err(|failure| match failure {
        ProtocolMonitorAdmission::PackageNotEmitted => invalid(
            "protocol",
            "package-not-emitted: the program's package could not be emitted",
        ),
        ProtocolMonitorAdmission::Supply(refusal) => {
            crate::command::settle::supply_cause(refusal)
        }
        ProtocolMonitorAdmission::Join(refusal) => {
            crate::command::analyze::dependency_join_cause(refusal)
        }
        ProtocolMonitorAdmission::Input(failure) => {
            crate::command::analyze::package_run_cause(failure, &package_name)
        }
    })?
}

fn stream(
    mut monitor: ProtocolMonitor<'_, '_>,
    name: &str,
    records: Box<dyn Iterator<Item = Result<Vec<u8>>> + '_>,
    sink: &mut dyn FnMut(&MonitorEvent),
    cancel: &Cancel,
    bound: u64,
) -> Result<MonitorSummary> {
    let mut emit = |value: Value| sink(&MonitorEvent { value });
    let mut read = 0_u64;
    let mut refused = 0_u64;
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
        let record = match read_record(&line, bound) {
            Ok(Record::End) => {
                read = read.saturating_add(1);
                break;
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
                read = read.saturating_add(1);
                refused = refused.saturating_add(1);
                emit(event(
                    index,
                    name,
                    false,
                    (
                        "refusal",
                        refusal_body("invalid-request", declined.member, declined.message),
                    ),
                ));
                continue;
            }
        };
        match monitor.step(record) {
            Ok(events) => {
                read = read.saturating_add(1);
                for changed in events {
                    emit(match changed {
                        ProtocolEvent::Row { row, settled } => event(
                            index,
                            name,
                            settled,
                            ("row", serde_json::to_value(&row).unwrap_or(Value::Null)),
                        ),
                        ProtocolEvent::Limit { limit } => {
                            event(index, name, true, ("limit", limit_value(&limit)))
                        }
                    });
                }
            }
            Err(refusal) => {
                if let Some(cause) = refusal.native_prefix().and(cancel.cause()) {
                    stopped = Some(cause);
                    break;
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
                            refusal.code().cause(),
                            &member_of(&refusal),
                            refusal.to_string(),
                        ),
                    ),
                ));
            }
        }
    }
    Ok(summary(&monitor, name, read, refused, stopped))
}

#[implements("FR-644-AC-28", "FR-644-AC-34")]
fn summary(
    monitor: &ProtocolMonitor<'_, '_>,
    name: &str,
    read: u64,
    refused: u64,
    stopped: Option<filament_exact::CancelCause>,
) -> MonitorSummary {
    let summary = monitor.summary();
    let mut protocol = json!({
        "name": name,
        "closure": summary.assessment.closure.state,
        "global": summary.assessment.global,
        "obligations": summary.assessment.obligations,
        "terminal": terminal_value(&summary),
    });
    if let (Some(limit), Some(members)) = (&summary.limit, protocol.as_object_mut()) {
        members.insert("limit".to_owned(), limit_value(limit));
    }
    let mut value = json!({
        "format": SUMMARY_FORMAT,
        "protocol": protocol,
        "records": read,
        "refused": refused,
    });
    if let (Some(cause), Some(members)) = (stopped, value.as_object_mut()) {
        members.insert("cancelled".to_owned(), json!(cancel_cause(cause)));
    }
    let category = summary.terminal.value().category();
    MonitorSummary {
        value,
        outcome: fsl_replay::OutcomeDocument::new(
            fsl_replay::Operation::Monitor,
            Some(fsl_replay::OutcomeStage::S6a),
            category,
        ),
        exit_code: category.exit_code(),
    }
}
