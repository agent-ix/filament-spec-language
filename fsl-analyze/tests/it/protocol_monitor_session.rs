// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-895 "Stream assessment": the carried protocol session over the genuine
//! package-route input, against the finite recording assessment of the same
//! evidence.

use filament_exact::{Cancel, CancelCause};
use fsl_analyze::protocol_analysis::monitor_session::{
    ProtocolEvent, ProtocolMonitor, ProtocolMonitorLimits, ProtocolMonitorOpen, ProtocolRecord,
};
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_package, recording_assessment_package_cancellable,
    recording_prefixes_package, RecordingAssessment, RecordingCause, RecordingVerdict,
};
use fsl_eval::simulation::model::ModelCheckInput;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::protocol_recording::package::{flow, with_package_input};
use crate::protocol_recording::{
    complete_observations, compensation_attempt, paid_effect, paid_protocol, paid_recording,
    recording, workflow_key,
};
use crate::protocol_system::Case;

fn local_order() -> Value {
    json!({"Buyer": [0], "Seller": [1, 2, 3]})
}

fn open<'s, 'a>(
    input: &'s ModelCheckInput<'a>,
    name: &'s str,
    cancel: &'s Cancel,
    limits: ProtocolMonitorLimits,
) -> ProtocolMonitor<'s, 'a> {
    ProtocolMonitor::open(
        input,
        ProtocolMonitorOpen {
            protocol: name,
            execution_instance: Some(workflow_key()),
            limits,
        },
        cancel,
    )
    .expect("the session opens over the package route")
}

fn observation(
    monitor: &mut ProtocolMonitor<'_, '_>,
    observation: &Value,
    correlates: Option<usize>,
) -> Result<Vec<ProtocolEvent>, fsl_analyze::protocol_analysis::recording::RecordingRefusal> {
    monitor.step(ProtocolRecord::Observation {
        observation: observation.clone(),
        correlates,
    })
}

fn close(
    monitor: &mut ProtocolMonitor<'_, '_>,
    run: &Value,
) -> Result<Vec<ProtocolEvent>, fsl_analyze::protocol_analysis::recording::RecordingRefusal> {
    monitor.step(ProtocolRecord::Closure {
        closure: run["closure"].clone(),
        lifecycle: None,
    })
}

fn rows(assessment: &RecordingAssessment) -> Value {
    serde_json::to_value(&assessment.obligations).expect("rows serialize")
}

/// Every row with each witness index sent through `map`, sorted.
fn mapped_rows(assessment: &RecordingAssessment, map: &[usize]) -> Vec<String> {
    fn walk(value: &mut Value, map: &[usize]) {
        match value {
            Value::Array(items) => items.iter_mut().for_each(|item| walk(item, map)),
            Value::Object(members) => {
                for (name, member) in members.iter_mut() {
                    if name == "witness" {
                        if let Value::Array(indices) = member {
                            for index in indices.iter_mut() {
                                if let Some(at) = index.as_u64() {
                                    *index = json!(map[at as usize]);
                                }
                            }
                            indices.sort_by_key(|index| index.as_u64());
                        }
                    } else {
                        walk(member, map);
                    }
                }
            }
            _ => {}
        }
    }
    let mut rows: Vec<String> = assessment
        .obligations
        .iter()
        .map(|row| {
            let mut value = serde_json::to_value(row).expect("row serializes");
            walk(&mut value, map);
            value.to_string()
        })
        .collect();
    rows.sort();
    rows
}

/// The rows without their witness indices, for evidence admitted in another
/// causal order than the recording's array order.
fn verdicts(assessment: &RecordingAssessment) -> Vec<(String, Option<String>, String, String)> {
    let mut rows: Vec<_> = assessment
        .obligations
        .iter()
        .map(|row| {
            (
                row.obligation.kind.clone(),
                row.obligation.node.clone(),
                format!("{:?}", row.verdict),
                format!("{:?}", row.cause),
            )
        })
        .map(|(kind, node, verdict, cause)| (kind, node, verdict, cause))
        .collect();
    rows.sort();
    rows
}

fn flow_case() -> Case {
    Case::new(&flow(), &[0])
}

fn the_flow_stream() -> Vec<(Value, Option<usize>)> {
    complete_observations()
        .as_array()
        .expect("observations")
        .iter()
        .enumerate()
        .map(|(index, value)| (value.clone(), (index == 1).then_some(0)))
        .collect()
}

/// Trace: FR-895-AC-64.
#[test]
#[trace("FR-895-AC-64")]
fn a_causal_order_stream_agrees_with_the_finite_prefixes_and_terminal() {
    use fsl_replay::{Certification, TerminalValue};
    let case = flow_case();
    let run = recording(complete_observations(), local_order(), "closed");
    with_package_input(&case, "Flow", |input, _| {
        let bytes = run.to_string();
        let prefixes = recording_prefixes_package(
            input,
            "Flow",
            bytes.as_bytes(),
            Some(&workflow_key()),
            &Default::default(),
        )
        .expect("the finite prefixes");
        let cancel = Cancel::new();
        let mut monitor = open(input, "Flow", &cancel, ProtocolMonitorLimits::default());
        for (index, (value, correlates)) in the_flow_stream().iter().enumerate() {
            observation(&mut monitor, value, *correlates).expect("admitted");
            if index + 1 < prefixes.len() {
                assert_eq!(
                    rows(&monitor.summary().assessment),
                    rows(&prefixes[index]),
                    "rows after admission {index}"
                );
            }
        }
        close(&mut monitor, &run).expect("closure admitted");
        let batch = recording_assessment_package(
            input,
            "Flow",
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
        )
        .expect("the batch assessment");
        let summary = monitor.summary();
        assert_eq!(rows(&summary.assessment), rows(&batch));
        assert_eq!(summary.assessment.global, batch.global);
        assert_eq!(summary.assessment.global.label, "proved");
        // No lifecycle was qualified against a native subject, so the finite item
        // publishes this same incomplete-input decline, never a proof.
        assert!(matches!(
            summary.terminal.value(),
            TerminalValue::Declined {
                cause: fsl_replay::ProofRefusalCause::IncompleteInput,
                ..
            }
        ));
    });
}

/// Trace: FR-895-AC-65.
#[test]
#[trace("FR-895-AC-65")]
fn a_receive_before_its_send_is_refused_for_that_record_and_admitted_after() {
    let case = flow_case();
    // The recording lists the receive first; the stream sends the send first.
    let mut observations = complete_observations();
    observations.as_array_mut().unwrap().swap(0, 1);
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow", "observations": observations,
        "local_order": {"Buyer": [1], "Seller": [0, 2, 3]},
        "correlations": [{"send": 1, "receive": 0}],
        "closure": {"state": "closed", "premises": [
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}]}
    });
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let mut monitor = open(input, "Flow", &cancel, ProtocolMonitorLimits::default());
        let [receive, send, case_yes, finish] = [0, 1, 2, 3].map(|at| &run["observations"][at]);
        let before = rows(&monitor.summary().assessment);
        let refusal = observation(&mut monitor, receive, Some(0))
            .expect_err("the send is not admitted yet");
        assert_eq!(refusal.pointer(), Some("/correlates"));
        assert_eq!(refusal.code().cause(), "invalid-value");
        assert_eq!(rows(&monitor.summary().assessment), before);
        observation(&mut monitor, send, None).expect("the send");
        observation(&mut monitor, receive, Some(0)).expect("the receive after its send");
        observation(&mut monitor, case_yes, None).expect("the case");
        observation(&mut monitor, finish, None).expect("the finish");
        close(&mut monitor, &run).expect("closure");
        let batch = recording_assessment_package(
            input,
            "Flow",
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
        )
        .expect("the batch assessment");
        assert_eq!(
            verdicts(&monitor.summary().assessment),
            verdicts(&batch),
            "the final equality of a non-array causal order"
        );
        // The stream admitted the send first: stream index i is the recording's
        // index [1, 0, 2, 3][i]. Mapped back, every row, witness included, and
        // the global result equal the batch's.
        let summary = monitor.summary();
        assert_eq!(
            mapped_rows(&summary.assessment, &[1, 0, 2, 3]),
            mapped_rows(&batch, &[0, 1, 2, 3]),
        );
        assert_eq!(summary.assessment.global, batch.global);
    });
}

const EVENT_PROFILE: &str = "profile ev = \"filament.temporal.event-position.false-extension/v1\";\n";

/// The order protocol requiring two clauses over `Ack`: `NeverRefused`, whose
/// guard is false at every recorded `Ack`, and `Refused`, violated by any
/// `Ack` whose `ok` is true.
fn requirement_case(extra: &str) -> Case {
    requirement_case_of(
        "requires temporal NeverRefused;\nrequires temporal Refused;\n",
        "temporal NeverRefused using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) when (not trigger.ok) { always[0,0] holds(a.ok) }\n\
         temporal Refused using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) { always[0,0] holds(not a.ok) }\n",
        extra,
    )
}

fn requirement_case_of(requires: &str, clauses: &str, extra: &str) -> Case {
    let mut case = flow_case();
    let protocol = flow().replacen(
        "run sequence Main {",
        &format!("{requires}{extra}run sequence Main {{"),
        1,
    );
    case.checked = crate::fill::package_with(
        &format!("{}{EVENT_PROFILE}", crate::fill::PROTOCOL_PROFILE),
        &format!(
            "record Ack {{ ok: Boolean; }}\n{clauses}{}",
            protocol.replacen("record Ack { ok: Boolean; }\n", "", 1)
        ),
    );
    case
}

fn requirement_verdicts(assessment: &RecordingAssessment) -> Vec<(Option<String>, RecordingVerdict)> {
    assessment
        .obligations
        .iter()
        .filter(|row| row.obligation.kind == "requirement")
        .map(|row| (row.obligation.node.clone(), row.verdict))
        .collect()
}

/// Trace: FR-895-AC-67.
#[test]
#[trace("FR-895-AC-67")]
fn requirements_assess_equally_on_the_source_and_the_package_route() {
    let case = requirement_case("");
    for (closure, wanted) in [
        ("closed", RecordingVerdict::Satisfied),
        ("open", RecordingVerdict::Pending),
    ] {
        let run = recording(complete_observations(), local_order(), closure);
        let bytes = run.to_string();
        let source = fsl_analyze::protocol_analysis::recording::assess_recording(
            &case.checked,
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
        )
        .expect("the source route assesses");
        with_package_input(&case, "Flow", |input, _| {
            let package = recording_assessment_package(
                input,
                "Flow",
                bytes.as_bytes(),
                Some(&workflow_key()),
                None,
                &Default::default(),
            )
            .expect("the package route no longer refuses a protocol with requires");
            let on_package = requirement_verdicts(&package);
            assert_eq!(on_package, requirement_verdicts(&source), "{closure}");
            assert_eq!(on_package.len(), 2);
            let never_refused = on_package
                .iter()
                .find(|(node, _)| node.as_deref() == Some("temporal:0"))
                .expect("the first requirement row");
            assert_eq!(never_refused.1, wanted);
            let refused = package
                .obligations
                .iter()
                .find(|row| row.obligation.kind == "requirement" && row.verdict == RecordingVerdict::Violated);
            assert!(
                refused.is_some() || closure == "open",
                "{:#?}",
                package.obligations
            );
        });
    }
}

/// Trace: FR-895-AC-66.
#[test]
#[trace("FR-895-AC-66")]
fn a_satisfied_row_that_becomes_violated_is_provisional_then_settled() {
    let case = requirement_case_of(
        "requires temporal AlwaysOk;\n",
        "temporal AlwaysOk using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) { always[0,0] holds(a.ok) }\n",
        "",
    );
    let observations = complete_observations();
    let mut later = observations[1].clone();
    later["keys"] = json!({"message": "m-2", "delivery": "d-2"});
    later["record"] = json!({"ok": false});
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let mut monitor = open(input, "Flow", &cancel, ProtocolMonitorLimits::default());
        let requirement_events = |events: Vec<ProtocolEvent>| -> Vec<(RecordingVerdict, bool)> {
            events
                .into_iter()
                .filter_map(|event| match event {
                    ProtocolEvent::Row { row, settled } if row.obligation.kind == "requirement" => {
                        Some((row.verdict, settled))
                    }
                    _ => None,
                })
                .collect()
        };
        let first = requirement_events(observation(&mut monitor, &observations[0], None).unwrap());
        assert!(
            first.iter().any(|(verdict, settled)| *verdict == RecordingVerdict::Satisfied && !settled),
            "{first:?}"
        );
        let second = requirement_events(
            observation(&mut monitor, &observations[1], Some(0)).unwrap(),
        );
        assert!(second.is_empty(), "an unchanged row is not republished: {second:?}");
        let third = requirement_events(observation(&mut monitor, &later, Some(0)).unwrap());
        assert_eq!(
            third.iter().find(|(verdict, _)| *verdict == RecordingVerdict::Violated),
            Some(&(RecordingVerdict::Violated, true)),
            "{third:?}"
        );
        let run = recording(complete_observations(), local_order(), "closed");
        let closed = close(&mut monitor, &run).expect("closure");
        assert!(closed.iter().all(|event| matches!(event, ProtocolEvent::Row { settled: true, .. })), "{closed:?}");
        observation(&mut monitor, &observations[2], None)
            .expect_err("an observation record is refused once the closure is closed");
        assert!(monitor
            .summary()
            .assessment
            .obligations
            .iter()
            .any(|row| row.verdict == RecordingVerdict::Violated));
    });
}

/// Trace: FR-895-AC-68.
#[test]
#[trace("FR-895-AC-68")]
fn a_fired_cancel_ends_a_step_and_a_requirement_evaluation_without_a_new_row() {
    use fsl_analyze::protocol_analysis::recording::RecordingRefusal;
    let case = requirement_case("");
    let observations = complete_observations();
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let mut monitor = open(input, "Flow", &cancel, ProtocolMonitorLimits::default());
        observation(&mut monitor, &observations[0], None).expect("admitted");
        let before = rows(&monitor.summary().assessment);
        cancel.cancel(CancelCause::Requested);
        let refusal: RecordingRefusal =
            observation(&mut monitor, &observations[1], Some(0)).expect_err("cancelled");
        assert!(matches!(
            refusal.native_prefix(),
            Some(fsl_replay::NativeProtocolPrefixRefusal::Cancelled(CancelCause::Requested))
        ));
        assert_eq!(rows(&monitor.summary().assessment), before);

        let run = recording(complete_observations(), local_order(), "closed");
        let finite = recording_assessment_package_cancellable(
            input,
            "Flow",
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &cancel,
        )
        .expect_err("finite assessment under a cancelled handle");
        assert!(matches!(
            finite.native_prefix(),
            Some(fsl_replay::NativeProtocolPrefixRefusal::Cancelled(CancelCause::Requested))
        ));
    });
}

/// Trace: FR-895-AC-69.
#[test]
#[trace("FR-895-AC-69")]
fn the_retained_positions_limit_settles_the_session_incomplete_without_refusing() {
    let case = flow_case();
    let observations = complete_observations();
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let limits = ProtocolMonitorLimits {
            retained_positions: 2,
            ..ProtocolMonitorLimits::default()
        };
        let mut monitor = open(input, "Flow", &cancel, limits);
        observation(&mut monitor, &observations[0], None).unwrap();
        observation(&mut monitor, &observations[1], Some(0)).unwrap();
        let two = rows(&monitor.summary().assessment);
        let events = observation(&mut monitor, &observations[2], None)
            .expect("a record over the bound is not refused");
        let limit = events
            .iter()
            .find_map(|event| match event {
                ProtocolEvent::Limit { limit } => Some(limit),
                ProtocolEvent::Row { .. } => None,
            })
            .expect("one limit event");
        assert_eq!(
            (limit.limit, limit.value, limit.setting),
            ("node count", 2, "monitor.retained_positions")
        );
        assert_eq!(events.len(), 1);
        let summary = monitor.summary();
        assert_eq!(rows(&summary.assessment), two);
        assert_eq!(summary.limit.as_ref().map(|limit| limit.value), Some(2));
        assert!(observation(&mut monitor, &observations[3], None)
            .expect("later records change nothing")
            .is_empty());
        assert_eq!(rows(&monitor.summary().assessment), two);
        // SR-002 FND-002: a closure after the limit is absorbed too, and the
        // stream published exactly one limit event.
        let run = recording(complete_observations(), local_order(), "closed");
        assert!(close(&mut monitor, &run).expect("a closure is absorbed").is_empty());
        assert_eq!(rows(&monitor.summary().assessment), two);
        assert!(!monitor.is_closed(), "the absorbed closure closes nothing");
        assert!(monitor.summary().limit.is_some());

        let tight = ProtocolMonitorLimits {
            observation_input_bytes: 8,
            ..ProtocolMonitorLimits::default()
        };
        let mut monitor = open(input, "Flow", &cancel, tight);
        let empty = rows(&monitor.summary().assessment);
        let refusal = observation(&mut monitor, &observations[0], None)
            .expect_err("an oversized observation record is refused");
        assert_eq!(
            refusal.code(),
            filament_semantic_value::catalog::CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded")
        );
        assert_eq!(rows(&monitor.summary().assessment), empty);
        // The bound is exact: a record of exactly the bound's bytes is read.
        let size = observations[0].to_string().len() as u64;
        for (bound, refused) in [(size, false), (size - 1, true)] {
            let limits = ProtocolMonitorLimits {
                observation_input_bytes: bound,
                ..ProtocolMonitorLimits::default()
            };
            let mut monitor = open(input, "Flow", &cancel, limits);
            assert_eq!(
                observation(&mut monitor, &observations[0], None).is_err(),
                refused,
                "bound {bound} for a record of {size} bytes"
            );
        }
    });
}

/// Trace: FR-895-AC-64.
#[test]
#[trace("FR-895-AC-64")]
fn no_stream_verdict_is_certified() {
    use fsl_replay::{Certification, TerminalValue};
    let case = flow_case();
    let run = recording(complete_observations(), local_order(), "closed");
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let mut monitor = open(input, "Flow", &cancel, ProtocolMonitorLimits::default());
        for (value, correlates) in the_flow_stream() {
            observation(&mut monitor, &value, correlates).unwrap();
            assert!(!matches!(
                monitor.summary().terminal.value(),
                TerminalValue::Proved { certification: Certification::Certified, .. }
            ));
        }
        close(&mut monitor, &run).unwrap();
        assert!(matches!(
            monitor.summary().terminal.value(),
            TerminalValue::Declined { .. }
        ));
    });
}

/// Streams the observations of `run` in array order and compares the final
/// rows with the finite assessment of `run`.
fn stream_equals_finite(case: &Case, name: &str, run: &Value) -> RecordingAssessment {
    let bytes = run.to_string();
    with_package_input(case, name, |input, _| {
        let cancel = Cancel::new();
        let mut monitor = open(input, name, &cancel, ProtocolMonitorLimits::default());
        for value in run["observations"].as_array().expect("observations") {
            observation(&mut monitor, value, None).expect("admitted");
        }
        if run["closure"]["state"] == "closed" {
            close(&mut monitor, run).expect("closure");
        }
        let finite = recording_assessment_package(
            input,
            name,
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
        )
        .expect("the finite assessment");
        let streamed = monitor.summary().assessment;
        assert_eq!(rows(&streamed), rows(&finite));
        assert_eq!(streamed.global, finite.global);
        finite
    })
}

fn compensation_of(assessment: &RecordingAssessment) -> (RecordingVerdict, Option<RecordingCause>) {
    let row = assessment
        .obligations
        .iter()
        .find(|row| row.obligation.kind == "compensation")
        .expect("a compensation row");
    (row.verdict, row.cause)
}

/// Trace: FR-644-AC-30 (the session half), FR-895-AC-64.
#[test]
#[trace("FR-644-AC-30", "FR-895-AC-64")]
fn compensation_pending_and_failed_streams_equal_the_finite_item() {
    let case = Case::new(&crate::protocol_compensation::pay("true"), &[0]);
    let effect = paid_effect("effect-1", "operation-1");

    let pending = paid_recording(json!([effect]));
    let assessed = stream_equals_finite(&case, "Pay", &pending);
    assert_eq!(compensation_of(&assessed).0, RecordingVerdict::Pending);

    let failed = paid_recording(json!([
        effect,
        compensation_attempt("comp-1", "failed", None)
    ]));
    stream_equals_finite(&case, "Pay", &failed);


    let _ = paid_protocol;
}

/// Trace: FR-644-AC-31, FR-895-AC-52.
#[test]
#[trace("FR-644-AC-31", "FR-895-AC-52")]
fn a_window_without_a_reading_is_pending_until_the_closure_makes_it_missing() {
    let case = Case::new(&crate::protocol_compensation::pay("true"), &[0]);
    let mut attempt = compensation_attempt("comp-1", "successful", None);
    attempt["clocks"] = json!({});
    let window = |assessment: &RecordingAssessment| {
        let row = assessment
            .obligations
            .iter()
            .find(|row| row.obligation.kind == "window")
            .expect("a window row");
        (row.verdict, row.cause, row.witness.clone())
    };
    let open_run = paid_recording(json!([attempt]));
    let assessed = stream_equals_finite(&case, "Pay", &open_run);
    assert_eq!(window(&assessed), (RecordingVerdict::Pending, None, vec![]));

    let mut closed = open_run;
    closed["closure"]["state"] = json!("closed");
    closed["closure"]["premises"] = json!([{"kind": "execution", "node": "Pay::Done"}]);
    let assessed = stream_equals_finite(&case, "Pay", &closed);
    assert_eq!(
        window(&assessed),
        (RecordingVerdict::Violated, Some(RecordingCause::Missing), vec![])
    );
}

/// A handle that counts every meter charge made under it and cancels itself
/// when the count reaches the target `trip` holds.
fn tripping() -> (
    Cancel,
    std::sync::Arc<std::sync::atomic::AtomicUsize>,
    std::sync::Arc<std::sync::atomic::AtomicUsize>,
) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};
    let polls = Arc::new(AtomicUsize::new(0));
    let trip = Arc::new(AtomicUsize::new(usize::MAX));
    let slot: Arc<OnceLock<Cancel>> = Arc::new(OnceLock::new());
    let (seen, target, handle) = (polls.clone(), trip.clone(), slot.clone());
    let cancel = Cancel::observing(move || {
        let count = seen.fetch_add(1, Ordering::SeqCst) + 1;
        if count == target.load(Ordering::SeqCst) {
            if let Some(cancel) = handle.get() {
                cancel.cancel(CancelCause::Requested);
            }
        }
    });
    assert!(slot.set(cancel.clone()).is_ok());
    (cancel, polls, trip)
}

/// SR-003 FND-005. Trace: FR-895-AC-68.
#[test]
#[trace("FR-895-AC-68")]
fn a_cancel_tripped_during_requirement_evaluation_ends_the_step_with_no_row() {
    use std::sync::atomic::Ordering;
    let case = requirement_case("");
    let observations = complete_observations();
    with_package_input(&case, "Flow", |input, _| {
        // The handle is live before the step; count the charges the second
        // observation's evaluation makes.
        let charges = {
            let (cancel, polls, _) = tripping();
            let mut monitor = open(input, "Flow", &cancel, ProtocolMonitorLimits::default());
            observation(&mut monitor, &observations[0], None).expect("admitted");
            let before = polls.load(Ordering::SeqCst);
            observation(&mut monitor, &observations[1], Some(0)).expect("admitted");
            polls.load(Ordering::SeqCst) - before
        };
        assert!(charges > 2, "the step evaluates requirements under the handle: {charges}");
        for at in [2, charges / 2, charges] {
            let (cancel, polls, trip) = tripping();
            let mut monitor = open(input, "Flow", &cancel, ProtocolMonitorLimits::default());
            observation(&mut monitor, &observations[0], None).expect("admitted");
            let before = rows(&monitor.summary().assessment);
            trip.store(polls.load(Ordering::SeqCst) + at, Ordering::SeqCst);
            let refusal = observation(&mut monitor, &observations[1], Some(0))
                .expect_err("the handle fires inside the step");
            assert!(
                matches!(
                    refusal.native_prefix(),
                    Some(fsl_replay::NativeProtocolPrefixRefusal::Cancelled(CancelCause::Requested))
                ),
                "charge {at}: {refusal:?}"
            );
            assert_eq!(rows(&monitor.summary().assessment), before, "charge {at}");
        }
    });
}

/// SR-003 FND-003. Trace: FR-644-AC-31.
#[test]
#[trace("FR-644-AC-31")]
fn an_unrelated_record_keeps_a_window_pending_and_a_late_reading_decides_it() {
    let case = Case::new(&crate::protocol_compensation::pay("true"), &[0]);
    let effect = paid_effect("effect-1", "operation-1");
    let mut late = compensation_attempt("comp-1", "successful", None);
    late["clocks"] = json!({"c": 130});
    let run = paid_recording(json!([effect, late]));
    let window = |assessment: &RecordingAssessment| {
        assessment
            .obligations
            .iter()
            .find(|row| row.obligation.kind == "window")
            .map(|row| (row.verdict, row.cause, row.witness.clone()))
    };
    with_package_input(&case, "Pay", |input, _| {
        let cancel = Cancel::new();
        let mut monitor = open(input, "Pay", &cancel, ProtocolMonitorLimits::default());
        observation(&mut monitor, &run["observations"][0], None).expect("the unrelated record");
        let pending = window(&monitor.summary().assessment);
        assert!(
            pending.as_ref().is_none_or(|(verdict, _, _)| *verdict == RecordingVerdict::Pending),
            "{pending:?}"
        );
        let events = observation(&mut monitor, &run["observations"][1], None).expect("the late reading");
        let decided = window(&monitor.summary().assessment).expect("a window row");
        assert_eq!(decided.0, RecordingVerdict::Violated, "{decided:?}");
        assert!(!decided.2.is_empty(), "the violation names its reading: {decided:?}");
        assert!(
            events.iter().any(|event| matches!(
                event,
                ProtocolEvent::Row { row, settled: true }
                    if row.obligation.kind == "window" && row.verdict == RecordingVerdict::Violated
            )),
            "{events:?}"
        );
    });
    let finite = stream_equals_finite(&case, "Pay", &run);
    assert_eq!(window(&finite).map(|(verdict, _, _)| verdict), Some(RecordingVerdict::Violated));
}
