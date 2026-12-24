// SPDX-License-Identifier: AGPL-3.0-or-later
//! What `fsl monitor` reports for a whole record stream: each `on each`
//! activation keeps its own captures (QSL-4961), and a verdict is reported
//! only when every continuation of the records keeps it (QSL-4960, QSL-4962).

use std::io::BufRead;

use filament_exact::Cancel;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, MonitorProviders, RunLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// One streaming run of the clause `name` of `source` under `clocks` and
/// `trace`: the exit code and the summary, or the outcome document of a
/// refusal.
pub(crate) fn stream(
    source: &str,
    name: &str,
    clocks: Value,
    trace: Value,
    records: &[String],
) -> (u8, Value) {
    let directory = tempfile::tempdir().expect("a private working directory");
    std::fs::write(directory.path().join("unit.fsl"), source).expect("the source is written");
    let request = json!({"format": "native-monitor/1", "request": {
        "models": [],
        "program": {"source": {"file": "unit.fsl", "authority": "test",
            "identity": "verdicts", "document": "Verdicts", "formal_revision": 1}},
        "clocks": clocks,
        "clauses": [{"name": name}],
        "trace": trace}});
    let path = directory.path().join("monitor.json");
    std::fs::write(&path, request.to_string()).expect("the request is written");
    let mut lines = records.join("\n");
    lines.push_str("\n{\"end\":true}\n");
    let caller = command::CommandLimits::monitor(command::MonitorPreparationLimits {
        work: 16_777_216,
        storage: 268_435_456,
    });
    let result = command::monitor(
        &path,
        std::io::Cursor::new(lines.into_bytes()).split(b'\n'),
        &mut |_| {},
        MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &ProviderOptions::default(),
        },
        RunLimits::default(),
        &caller,
        &Cancel::new(),
    );
    match result {
        Ok(summary) => (summary.exit_code, summary.as_value().clone()),
        Err(error) => (
            error.category().exit_code(),
            serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                    .expect("the outcome serializes"),
            )
            .expect("the outcome is JSON"),
        ),
    }
}

/// Two overlapping activations, the second of which is never completed with
/// its own id.
fn captured(profile: &str, interval: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile e = \"{profile}\";\n\
         record R {{ start: Int[0, 9]; done: Int[0, 9]; stop: Boolean; }}\n\
         temporal Each using e over (o: R) clock \"c\" on each (a: R) when (a.start > 0) {{\n  \
           capture id: Int[0, 9] = a.start;\n  \
           holds(not o.stop) until[0,{interval}] holds(o.done = id)\n}}\n"
    )
}

fn record(start: u8, done: u8, stop: bool, stamp: Option<u64>) -> String {
    let sample = json!({"start": {"integer": start.to_string()},
        "done": {"integer": done.to_string()}, "stop": {"boolean": stop}});
    let mut record = json!({"observation": {"sample": sample}});
    if let Some(stamp) = stamp {
        record["stamp"] = json!(stamp);
    }
    record.to_string()
}

fn progress(through: u64, scope: &str) -> String {
    json!({"progress": {"watermark": through, "completeness": {"complete": {"through": through}},
        "scope": scope, "execution": scope}})
    .to_string()
}

const EVENTS: &str = "filament.temporal.event-position.false-extension/v1";
const TIMESTAMPED: &str = "filament.temporal.timestamped-event.finite-window/v1";

/// FR-860-AC-7: each of two overlapping activations reads the capture it took,
/// event-position and timestamped, when the records arrive one at a time.
#[trace("FR-860-AC-7")]
#[test]
fn overlapping_activations_keep_their_own_captures() {
    let lines = |stamped: bool| {
        let stamp = |at: u64| stamped.then_some(at);
        vec![
            record(1, 0, false, stamp(0)),
            record(2, 0, false, stamp(1)),
            record(0, 1, false, stamp(2)),
            record(0, 0, true, stamp(3)),
            progress(3, "closed"),
        ]
    };
    let (exit, document) = stream(
        &captured(EVENTS, "4"),
        "Each",
        json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
        json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
            "binding": {"profile": EVENTS, "clock": "c",
                "parameters": {"kind": "event_position", "sequence_authority": "c"}}}),
        &lines(false),
    );
    assert_eq!(exit, 10, "{document}");
    let (exit, document) = stream(
        &captured(TIMESTAMPED, "4"),
        "Each",
        json!({"c": {"kind": "timestamped_event", "timestamp_unit": "ms"}}),
        json!({"kind": "timestamped", "lower_boundary": "authoritative-origin",
            "binding": {"profile": TIMESTAMPED, "clock": "c",
                "parameters": {"kind": "timestamped_event", "timestamp_unit": "ms"}}}),
        &lines(true),
    );
    assert_eq!(exit, 10, "{document}");
}

/// Every start is answered at its own position within five ticks.
fn answered(profile: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile e = \"{profile}\";\n\
         record R {{ start: Int[0, 9]; done: Int[0, 9]; stop: Boolean; }}\n\
         temporal Answered using e over (o: R) clock \"c\" on each (a: R) when (a.start > 0) {{\n  \
           eventually[0,5] holds(o.done = 1)\n}}\n"
    )
}

/// FR-643-AC-16: a satisfied `on each` rule is pending while a later position
/// may still activate it, and succeeds only once the scope is closed.
#[trace("FR-643-AC-16")]
#[test]
fn a_satisfied_on_each_rule_succeeds_only_over_a_closed_scope() {
    for (scope, expected) in [("open", "pending"), ("closed", "success")] {
        let (_, document) = stream(
            &answered(EVENTS),
            "Answered",
            json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
            json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
                "binding": {"profile": EVENTS, "clock": "c",
                    "parameters": {"kind": "event_position", "sequence_authority": "c"}}}),
            &[record(1, 1, false, None), progress(0, scope)],
        );
        assert_eq!(document["clauses"][0]["category"], expected, "{document}");
    }
}

/// FR-501-AC-33: completeness must reach the last observation and the window
/// beyond it, so a trigger the recording may still hold is not overlooked.
#[trace("FR-501-AC-33")]
#[test]
fn a_satisfied_on_each_rule_needs_complete_input() {
    for (through, scope, expected) in [
        (100, "closed", "pending"),
        (505, "closed", "success"),
        (505, "open", "pending"),
    ] {
        let (_, document) = stream(
            &answered(TIMESTAMPED),
            "Answered",
            json!({"c": {"kind": "timestamped_event", "timestamp_unit": "ms"}}),
            json!({"kind": "timestamped", "lower_boundary": "authoritative-origin",
                "binding": {"profile": TIMESTAMPED, "clock": "c",
                    "parameters": {"kind": "timestamped_event", "timestamp_unit": "ms"}}}),
            &[
                record(1, 1, false, Some(0)),
                record(0, 0, false, Some(500)),
                progress(through, scope),
            ],
        );
        assert_eq!(
            document["clauses"][0]["category"], expected,
            "{through} {scope} {document}"
        );
    }
}

/// FR-642-AC-7: a finite timed recording reports a violation or pending for an
/// `on each` rule, never success or inactive.
#[trace("FR-642-AC-7")]
#[test]
fn a_timed_recording_never_reports_success_for_an_on_each_rule() {
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile t = \"filament.temporal.timed/v1\";\n\
        dimension Time;\n\
        unit ms: Time = rational(1, 1);\n\
        record R { req: Boolean; ack: Boolean; }\n\
        temporal Ack using t over (o: R) clock \"c\" on each (s: R) when (s.req) {\n  \
          eventually[0 ms, 200 ms] holds(o.ack)\n}\n";
    let sample = |req: bool, ack: bool, stamp: &str| {
        json!({"observation": {"sample": {"req": {"boolean": req}, "ack": {"boolean": ack}}},
            "stamp": stamp})
        .to_string()
    };
    let run = |records: &[String]| {
        stream(
            source,
            "Ack",
            json!({"c": {"kind": "timed", "unit": "ms"}}),
            json!({"kind": "timed"}),
            records,
        )
        .1
    };
    let answered = run(&[sample(true, false, "0"), sample(false, true, "150")]);
    assert_eq!(answered["clauses"][0]["category"], "pending", "{answered}");
    let untriggered = run(&[sample(false, false, "0")]);
    assert_eq!(
        untriggered["clauses"][0]["category"], "pending",
        "{untriggered}"
    );
    let late = run(&[sample(true, false, "0"), sample(false, true, "250")]);
    assert_eq!(late["clauses"][0]["category"], "violation", "{late}");
}
