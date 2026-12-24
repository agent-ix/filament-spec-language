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
    stream_in(directory.path(), source, name, clocks, trace, None, records)
}

/// [`stream`] in `directory`, resuming from the checkpoint file `state` there.
fn stream_in(
    directory: &std::path::Path,
    source: &str,
    name: &str,
    clocks: Value,
    trace: Value,
    state: Option<&str>,
    records: &[String],
) -> (u8, Value) {
    std::fs::write(directory.join("unit.fsl"), source).expect("the source is written");
    let mut request = json!({"format": "native-monitor/1", "request": {
        "models": [],
        "program": {"source": {"file": "unit.fsl", "authority": "test",
            "identity": "verdicts", "document": "Verdicts", "formal_revision": 1}},
        "clocks": clocks,
        "clauses": [{"name": name}],
        "trace": trace}});
    if let Some(state) = state {
        request["request"]["state"] = json!(state);
    }
    let path = directory.join("monitor.json");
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

/// An `on each` rule that reads two helper functions.
fn helped(first: &str, second: &str, bound: u8) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile e = \"{EVENTS}\";\n\
         record R {{ start: Int[0, 9]; done: Int[0, 9]; stop: Boolean; }}\n\
         function Started using v(x: Int[0, 9]): Boolean pure {{ {first} }}\n\
         function Done using v(x: Int[0, 9]): Boolean pure {{ {second} }}\n\
         temporal Helped using e over (o: R) clock \"c\" on each (a: R) when (Started(a.start)) {{\n  \
           eventually[0,{bound}] holds(Done(o.done))\n}}\n"
    )
}

/// FR-643-AC-17: a saved state resumes only over the content it was saved
/// from, whatever names that content keeps.
#[trace("FR-643-AC-17")]
#[test]
fn a_saved_state_refuses_changed_content_under_unchanged_names() {
    let directory = tempfile::tempdir().expect("a private working directory");
    let run = |source: &str, state: Option<&str>, records: &[String]| {
        stream_in(
            directory.path(),
            source,
            "Helped",
            json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
            json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
                "binding": {"profile": EVENTS, "clock": "c",
                    "parameters": {"kind": "event_position", "sequence_authority": "c"}}}),
            state,
            records,
        )
    };
    let original = helped("x > 0", "x = 1", 5);
    let (_, saved) = run(
        &original,
        None,
        &[
            record(1, 0, false, None),
            json!({"checkpoint": "saved.json"}).to_string(),
        ],
    );
    assert_eq!(saved["refused"], 0, "{saved}");
    let next = [record(0, 1, false, None), progress(1, "closed")];
    let (exit, resumed) = run(&original, Some("saved.json"), &next);
    assert_eq!(exit, 0, "{resumed}");
    for changed in [
        helped("x > 0", "x = 2", 5),
        helped("x = 1", "x > 0", 5),
        helped("x > 0", "x = 1", 4),
    ] {
        let (_, refused) = run(&changed, Some("saved.json"), &next);
        assert!(
            refused.to_string().contains("monitor-state-mismatch"),
            "{refused}"
        );
    }
}

/// An access is audited before the window closes, by its own actor and item.
const ACCESS: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.timed/v1\";\n\
    dimension Time;\n\
    unit position : Time = rational(1, 1);\n\
    record R { kind: Int[0, 2]; actor: Int[0, 9]; item: Int[0, 999]; }\n\
    temporal Audited using t over (o: R) clock \"c\" on each (a: R) when (a.kind = 0) {\n  \
      capture actor: Int[0, 9] = a.actor;\n  \
      capture item: Int[0, 999] = a.item;\n  \
      holds(not (o.kind = 2)) until holds(o.kind = 1 and o.actor = actor and o.item = item)\n}\n";

/// A log of `audited` accesses, each followed by its audit, with the window
/// closed after every `window` of them.
fn accesses(audited: usize, window: usize) -> Vec<String> {
    let mut records = Vec::new();
    let mut push = |kind: u8, item: usize| {
        let sample = json!({"kind": {"integer": kind.to_string()},
            "actor": {"integer": "1"}, "item": {"integer": item.to_string()}});
        records.push(
            json!({"observation": {"sample": sample}, "stamp": records.len().to_string()})
                .to_string(),
        );
    };
    for item in 0..audited {
        push(0, item);
        push(1, item);
        if (item + 1) % window == 0 {
            push(2, 0);
        }
    }
    records
}

fn monitor_accesses(records: &[String]) -> (u8, Value) {
    stream(
        ACCESS,
        "Audited",
        json!({"c": {"kind": "timed", "unit": "position"}}),
        json!({"kind": "timed"}),
        records,
    )
}

/// FR-820-AC-8: a settled activation costs no further work, so a long log
/// whose activations settle at once is read to its end under the default
/// limits.
#[trace("FR-820-AC-8")]
#[test]
fn settled_activations_cost_no_further_work() {
    for records in [accesses(150, 1), accesses(300, 1), accesses(100, 50)] {
        let (_, document) = monitor_accesses(&records);
        assert_eq!(document["refused"], 0, "{document}");
        assert_eq!(
            document["clauses"][0]["category"],
            "pending",
            "{} records: {document}",
            records.len()
        );
    }
}

/// FR-642-AC-8: the first position that decides an `on each` clause decides it,
/// after any number of settled activations.
#[trace("FR-642-AC-8")]
#[test]
fn a_late_unaudited_access_is_still_a_violation() {
    let mut records = accesses(20, 5);
    let at = records.len();
    for (offset, kind) in [(0, 0), (1, 2)] {
        records.push(
            json!({"observation": {"sample": {"kind": {"integer": kind.to_string()},
                "actor": {"integer": "1"}, "item": {"integer": "999"}}},
                "stamp": (at + offset).to_string()})
            .to_string(),
        );
    }
    let (exit, document) = monitor_accesses(&records);
    assert_eq!(exit, 10, "{document}");
}

/// FR-820-AC-8: a state saved while activations are open resumes with each
/// one's own capture, and reports what the unbroken session reports.
#[trace("FR-820-AC-8")]
#[test]
fn a_resumed_session_keeps_its_open_activations() {
    let directory = tempfile::tempdir().expect("a private working directory");
    let run = |state: Option<&str>, records: &[String]| {
        stream_in(
            directory.path(),
            ACCESS,
            "Audited",
            json!({"c": {"kind": "timed", "unit": "position"}}),
            json!({"kind": "timed"}),
            state,
            records,
        )
    };
    let line = |kind: u8, item: u16, stamp: u64| {
        json!({"observation": {"sample": {"kind": {"integer": kind.to_string()},
            "actor": {"integer": "1"}, "item": {"integer": item.to_string()}}},
            "stamp": stamp.to_string()})
        .to_string()
    };
    let (_, saved) = run(
        None,
        &[
            line(0, 1, 0),
            line(0, 2, 1),
            line(1, 2, 2),
            json!({"checkpoint": "open.json"}).to_string(),
        ],
    );
    assert_eq!(saved["refused"], 0, "{saved}");
    let (exit, document) = run(Some("open.json"), &[line(1, 1, 3), line(2, 0, 4)]);
    assert_eq!(document["clauses"][0]["category"], "pending", "{document}");
    assert_eq!(exit, 0, "{document}");
    let (exit, document) = run(Some("open.json"), &[line(2, 0, 3)]);
    assert_eq!(exit, 10, "{document}");
}
