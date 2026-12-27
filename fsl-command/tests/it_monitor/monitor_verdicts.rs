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

/// The request member `program` of every unit here.
fn program() -> Value {
    json!({"source": {"file": "unit.fsl", "authority": "test",
        "identity": "verdicts", "document": "Verdicts", "formal_revision": 1}})
}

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
    let (exit, document, _) = stream_in(
        directory.path(),
        source,
        name,
        clocks,
        trace,
        json!({}),
        records,
    );
    (exit, document)
}

/// [`stream`] in `directory`, with the further request members `members`, and
/// the step events it wrote.
fn stream_in(
    directory: &std::path::Path,
    source: &str,
    name: &str,
    clocks: Value,
    trace: Value,
    members: Value,
    records: &[String],
) -> (u8, Value, Vec<Value>) {
    std::fs::write(directory.join("unit.fsl"), source).expect("the source is written");
    let mut request = json!({"format": "native-monitor/1", "request": {
        "models": [],
        "program": program(),
        "clocks": clocks,
        "clauses": [{"name": name}],
        "trace": trace}});
    for (member, value) in members.as_object().expect("the members are an object") {
        request["request"][member] = value.clone();
    }
    let path = directory.join("monitor.json");
    std::fs::write(&path, request.to_string()).expect("the request is written");
    let mut lines = records.join("\n");
    lines.push_str("\n{\"end\":true}\n");
    monitor_request(&path, lines.as_bytes())
}

/// Run an authored request and its JSONL stream through the native command.
fn monitor_request(path: &std::path::Path, lines: &[u8]) -> (u8, Value, Vec<Value>) {
    let caller = command::CommandLimits::monitor(command::MonitorPreparationLimits {
        work: 16_777_216,
        storage: 268_435_456,
    });
    let mut events = Vec::new();
    let result = command::monitor(
        path,
        std::io::Cursor::new(lines).split(b'\n'),
        &mut |event| events.push(event.as_value().clone()),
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
        Ok(summary) => (summary.exit_code, summary.as_value().clone(), events),
        Err(error) => (
            error.category().exit_code(),
            serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                    .expect("the outcome serializes"),
            )
            .expect("the outcome is JSON"),
            events,
        ),
    }
}

/// One `run` of the clause `name` of `source` over the whole `trace`.
fn run_once(source: &str, name: &str, clocks: &Value, trace: Value) -> (u8, Value) {
    let directory = tempfile::tempdir().expect("a private working directory");
    std::fs::write(directory.path().join("unit.fsl"), source).expect("the source is written");
    let request = json!({"format": "native-run/1", "request": {
        "models": [],
        "program": program(),
        "clocks": clocks,
        "clause": {"selection": {"temporal": {"name": name, "trace": trace}},
            "observations": {}}}});
    let path = directory.path().join("run.json");
    std::fs::write(&path, request.to_string()).expect("the request is written");
    match command::run(&mut command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    )) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("the result is JSON"),
        ),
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

fn assert_admitted_progress(summary: &Value, records: usize, checked: usize, progress: &Value) {
    assert_eq!(summary["records"], records, "{summary}");
    assert_eq!(summary["checked"], checked, "{summary}");
    assert_eq!(summary["refused"], 0, "{summary}");
    let retained = &summary["ledger"]["entries"][0];
    for field in ["watermark", "completeness", "scope", "execution"] {
        assert_eq!(retained[field], progress[field], "{summary}");
    }
}

const EVENTS: &str = "filament.temporal.event-position.false-extension/v1";
const TIMESTAMPED: &str = "filament.temporal.timestamped-event.finite-window/v1";

#[test]
#[trace("FR-644-AC-39", "FSpec-FR-114-AC-7")]
fn finite_monitor_breach_events_use_the_end_record() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile e = \"{EVENTS}\";\n\
         record R {{ start: Int[0, 9]; done: Int[0, 9]; stop: Boolean; }}\n\
         temporal Each using e over (o: R) clock \"c\" on each (a: R) {{\n\
            eventually[0,2] holds(o.done = 9)\n}}\n"
    );
    let directory = tempfile::tempdir().unwrap();
    let (exit, summary, events) = stream_in(
        directory.path(),
        &source,
        "Each",
        json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
        json!({"kind": "finite"}),
        json!({}),
        &[record(0, 0, false, None), record(0, 1, false, None)],
    );
    assert_eq!(exit, 10, "{summary}");
    let breaches: Vec<_> = events.iter().filter(|event| {
        event["settlement"]["trigger"] == "finish"
    }).map(|event| (&event["record"], &event["position"], &event["category"])).collect();
    assert_eq!(breaches, [(&json!(2), &json!(0), &json!("violation")),
                         (&json!(2), &json!(1), &json!("violation"))]);
}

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

/// A whole event-position success requires both closures and coverage of
/// admitted records. A later watermark supplies no new positions.
#[trace("FR-643-AC-16")]
#[test]
fn a_satisfied_on_each_rule_succeeds_only_over_a_closed_scope() {
    for (watermark, complete, scope, execution, scope_closed_first, expected) in [
        (5, true, "open", "closed", false, "pending"),
        (5, true, "closed", "open", false, "pending"),
        (5, false, "closed", "closed", false, "pending"),
        (0, true, "closed", "closed", false, "success"),
        (5, true, "closed", "closed", false, "success"),
        (5, true, "closed", "closed", true, "success"),
    ] {
        let completeness = if complete {
            json!({"complete": {"through": watermark}})
        } else {
            json!("incomplete")
        };
        let progress = json!({"watermark": watermark, "completeness": completeness,
            "scope": scope, "execution": execution});
        let mut records = vec![record(1, 1, false, None)];
        if scope_closed_first {
            records.push(
                json!({"progress": {"watermark": 0, "completeness": {"complete": {"through": 0}},
                    "scope": "closed", "execution": "open"}})
                .to_string(),
            );
        }
        records.push(json!({"progress": progress}).to_string());
        let directory = tempfile::tempdir().expect("a private working directory");
        let (exit, document, events) = stream_in(
            directory.path(),
            &answered(EVENTS),
            "Answered",
            json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
            json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
                "binding": {"profile": EVENTS, "clock": "c",
                    "parameters": {"kind": "event_position", "sequence_authority": "c"}}}),
            json!({}),
            &records,
        );
        assert_eq!(exit, 0, "{document}");
        assert_admitted_progress(&document, records.len() + 1, 1, &progress);
        assert_eq!(
            document["clauses"][0]["category"], expected,
            "{progress} {document}"
        );
        assert_eq!(events[0]["category"], "pending", "{events:?}");
        let (last, earlier) = events
            .split_last()
            .expect("the observation writes a step event");
        assert!(
            earlier.iter().all(|event| event["settled"] == false),
            "{events:?}"
        );
        assert_eq!(last["category"], expected, "{events:?}");
        let settled = expected == "success";
        assert_eq!(last["settled"], settled, "{events:?}");
        assert_eq!(document["clauses"][0]["settled"], settled, "{document}");
        if settled {
            assert_eq!(
                last["settlement"]["step"],
                records.len().to_string(),
                "{events:?}"
            );
            assert_eq!(last["settlement"]["trigger"], "decided", "{events:?}");
            assert_eq!(last["settlement"]["basis"], "closed-scope", "{events:?}");
            assert_eq!(last["settlement"]["horizon"], "0", "{events:?}");
        }
    }
}

const S4_SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.event-position.false-extension/v1";
record Event { id: Int[0, 10001]; start: Boolean; answer: Boolean; }
temporal Check using t over (r: Event) clock "records" on each (e: Event) when (e.start) { capture saved: Int[0, 10001] = e.id; eventually[0,20001] holds(r.answer and r.id = saved) }
"#;
const S4_REQUEST: &str = r#"{
      "format": "native-monitor/1",
      "request": {
        "models": [],
        "program": {"source": {"file": "case.fsl", "authority": "wind-reference-lab",
          "identity": "case.fsl", "document": "Stress", "formal_revision": 1}},
        "clauses": [{"name": "Check"}],
        "clocks": {"records": {"kind": "event_position", "sequence_authority": "wind-stress-events"}},
        "trace": {"kind": "progressed", "lower_boundary": "authoritative-origin", "binding": {
          "profile": "filament.temporal.event-position.false-extension/v1", "clock": "records",
          "parameters": {"kind": "event_position", "sequence_authority": "wind-stress-events"}}}
      }
    }"#;
const S4_INPUT: &str = r#"{"observation":{"sample":{"id":{"integer":"1"},"start":{"boolean":true},"answer":{"boolean":false}}}}
{"observation":{"sample":{"id":{"integer":"1"},"start":{"boolean":false},"answer":{"boolean":true}}}}
{"progress":{"watermark":1,"completeness":{"complete":{"through":1}},"scope":"closed","execution":"closed"}}
{"end":true}
"#;
const S4_LATE: &str = r#"{"observation":{"sample":{"id":{"integer":"2"},"start":{"boolean":true},"answer":{"boolean":false}}}}"#;

fn s4_request(directory: &std::path::Path) -> std::path::PathBuf {
    std::fs::write(directory.join("case.fsl"), S4_SOURCE).expect("the Lab source is written");
    let path = directory.join("request.json");
    std::fs::write(&path, S4_REQUEST).expect("the Lab request is written");
    path
}

/// PLAT-3309 S4 positive1, as delivered in QSL-5005. The complete closure
/// assertion makes the lone answered activation conclusive.
#[trace("FR-643-AC-16")]
#[test]
fn a_complete_closed_event_stream_settles_the_answered_capture() {
    let directory = tempfile::tempdir().expect("a private working directory");
    let path = s4_request(directory.path());
    let progress = json!({"watermark": 1, "completeness": {"complete": {"through": 1}},
        "scope": "closed", "execution": "closed"});
    let (exit, summary, events) = monitor_request(&path, S4_INPUT.as_bytes());
    assert_eq!(exit, 0, "{summary}");
    assert_admitted_progress(&summary, 4, 2, &progress);
    assert_eq!(
        summary["clauses"].as_array().map(Vec::len),
        Some(1),
        "{summary}"
    );
    let clause = &summary["clauses"][0];
    assert_eq!(clause["clause"], "Check", "{summary}");
    assert_eq!(clause["category"], "success", "{summary}");
    assert_eq!(clause["settled"], true, "{summary}");
    assert_eq!(clause["breaches"], 0, "{summary}");
    assert_eq!(clause["breaches_complete"], true, "{summary}");
    assert_eq!(clause["settlement"]["step"], "3", "{summary}");
    assert_eq!(clause["settlement"]["trigger"], "decided", "{summary}");
    assert_eq!(clause["settlement"]["basis"], "closed-scope", "{summary}");
    assert_eq!(clause["settlement"]["horizon"], "1", "{summary}");
    let (deciding_event, observations) = events.split_last().expect("progress settles the clause");
    assert_eq!(observations[0]["category"], "pending", "{events:?}");
    assert!(
        observations.iter().all(|event| event["settled"] == false),
        "{events:?}"
    );
    assert_eq!(deciding_event["record"], 2, "{events:?}");
    assert_eq!(deciding_event["category"], "success", "{events:?}");
    assert_eq!(deciding_event["settled"], true, "{events:?}");
    assert_eq!(
        deciding_event["settlement"], clause["settlement"],
        "{events:?}"
    );

    let wrong_id = S4_INPUT.replace(
        r#""id":{"integer":"1"},"start":{"boolean":false}"#,
        r#""id":{"integer":"2"},"start":{"boolean":false}"#,
    );
    let (exit, summary, events) = monitor_request(&path, wrong_id.as_bytes());
    assert_eq!(exit, 10, "{summary}");
    assert_eq!(summary["records"], 4, "{summary}");
    assert_eq!(summary["checked"], 2, "{summary}");
    assert_eq!(summary["refused"], 0, "{summary}");
    // FR-644 allows a null ledger for the published first-breach report.
    assert!(summary.get("ledger").is_some(), "{summary}");
    assert_eq!(
        summary["clauses"].as_array().map(Vec::len),
        Some(1),
        "{summary}"
    );
    let violation = &summary["clauses"][0];
    assert_eq!(violation["clause"], "Check", "{summary}");
    assert_eq!(violation["category"], "violation", "{summary}");
    assert_eq!(violation["settled"], true, "{summary}");
    assert_eq!(violation["breaches"], 1, "{summary}");
    assert_eq!(violation["breaches_complete"], true, "{summary}");
    let event = events.last().expect("the admitted progress decides a breach");
    assert_eq!(event["record"], 2, "{events:?}");
    assert_eq!(event["category"], "violation", "{events:?}");
    assert_eq!(event["settled"], true, "{events:?}");
    assert_eq!(event["settlement"]["step"], "3", "{events:?}");
    assert_eq!(event["settlement"]["trigger"], "decided", "{events:?}");
    assert_eq!(event["settlement"]["basis"], "closed-scope", "{events:?}");
    assert_eq!(event["settlement"]["horizon"], "1", "{events:?}");

    let mut observations = S4_INPUT.lines();
    let start = observations.next().expect("the start record");
    let answer = observations.next().expect("the answer record");
    let prior = json!({"watermark": 0, "completeness": {"complete": {"through": 0}},
        "scope": "open", "execution": "open"});
    let too_short = json!({"watermark": 1, "completeness": {"complete": {"through": 0}},
        "scope": "closed", "execution": "closed"});
    let short_input = format!(
        "{start}\n{}\n{answer}\n{}\n{{\"end\":true}}\n",
        json!({"progress": prior}),
        json!({"progress": too_short}),
    );
    let (exit, summary, events) = monitor_request(&path, short_input.as_bytes());
    assert_eq!(exit, 0, "{summary}");
    assert_eq!(summary["records"], 5, "{summary}");
    assert_eq!(summary["checked"], 2, "{summary}");
    assert_eq!(summary["refused"], 1, "{summary}");
    assert_eq!(summary["gaps"], 1, "{summary}");
    let retained = &summary["ledger"]["entries"][0];
    for field in ["watermark", "completeness", "scope", "execution"] {
        assert_eq!(retained[field], prior[field], "{summary}");
    }
    assert!(
        events.iter().all(|event| event["settled"] == false),
        "{events:?}"
    );
    let pending = &summary["clauses"][0];
    assert_eq!(pending["category"], "pending", "{summary}");
    assert_eq!(pending["settled"], false, "{summary}");
    assert_eq!(
        pending["settlement"],
        json!({"step": "3", "trigger": "finish"}),
        "{summary}"
    );
    let refusal = events
        .iter()
        .find(|event| event["record"] == 3)
        .expect("the invalid progress record writes a refusal event");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["clause"], Value::Null, "{refusal}");
    let diagnostic = &refusal["disposition"]["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_runtime_input", "{refusal}");
    assert_eq!(diagnostic["cause"], "invalid-value", "{refusal}");
    assert_eq!(diagnostic["details"]["member"], "completeness", "{refusal}");
}

#[trace("FR-643-AC-5", "FR-643-AC-16")]
#[test]
fn closure_refuses_a_later_event_that_would_breach_the_rule() {
    let directory = tempfile::tempdir().expect("a private working directory");
    let path = s4_request(directory.path());
    let records: Vec<_> = S4_INPUT.lines().collect();
    let [start, answer, closure, end] = records.as_slice() else {
        panic!("the Lab input has two observations, closure, and end");
    };

    let open = progress(1, "open");
    let complete = progress(2, "closed");
    let opened = [
        *start,
        *answer,
        open.as_str(),
        S4_LATE,
        complete.as_str(),
        *end,
    ];
    let (exit, summary, events) = monitor_request(&path, opened.join("\n").as_bytes());
    assert_eq!(exit, 10, "{summary}");
    assert_eq!(summary["records"], 6, "{summary}");
    assert_eq!(summary["checked"], 3, "{summary}");
    assert_eq!(summary["refused"], 0, "{summary}");
    assert_eq!(summary["gaps"], 0, "{summary}");
    assert_eq!(summary["violations"], 1, "{summary}");
    let clauses = summary["clauses"]
        .as_array()
        .expect("the stream reports its clauses");
    let [violation] = clauses.as_slice() else {
        panic!("the stream reports only Check: {summary}");
    };
    assert_eq!(violation["clause"], "Check", "{summary}");
    assert_eq!(violation["category"], "violation", "{summary}");
    assert_eq!(violation["settled"], true, "{summary}");
    assert_eq!(violation["breaches"], 1, "{summary}");
    assert_eq!(violation["breaches_complete"], true, "{summary}");
    let (decision, earlier) = events.split_last().expect("closure decides the breach");
    assert!(
        earlier.iter().all(|event| event["settled"] == false),
        "{events:?}"
    );
    assert_eq!(decision["record"], 4, "{events:?}");
    assert_eq!(decision["position"], 2, "{events:?}");
    assert_eq!(decision["category"], "violation", "{events:?}");
    assert_eq!(decision["settled"], true, "{events:?}");
    assert_eq!(
        decision["settlement"], violation["settlement"],
        "{events:?}"
    );
    assert_eq!(
        violation["settlement"],
        json!({"step": "5", "trigger": "decided",
        "basis": "closed-scope", "horizon": "2", "position": "2"}),
        "{summary}"
    );

    let (exit, original, original_events) = monitor_request(&path, S4_INPUT.as_bytes());
    assert_eq!(exit, 0, "{original}");
    assert_admitted_progress(
        &original,
        4,
        2,
        &json!({"watermark": 1,
        "completeness": {"complete": {"through": 1}}, "scope": "closed", "execution": "closed"}),
    );
    let closed = [*start, *answer, *closure, S4_LATE, *end];
    let (exit, summary, events) = monitor_request(&path, closed.join("\n").as_bytes());
    assert_eq!(exit, 0, "{summary}");
    assert_eq!(summary["records"], 5, "{summary}");
    assert_eq!(summary["checked"], 2, "{summary}");
    assert_eq!(summary["refused"], 1, "{summary}");
    assert_eq!(summary["gaps"], 1, "{summary}");
    assert_eq!(summary["ledger"], original["ledger"], "{summary}");
    assert_eq!(summary["clauses"], original["clauses"], "{summary}");
    let clause = &summary["clauses"][0];
    assert_eq!(clause["clause"], "Check", "{summary}");
    assert_eq!(clause["category"], "success", "{summary}");
    assert_eq!(clause["settled"], true, "{summary}");
    assert_eq!(clause["breaches"], 0, "{summary}");
    assert_eq!(clause["breaches_complete"], true, "{summary}");
    let (refusal, prior) = events
        .split_last()
        .expect("the late record emits its refusal");
    assert_eq!(prior, original_events.as_slice(), "{events:?}");
    let decision = prior
        .last()
        .expect("closed progress settles before the refusal");
    assert_eq!(decision["record"], 2, "{events:?}");
    assert_eq!(decision["category"], "success", "{events:?}");
    assert_eq!(decision["settled"], true, "{events:?}");
    assert_eq!(decision["settlement"], clause["settlement"], "{events:?}");
    assert_eq!(refusal["record"], 3, "{refusal}");
    assert_eq!(refusal["position"], 1, "{refusal}");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["clause"], Value::Null, "{refusal}");
    let diagnostic = &refusal["disposition"]["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_runtime_input", "{refusal}");
    assert_eq!(diagnostic["cause"], "invalid-value", "{refusal}");
    assert_eq!(
        diagnostic["message"], "the supplied progress contradicts the retained ledger",
        "{refusal}"
    );
}

#[trace("FR-643-AC-5", "FR-643-AC-16")]
#[test]
fn complete_event_closure_settles_above_the_retained_watermark() {
    let directory = tempfile::tempdir().expect("a private working directory");
    let path = s4_request(directory.path());
    let mut observations = S4_INPUT.lines();
    let start = observations.next().expect("the start record");
    let answer = observations.next().expect("the answer record");
    let closure = json!({"watermark": 0, "completeness": {"complete": {"through": 1}},
        "scope": "closed", "execution": "closed"});
    let progress = json!({"progress": closure}).to_string();
    let end = r#"{"end":true}"#;

    let original_input = [start, answer, &progress, end].join("\n");
    let (exit, original, original_events) = monitor_request(&path, original_input.as_bytes());
    assert_eq!(exit, 0, "{original}");
    assert_admitted_progress(&original, 4, 2, &closure);
    let covered = original["ledger"]["entries"][0]["covered"]
        .as_array()
        .expect("the ledger retains both observations");
    assert_eq!(covered.len(), 2, "{original}");
    assert_eq!(covered[0]["stamp"], 0, "{original}");
    assert_eq!(covered[1]["stamp"], 1, "{original}");
    let clauses = original["clauses"].as_array().expect("the clause report");
    let [clause] = clauses.as_slice() else {
        panic!("the stream reports only Check: {original}");
    };
    assert_eq!(clause["clause"], "Check", "{original}");
    assert_eq!(clause["category"], "success", "{original}");
    assert_eq!(clause["settled"], true, "{original}");
    assert_eq!(clause["breaches"], 0, "{original}");
    assert_eq!(clause["breaches_complete"], true, "{original}");
    let settlement = &clause["settlement"];
    assert_eq!(settlement["step"], "3", "{original}");
    assert_eq!(settlement["trigger"], "decided", "{original}");
    assert_eq!(settlement["basis"], "closed-scope", "{original}");
    assert_eq!(settlement["horizon"], "1", "{original}");
    let decision = original_events.last().expect("closure settles the clause");
    assert_eq!(decision["record"], 2, "{decision}");
    assert_eq!(decision["category"], "success", "{decision}");
    assert_eq!(decision["settled"], true, "{decision}");
    assert_eq!(&decision["settlement"], settlement, "{decision}");

    let late_input = [start, answer, &progress, S4_LATE, end].join("\n");
    let (exit, summary, events) = monitor_request(&path, late_input.as_bytes());
    assert_eq!(exit, 0, "{summary}");
    assert_eq!(summary["records"], 5, "{summary}");
    assert_eq!(summary["checked"], 2, "{summary}");
    assert_eq!(summary["refused"], 1, "{summary}");
    assert_eq!(summary["gaps"], 1, "{summary}");
    assert_eq!(summary["ledger"], original["ledger"], "{summary}");
    assert_eq!(summary["clauses"], original["clauses"], "{summary}");
    let (refusal, prior) = events
        .split_last()
        .expect("the late record writes a refusal");
    assert_eq!(prior, original_events.as_slice(), "{events:?}");
    assert_eq!(refusal["record"], 3, "{refusal}");
    assert_eq!(refusal["position"], 1, "{refusal}");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    let diagnostic = &refusal["disposition"]["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_runtime_input", "{refusal}");
    assert_eq!(diagnostic["cause"], "invalid-value", "{refusal}");
    assert_eq!(
        diagnostic["message"], "the supplied progress contradicts the retained ledger",
        "{refusal}"
    );
}

/// FR-501-AC-33: completeness must reach the last observation and the window
/// beyond it, so a trigger the recording may still hold is not overlooked.
#[trace("FR-501-AC-33")]
#[test]
fn a_satisfied_on_each_rule_needs_complete_input() {
    for (through, scope, expected) in [
        (100, "closed", "pending"),
        (500, "closed", "pending"),
        (504, "closed", "pending"),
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
        let observation = |start: u8, done: u8, stamp: u64| {
            json!({"position": {"sample": {"start": {"integer": start.to_string()},
                "done": {"integer": done.to_string()}, "stop": {"boolean": false}}},
                "stamp": stamp})
        };
        let (_, whole) = run_once(
            &answered(TIMESTAMPED),
            "Answered",
            &json!({"c": {"kind": "timestamped_event", "timestamp_unit": "ms"}}),
            json!({"timestamped": {
                "observations": [observation(1, 1, 0), observation(0, 0, 500)],
                "progress": {"watermark": through,
                    "completeness": {"complete": {"through": through}},
                    "scope": scope, "execution": scope},
                "lower_boundary": "authoritative-origin",
                "binding": {"profile": TIMESTAMPED, "clock": "c",
                    "parameters": {"kind": "timestamped_event", "timestamp_unit": "ms"}}}}),
        );
        // `run` refuses progress whose watermark is behind its observations.
        if through >= 500 {
            assert_eq!(
                whole["disposition"]["category"], expected,
                "{through} {scope} {whole}"
            );
        }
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
    let clocks = json!({"c": {"kind": "timed", "unit": "ms"}});
    for (rows, expected) in [
        (vec![(true, false, "0"), (false, true, "150")], "pending"),
        (vec![(false, false, "0")], "pending"),
        (vec![(true, false, "0"), (false, true, "250")], "violation"),
    ] {
        let mut records: Vec<String> = rows
            .iter()
            .map(|(req, ack, stamp)| sample(*req, *ack, stamp))
            .collect();
        records.push(json!({"through": "600"}).to_string());
        let (_, finished) = stream(
            source,
            "Ack",
            clocks.clone(),
            json!({"kind": "timed"}),
            &records,
        );
        assert_eq!(finished["refused"], 0, "{finished}");
        assert_eq!(finished["clauses"][0]["category"], expected, "{finished}");
        let prefix: Vec<Value> = rows
            .iter()
            .map(|(req, ack, stamp)| {
                json!({"position": {"sample": {"req": {"boolean": req},
                    "ack": {"boolean": ack}}}, "stamp": stamp})
            })
            .collect();
        let (_, whole) = run_once(
            source,
            "Ack",
            &clocks,
            json!({"timed": {"prefix": prefix, "through": "600"}}),
        );
        assert_eq!(whole["disposition"]["category"], expected, "{whole}");
    }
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
#[trace("FR-643-AC-17", "FR-643-AC-28")]
#[test]
fn a_saved_state_refuses_changed_content_under_unchanged_names() {
    let directory = tempfile::tempdir().expect("a private working directory");
    let run = |source: &str, state: Option<&str>, records: &[String]| {
        let members = state.map_or_else(|| json!({}), |state| json!({"state": state}));
        let (exit, document, _) = stream_in(
            directory.path(),
            source,
            "Helped",
            json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
            json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
                "binding": {"profile": EVENTS, "clock": "c",
                    "parameters": {"kind": "event_position", "sequence_authority": "c"}}}),
            members,
            records,
        );
        (exit, document)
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
    let path = directory.path().join("saved.json");
    let saved = std::fs::read_to_string(&path).expect("the state is written");
    let legacy = saved.replace("filament.monitor-state/5", "filament.monitor-state/4");
    assert_ne!(saved, legacy);
    std::fs::write(&path, legacy).expect("the compatible previous state is written");
    let (exit, previous) = run(&original, Some("saved.json"), &next);
    assert_eq!(exit, 0, "{previous}");
    assert_eq!(previous, resumed);
    for format in [
        "filament.monitor-state/1",
        "filament.monitor-state/2",
        "filament.monitor-state/3",
    ] {
        let older = saved.replace("filament.monitor-state/5", format);
        assert_ne!(saved, older);
        std::fs::write(&path, older).expect("the state is rewritten");
        let (_, refused) = run(&original, Some("saved.json"), &next);
        assert!(
            refused.to_string().contains("monitor-state-mismatch"),
            "{refused}"
        );
    }
}

/// FR-643-AC-17: a change to a library the checkpoint's package was checked
/// from refuses, as a change to the program does.
#[trace("FR-643-AC-17")]
#[test]
fn a_saved_state_refuses_a_changed_library() {
    let directory = tempfile::tempdir().expect("a private working directory");
    let library = |body: &str| {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function Done using v(x: Int[0, 9]): Boolean pure {{ {body} }}\n"
        );
        std::fs::write(directory.path().join("lib.fsl"), source).expect("the library is written");
    };
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile e = \"{EVENTS}\";\n\
         import \"test/lib\" as l;\n\
         record R {{ start: Int[0, 9]; done: Int[0, 9]; stop: Boolean; }}\n\
         temporal Helped using e over (o: R) clock \"c\" on each (a: R) when (a.start > 0) {{\n  \
           eventually[0,5] holds(l::Done(o.done))\n}}\n"
    );
    let run = |state: Option<&str>, records: &[String]| {
        let mut members = json!({"libraries": [{"identity": "test/lib",
            "source": {"file": "lib.fsl", "authority": "test", "identity": "lib",
                "document": "Library", "formal_revision": 1}}]});
        if let Some(state) = state {
            members["state"] = json!(state);
        }
        stream_in(
            directory.path(),
            &unit,
            "Helped",
            json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
            json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
                "binding": {"profile": EVENTS, "clock": "c",
                    "parameters": {"kind": "event_position", "sequence_authority": "c"}}}),
            members,
            records,
        )
        .1
    };
    library("x = 1");
    let saved = run(
        None,
        &[
            record(1, 0, false, None),
            json!({"checkpoint": "saved.json"}).to_string(),
        ],
    );
    assert_eq!(saved["refused"], 0, "{saved}");
    let next = [record(0, 1, false, None)];
    let resumed = run(Some("saved.json"), &next);
    assert_eq!(resumed["refused"], 0, "{resumed}");
    library("x = 2");
    let refused = run(Some("saved.json"), &next);
    assert!(
        refused.to_string().contains("monitor-state-mismatch"),
        "{refused}"
    );
}

/// FR-643-AC-17: the timestamp cover and the clock selections a checkpoint was
/// read under are part of its identity.
#[trace("FR-643-AC-17")]
#[test]
fn a_saved_state_refuses_a_changed_cover_or_clock_selection() {
    let directory = tempfile::tempdir().expect("a private working directory");
    let run = |source: &str,
               name: &str,
               clocks: Value,
               trace: Value,
               members: Value,
               records: &[String]| {
        stream_in(
            directory.path(),
            source,
            name,
            clocks,
            trace,
            members,
            records,
        )
        .1
    };
    let checkpoint = json!({"checkpoint": "saved.json"}).to_string();
    let resume = json!({"state": "saved.json"});
    let stamped = |cover: Option<u64>| {
        let mut trace = json!({"kind": "timestamped", "lower_boundary": "authoritative-origin",
            "binding": {"profile": TIMESTAMPED, "clock": "c",
                "parameters": {"kind": "timestamped_event", "timestamp_unit": "ms"}}});
        if let Some(uncertainty) = cover {
            trace["cover"] = json!({"counter": {"uncertainty": uncertainty}});
        }
        trace
    };
    let clocks = json!({"c": {"kind": "timestamped_event", "timestamp_unit": "ms"}});
    let saved = run(
        &answered(TIMESTAMPED),
        "Answered",
        clocks.clone(),
        stamped(None),
        json!({}),
        &[record(1, 1, false, Some(0)), checkpoint.clone()],
    );
    assert_eq!(saved["refused"], 0, "{saved}");
    let refused = run(
        &answered(TIMESTAMPED),
        "Answered",
        clocks,
        stamped(Some(1)),
        resume.clone(),
        &[],
    );
    assert!(
        refused.to_string().contains("monitor-state-mismatch"),
        "{refused}"
    );

    let timed = "language \"ix:native\" edition \"1-draft\";\n\
        profile t = \"filament.temporal.timed/v1\";\n\
        dimension Time;\n\
        unit s: Time = rational(1, 1);\n\
        unit ms: Time = rational(1, 1000) * s;\n\
        record R { ack: Boolean; }\n\
        temporal Ack using t over (o: R) clock \"c\" on origin {\n  \
          eventually[0 ms, 200 ms] holds(o.ack)\n}\n";
    let selected = |unit: &str| json!({"c": {"kind": "timed", "unit": unit}});
    let sample = json!({"observation": {"sample": {"ack": {"boolean": false}}}, "stamp": "0"});
    let saved = run(
        timed,
        "Ack",
        selected("ms"),
        json!({"kind": "timed"}),
        json!({}),
        &[sample.to_string(), checkpoint],
    );
    assert_eq!(saved["refused"], 0, "{saved}");
    let refused = run(
        timed,
        "Ack",
        selected("s"),
        json!({"kind": "timed"}),
        resume,
        &[],
    );
    assert!(
        refused.to_string().contains("monitor-state-mismatch"),
        "{refused}"
    );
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
        let members = state.map_or_else(|| json!({}), |state| json!({"state": state}));
        let (exit, document, _) = stream_in(
            directory.path(),
            ACCESS,
            "Audited",
            json!({"c": {"kind": "timed", "unit": "position"}}),
            json!({"kind": "timed"}),
            members,
            records,
        );
        (exit, document)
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

/// FR-820-AC-8: with a fixed number of activations left open the time per
/// record does not grow with the log. A call that revalues every position of
/// every open activation takes minutes on the longer log.
#[trace("FR-820-AC-8")]
#[test]
fn open_activations_cost_a_fixed_amount_per_record() {
    let unaudited: Vec<usize> = (900..910).collect();
    for audited in [200, 400] {
        let mut records: Vec<String> = unaudited
            .iter()
            .enumerate()
            .map(|(at, item)| {
                json!({"observation": {"sample": {"kind": {"integer": "0"},
                    "actor": {"integer": "1"}, "item": {"integer": item.to_string()}}},
                    "stamp": at.to_string()})
                .to_string()
            })
            .collect();
        for item in 0..audited {
            for kind in [0, 1] {
                records.push(
                    json!({"observation": {"sample": {"kind": {"integer": kind.to_string()},
                        "actor": {"integer": "1"}, "item": {"integer": item.to_string()}}},
                        "stamp": records.len().to_string()})
                    .to_string(),
                );
            }
        }
        let started = std::time::Instant::now();
        let (_, document) = monitor_accesses(&records);
        let elapsed = started.elapsed();
        println!("{} records, 10 open: {elapsed:?}", records.len());
        assert_eq!(document["refused"], 0, "{document}");
        assert_eq!(document["clauses"][0]["category"], "pending", "{document}");
        assert!(
            elapsed < std::time::Duration::from_secs(40),
            "{} records took {elapsed:?}",
            records.len()
        );
    }
}
