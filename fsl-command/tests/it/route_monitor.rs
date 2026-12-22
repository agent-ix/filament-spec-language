// SPDX-License-Identifier: AGPL-3.0-or-later
//! Incremental monitor vectors over the published, unmodified JSONL records.

use filament_exact::Cancel;
use fsl_analyze::monitor_session::MonitorTraceKind;
use fsl_command::command::monitor::{
    validate_summary_context, MONITOR_EVENT_SCHEMA_1, MONITOR_SUMMARY_SCHEMA_1,
};
use fsl_command::command::{
    self, CommandLimits, MonitorPreparationLimits, MonitorProviders, RunLimits,
};
use ix_trace_rs::trace;
use serde_json::Value;
use std::io::BufRead;

fn published(name: &str) -> &'static [u8] {
    let path = format!("proposals/conformance-corpus-v1/fixtures/inputs/run-004-{name}");
    filament_specification::published_file(&path).unwrap_or_else(|| panic!("missing {path}"))
}

fn schema(text: &str) -> jsonschema::JSONSchema {
    jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&serde_json::from_str(text).unwrap())
        .unwrap()
}

fn check_line(bytes: &[u8], schema: &jsonschema::JSONSchema) -> Value {
    let value: Value = serde_json::from_slice(bytes).unwrap();
    assert_eq!(
        fsl_foundation::canonical_json::encode(&value).unwrap(),
        bytes
    );
    assert!(schema.is_valid(&value), "{value}");
    value
}

fn monitor(case: &str, expected: &[u8]) -> (u8, Vec<Value>, Value) {
    let dir = tempfile::tempdir().unwrap();
    let mut request: Value =
        serde_json::from_slice(published(&format!("{case}-monitor.json"))).unwrap();
    // The stream entry takes its records separately. Use the original
    // bytes, including order and record boundaries, without parsing them.
    let records = request["request"]
        .as_object_mut()
        .unwrap()
        .remove("records")
        .unwrap();
    assert_eq!(records, format!("run-004-{case}-records.jsonl"));
    let source = format!("run-004-{case}.native");
    std::fs::write(
        dir.path().join(&source),
        published(&format!("{case}.native")),
    )
    .unwrap();
    let path = dir.path().join("monitor.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let kind = match request["request"]["trace"]["kind"].as_str() {
        Some("finite") => MonitorTraceKind::Finite,
        Some("timestamped") => MonitorTraceKind::Timestamped,
        other => panic!("unexpected RUN-004 trace kind {other:?}"),
    };
    let mut lines = Vec::new();
    let summary = command::monitor(
        &path,
        BufRead::split(published(&format!("{case}-records.jsonl")), b'\n'),
        &mut |event| {
            lines.extend(event.to_bytes().unwrap());
            lines.push(b'\n');
        },
        MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &CommandLimits::monitor(MonitorPreparationLimits {
            work: 16_777_216,
            storage: 268_435_456,
        }),
        &Cancel::new(),
    )
    .expect("published stream request");
    lines.extend(summary.to_bytes().unwrap());
    lines.push(b'\n');
    assert_eq!(lines, expected, "RUN-004 {case} stream");
    let mut records = lines.strip_suffix(b"\n").unwrap().split(|b| *b == b'\n');
    let last = check_line(
        records.next_back().unwrap(),
        &schema(MONITOR_SUMMARY_SCHEMA_1),
    );
    validate_summary_context(&last, kind).unwrap();
    let event_schema = schema(MONITOR_EVENT_SCHEMA_1);
    let events = records
        .map(|line| check_line(line, &event_schema))
        .collect();
    (summary.exit_code, events, last)
}

#[test]
#[trace("FR-644-AC-12")]
fn run_004_settles_both_clauses_on_the_third_observation() {
    let (exit, events, summary) = monitor(
        "positive",
        include_bytes!("../fixtures/monitor-golden/run-004-positive.jsonl"),
    );
    assert_eq!(exit, 10, "{events:?} {summary}");
    assert_eq!(events.len(), 4, "{events:?}");
    for (i, (name, category, truth)) in
        [("Reaches", "success", true), ("Never", "violation", false)]
            .into_iter()
            .enumerate()
    {
        let pending = &events[i];
        assert_eq!(pending["clause"], name);
        assert_eq!(pending["record"], 0);
        assert_eq!(pending["category"], "pending");
        let settled = &events[i + 2];
        assert_eq!(settled["clause"], name);
        assert_eq!(settled["record"], 2);
        assert_eq!(settled["settled"], true);
        assert_eq!(settled["category"], category);
        assert_eq!(settled["disposition"]["truth"], truth);
        let final_status = &summary["clauses"][i];
        assert_eq!(final_status["clause"], name);
        assert_eq!(final_status["disposition"], settled["disposition"]);
        assert_eq!(final_status["settlement"], settled["settlement"]);
    }
    assert_eq!(summary["records"], 5);
    assert_eq!(summary["refused"], 0);
}

#[test]
#[trace("FR-644-AC-12")]
fn run_004_refuses_the_late_observation_and_keeps_the_ledger() {
    let (exit, events, summary) = monitor(
        "refusal",
        include_bytes!("../fixtures/monitor-golden/run-004-refusal.jsonl"),
    );
    assert_eq!(exit, 0, "{events:?} {summary}");
    assert_eq!(events.len(), 2, "{events:?}");
    assert_eq!(events[0]["category"], "pending");
    let refusal = &events[1];
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["record"], 4);
    assert_eq!(refusal["position"], 1);
    let diagnostic = &refusal["disposition"]["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_runtime_input", "{refusal}");
    assert_eq!(diagnostic["cause"], "invalid-value");
    assert_eq!(
        diagnostic["message"],
        "the supplied progress contradicts the retained ledger"
    );
    assert_eq!(summary["records"], 5);
    assert_eq!(summary["refused"], 1);
    assert_eq!(summary["clauses"][0]["category"], "pending");
    let ledger = &summary["ledger"]["entries"][0];
    assert_eq!(ledger["watermark"], 2);
    assert_eq!(ledger["completeness"]["complete"]["through"], 2);
    let covered = ledger["covered"].as_array().unwrap();
    assert_eq!(covered.len(), 2);
    assert_eq!(covered[0]["stamp"], 0);
    assert_eq!(covered[1]["stamp"], 2);
}
