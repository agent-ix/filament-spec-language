// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255 Behavior 15 on the monitor batch run route: a caller override is
//! applied or the request is refused `invalid-request` naming it.

use std::collections::BTreeMap;
use std::path::PathBuf;

use fsl_command::command::{self, RequestOverrides, RunError, RunResult};
use fsl_foundation::{AccountingSetting, Setting};
use ix_trace_rs::trace;
use serde_json::value::RawValue;
use serde_json::{json, Value};

use crate::negotiation::Fr290;

/// A finite monitor program holding `1 + 1 + 1`, which is five expression
/// nodes.
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.infinite-trace/v1\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    record Load { bins: Int[0, 15]; }\n\
    function f using v(): Integer pure { 1 + 1 + 1 }\n\
    temporal StaysLow using t over (s: Load) clock \"steps\" on origin {\n\
        always holds(s.bins <= 6)\n\
    }\n";

/// A directory holding the program, a record stream that only ends, and a
/// batch `native-monitor/2` request over them with `members` added.
fn monitor_request(members: Value) -> (tempfile::TempDir, PathBuf) {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("load.fsl"), SOURCE).unwrap();
    std::fs::write(directory.path().join("records.jsonl"), "{\"end\":true}\n").unwrap();
    let mut request = json!({"format": "native-monitor/2", "accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [], "program": {"source": {"file": "load.fsl", "authority": "monitor-contracts",
            "identity": "load", "document": "LoadMonitor", "formal_revision": 1}},
        "clauses": [{"name": "StaysLow"}], "trace": {"kind": "finite"},
        "records": "records.jsonl"}});
    for (name, member) in members.as_object().unwrap() {
        request["request"][name] = member.clone();
    }
    let path = directory.path().join("monitor.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    (directory, path)
}

fn run(
    path: &std::path::Path,
    overrides: &RequestOverrides<'_>,
) -> Result<RunResult, Box<RunError>> {
    command::run(&fsl_command::command::RunRequest {
        overrides: *overrides,
        ..fsl_command::command::RunRequest::new(path, &Fr290)
    })
}

fn refusal(path: &std::path::Path, overrides: &RequestOverrides<'_>) -> Value {
    run(path, overrides)
        .expect_err("the run refuses")
        .value()
        .expect("a refusal envelope")
}

/// FR-255-AC-32: a monitor request whose source holds five expression nodes,
/// run with the caller's `s3.nodes` at 4, returns `stage_limit_exceeded` with
/// bound 4, count 5 and setting `s3.nodes`.
#[test]
#[trace("FR-255-AC-32")]
fn a_monitor_run_applies_the_callers_stage_limit() {
    let (_directory, path) = monitor_request(json!({}));
    let control = run(&path, &RequestOverrides::default()).expect("the control run completes");
    assert_eq!(control.exit_code, 0);

    let limits = std::collections::BTreeMap::from([(Setting::S3Nodes, 4)]);
    let envelope = refusal(
        &path,
        &RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
    );
    assert_eq!(envelope["code"], "stage_limit_exceeded", "{envelope}");
    let text = envelope.to_string();
    assert!(
        text.contains("S3 node limit 4 reached (5)") && text.contains("--limit s3.nodes=<n>"),
        "{envelope}"
    );
}

/// FR-255 Behavior 15: the caller's clocks reach the monitor's compile, a
/// request that also carries `clocks` is refused, and a clock the program does
/// not declare is refused by name as the request member would be.
#[test]
#[trace("FR-640-AC-14")]
fn a_monitor_run_applies_the_callers_clocks() {
    let spare = json!({"spare": {"kind": "event_position", "sequence_authority": "spare"}});
    let supplied = RawValue::from_string(spare.to_string()).unwrap();
    let overrides = RequestOverrides {
        clocks: Some(&supplied),
        ..Default::default()
    };
    let (_directory, bare) = monitor_request(json!({}));
    let envelope = refusal(&bare, &overrides);
    assert_eq!(envelope["cause"], "unused-clock-selection", "{envelope}");

    let (_directory, doubled) = monitor_request(json!({"clocks": {}}));
    let envelope = refusal(&doubled, &overrides);
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(
        envelope["message"].as_str().unwrap().contains("--clocks"),
        "{envelope}"
    );
}

/// A monitor refuses an output override, while its supported progress bound
/// applies to the actual fingerprinted positions of a progressed stream.
#[test]
#[trace("FR-255-AC-36", "FR-255-AC-62")]
fn a_monitor_run_refuses_an_override_it_cannot_apply() {
    let (directory, path) = monitor_request(json!({}));
    let output = directory.path().join("out.json");
    let envelope = refusal(
        &path,
        &RequestOverrides {
            output: Some(&output),
            ..Default::default()
        },
    );
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(
        envelope["message"].as_str().unwrap().contains("output"),
        "{envelope}"
    );
    assert!(!output.exists());

    let profile = "filament.temporal.event-position.false-extension/v1";
    let clock = json!({"kind": "event_position", "sequence_authority": "steps"});
    let (_stream_directory, stream_path) = monitor_request(json!({
        "clocks": {"steps": clock},
        "trace": {"kind": "progressed", "lower_boundary": "authoritative-origin",
            "binding": {"profile": profile, "clock": "steps", "parameters": clock}}
    }));
    let stream_source = SOURCE
        .replace("filament.temporal.infinite-trace/v1", profile)
        .replace(
            "always holds(s.bins <= 6)",
            "always[0,9] holds(s.bins <= 6)",
        );
    std::fs::write(
        stream_path.parent().unwrap().join("load.fsl"),
        stream_source,
    )
    .unwrap();
    let records = [
        json!({"observation": {"sample": {"bins": {"integer": "1"}}}}),
        json!({"observation": {"sample": {"bins": {"integer": "2"}}}}),
        json!({"observation": {"sample": {"bins": {"integer": "3"}}}}),
        json!({"progress": {"watermark": 2, "completeness": {"complete": {"through": 2}}, "scope": "open", "execution": "open"}}),
        json!({"end": true}),
    ];
    let spelled = records
        .iter()
        .map(|record| format!("{record}\n"))
        .collect::<String>();
    std::fs::write(stream_path.parent().unwrap().join("records.jsonl"), spelled).unwrap();
    for bound in [3, 2] {
        let limits = BTreeMap::from([(Setting::ProgressCoveredPositions, bound)]);
        let result = run(
            &stream_path,
            &RequestOverrides {
                limits: Some(&limits),
                ..Default::default()
            },
        );
        let completed = match result {
            Ok(completed) => completed,
            Err(error) => panic!(
                "valid progressed stream with bound {bound}: cause={:?}; envelope={}",
                error.cause,
                error.value().unwrap()
            ),
        };
        let document: Value = serde_json::from_str(&completed.value.to_string()).unwrap();
        if bound == 3 {
            assert_eq!(completed.exit_code, 0, "{document}");
            assert_eq!(document["summary"]["records"], 5, "{document}");
            assert_eq!(document["summary"]["refused"], 0, "{document}");
        } else {
            assert_eq!(completed.exit_code, 22, "{document}");
            let disposition = &document["summary"]["clauses"][0]["disposition"];
            assert_eq!(
                disposition["temporal"]["kind"], "progress-limit-reached",
                "{document}"
            );
            assert_eq!(disposition["temporal"]["limit"], "node count", "{document}");
            assert_eq!(disposition["temporal"]["value"], "2", "{document}");
            assert_eq!(
                disposition["temporal"]["setting"], "progress.covered_positions",
                "{document}"
            );
        }
    }
}

/// FR-255 Behavior 15: the caller's accounting counter reaches the stream,
/// whose `incomplete` outcome names it.
#[test]
#[trace("FR-255-AC-39")]
fn a_monitor_run_applies_the_callers_accounting_counter() {
    let (directory, path) = monitor_request(json!({}));
    std::fs::write(
        directory.path().join("records.jsonl"),
        "{\"observation\":{\"sample\":{\"bins\":{\"integer\":\"2\"}}}}\n{\"end\":true}\n",
    )
    .unwrap();
    let accounting = BTreeMap::from([(AccountingSetting::WorkUnits, 0)]);
    let result = run(
        &path,
        &RequestOverrides {
            accounting: Some(&accounting),
            ..Default::default()
        },
    )
    .expect("an exhausted budget settles, it does not refuse");
    let document = result.value.to_string();
    assert_eq!(result.exit_code, 22, "{document}");
    assert!(document.contains(r#""limit":"work_units""#), "{document}");
}
