// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-350-AC-35: the `native-monitor/1` batch wire admits a listed snapshot at
//! the second trace position and reports its admission refusal at that
//! position and record.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
    model M = \"test/counter\";\n\
    temporal Reach using t over (c: M::Counter) clock \"model-steps\" on origin {\n\
        eventually[0,2] holds(c.value = 2)\n\
    }\n";

fn snapshot(index: usize, value: &str) -> Value {
    json!({"format":"filament.state.snapshot/v1",
        "identity":{"authority":"test","identity":format!("f-{index}")},
        "observation":"current","model":{"identity":"test/counter"},
        "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":"ix://test/counter/counters","complete":true,
            "objects":[{"key":"c1","type":"ix://test/counter/Counter",
                "fields":{"value":{"integer":value}}}]}]})
}

fn batch(second: &str) -> Value {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    std::fs::write(path.join("unit.native"), UNIT).unwrap();
    std::fs::write(
        path.join("counter.semantic-ir.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    for (index, value) in ["0", second, "2"].into_iter().enumerate() {
        std::fs::write(
            path.join(format!("s{index}.json")),
            serde_json::to_vec(&snapshot(index, value)).unwrap(),
        )
        .unwrap();
    }
    std::fs::write(
        path.join("records.jsonl"),
        "{\"observation\":\"s0\"}\n{\"observation\":\"s1\"}\n{\"observation\":\"s2\"}\n",
    )
    .unwrap();
    let request = json!({"format":"native-monitor/1","request":{
        "program":{"source":{"file":"unit.native","authority":"test","identity":"counter-monitor","document":"CounterMonitor","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"counter.semantic-ir.json","authority":"test","identity":"counter-model","document":"CounterModel","formal_revision":1}}],
        "clauses":[{"name":"Reach","over":{"reference":{"population":"ix://test/counter/counters","key":"c1"}}}],
        "trace":{"kind":"finite"},
        "observations":{"s0":"s0.json","s1":"s1.json","s2":"s2.json"},
        "records":"records.jsonl"}});
    let file = path.join("monitor.json");
    std::fs::write(&file, serde_json::to_vec(&request).unwrap()).unwrap();
    command::run_with_limits_and_overrides(
        &file,
        command::RunLimits::default(),
        &command::RequestOverrides::default(),
        &crate::negotiation::Fr290,
    )
    .expect("the batch run completes")
    .value
    .as_value()
    .clone()
}

#[test]
#[trace("FR-350-AC-35")]
fn an_unadmitted_second_snapshot_refuses_at_its_position_and_record() {
    let document = batch("not-an-integer");
    let events = document["events"].as_array().expect("events");
    let refusal = events
        .iter()
        .find(|event| event["category"] == "refusal")
        .unwrap_or_else(|| panic!("a refusal event: {document}"));
    assert_eq!(refusal["record"], 1, "{document}");
    assert_eq!(refusal["position"], 1, "{document}");
    assert_eq!(refusal["clause"], Value::Null, "{document}");
    assert!(
        refusal["disposition"]["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .starts_with("trace position 1:"),
        "{document}"
    );
    assert_eq!(
        refusal["disposition"]["diagnostics"][0]["details"]["field"],
        "value",
        "{document}"
    );
}

#[test]
#[trace("FR-350-AC-35")]
fn an_admitted_second_snapshot_is_not_refused() {
    let document = batch("1");
    assert!(
        document["events"]
            .as_array()
            .unwrap()
            .iter()
            .all(|event| event["category"] != "refusal"),
        "{document}"
    );
}
