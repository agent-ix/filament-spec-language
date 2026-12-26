// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-350-AC-35: the `native-monitor/1` batch wire admits a listed snapshot at
//! the second trace position and reports its admission refusal at that
//! position and record. FR-330-AC-3 and FR-283-AC-13 keep the clause's own
//! admit refusals (an `over` naming no object) as clause refusals.
//!
//! Behaviour followed: the position the refusal names is the trace position
//! of the refused snapshot (AC-35 "at that position and record"), as the
//! whole-trace route and the typed `trace position N:` diagnostic report it.
//! The FSpec RUN002 `native_bad_snapshot` expected value (record 1, position
//! 0, "clause `Reach`: ...") records the earlier clause-level behaviour and
//! differs on exactly those two members.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
    model M = \"test/counter\";\n\
    temporal Reach using t over (c: M::Counter) clock \"model-steps\" on origin {\n\
        eventually[0,2] holds(c.value = 2)\n\
    }\n";

fn snapshot(index: usize, value: &str, observation: &str) -> Value {
    json!({"format":"filament.state.snapshot/v1",
        "identity":{"authority":"test","identity":format!("f-{index}")},
        "observation":observation,"model":{"identity":"test/counter"},
        "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":"ix://test/counter/counters","complete":true,
            "objects":[{"key":"c1","type":"ix://test/counter/Counter",
                "fields":{"value":{"integer":value}}}]}]})
}

/// Run the counter batch over `records` (lines) with `s0`, `s1`, `s2` listed
/// and the clause's `over` key `key`; the complete monitor-run document.
fn batch(second_observation: &str, key: &str, records: &[&str]) -> Value {
    batch_with_empty_second_population(second_observation, "current", key, records, false)
}

fn batch_with_empty_second_population(
    second_observation: &str,
    third_observation: &str,
    key: &str,
    records: &[&str],
    empty_second_population: bool,
) -> Value {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    std::fs::write(path.join("unit.native"), UNIT).unwrap();
    std::fs::write(
        path.join("counter.semantic-ir.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    for (index, (value, observation)) in [
        ("0", "current"),
        ("1", second_observation),
        ("2", third_observation),
    ]
    .into_iter()
    .enumerate()
    {
        let mut document = snapshot(index, value, observation);
        if index == 1 && empty_second_population {
            document["populations"][0]["objects"] = json!([]);
        }
        std::fs::write(
            path.join(format!("s{index}.json")),
            serde_json::to_vec(&document).unwrap(),
        )
        .unwrap();
    }
    let lines: String = records.iter().map(|line| format!("{line}\n")).collect();
    std::fs::write(path.join("records.jsonl"), lines).unwrap();
    let request = json!({"format":"native-monitor/1","request":{
        "program":{"source":{"file":"unit.native","authority":"test","identity":"counter-monitor","document":"CounterMonitor","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"counter.semantic-ir.json","authority":"test","identity":"counter-model","document":"CounterModel","formal_revision":1}}],
        "clauses":[{"name":"Reach","over":{"reference":{"population":"ix://test/counter/counters","key":key}}}],
        "trace":{"kind":"finite"},
        "observations":{"s0":"s0.json","s1":"s1.json","s2":"s2.json"},
        "records":"records.jsonl"}});
    let file = path.join("monitor.json");
    std::fs::write(&file, serde_json::to_vec(&request).unwrap()).unwrap();
    command::run(&mut fsl_command::command::RunRequest {
        limits: command::RunLimits::default(),
        overrides: command::RequestOverrides::default(),
        ..fsl_command::command::RunRequest::new(&file, &mut crate::negotiation::Fr290)
    })
    .expect("the batch run completes")
    .value
    .as_value()
    .clone()
}

const TWO: [&str; 2] = ["{\"observation\":\"s0\"}", "{\"observation\":\"s1\"}"];
const THREE: [&str; 3] = [
    "{\"observation\":\"s0\"}",
    "{\"observation\":\"s1\"}",
    "{\"observation\":\"s2\"}",
];

/// The events and summary clause for a first snapshot followed by one
/// refused input, then the false-extension finish.
fn first_position() -> (Value, Value, Value) {
    let disposition = json!({"category":"violation","stage":"evaluate",
        "temporal":{"counterexample":{"fairness":[],"initial_state":null,
            "interval":{"lower":"0","upper":"2"},"kind":"formula","loop":[],
            "over_binding":null,"prefix":[{"document":{"authority":"test","identity":"f-0"}}],
            "trace":"observed","trace_position":0},"kind":"violated","position":0},
        "truth":false});
    let event = json!({"basis":"closed-scope","category":"violation","clause":"Reach",
        "disposition":disposition,"format":"filament.monitor-event/1",
        "position":0,"record":0,"settled":false});
    let clause = json!({"basis":"closed-scope","category":"violation","clause":"Reach",
        "disposition":disposition,"settled":false,
        "breaches":1,"breaches_complete":true,
        "settlement":{"step":"1","trigger":"finish"}});
    let finish = json!({"basis":"closed-scope","category":"violation","clause":"Reach",
        "disposition":disposition,"format":"filament.monitor-event/1",
        "position":0,"record":2,"settled":true,
        "settlement":{"step":"1","trigger":"finish"}});
    (event, finish, clause)
}

fn refusal_event(
    position: u64,
    record: u64,
    code: &str,
    cause: &str,
    details: Value,
    message: &str,
) -> Value {
    json!({"basis":"unavailable","category":"refusal","clause":null,
        "disposition":{"artifacts":[],"category":"refusal",
            "diagnostics":[{"cause":cause,"code":code,"details":details,"locus":null,"message":message}],
            "format":"filament-outcome/1","items":[],"last_stage":"S6a","operation":"monitor","result":null},
        "format":"filament.monitor-event/1","position":position,"record":record,"settled":false})
}

/// FR-350-AC-35: a valid listed snapshot at the second position that fails
/// the owning snapshot admission (`observation: pre`, not `current`) is the
/// Admission refusal at position 1 and record 1; the whole document is
/// compared.
#[test]
#[trace("FR-350-AC-35")]
fn a_valid_second_snapshot_failing_admission_refuses_at_its_position_and_record() {
    let (first_event, finish, clause) = first_position();
    let expected = json!({
        "events":[first_event, refusal_event(1, 1, "wrong_snapshot", "wrong-observation", Value::Null,
            "trace position 1: admission refused: wrong_snapshot/wrong-observation"), finish],
        "format":"filament.monitor-run/1",
        "summary":{"clauses":[clause],"format":"filament.monitor-summary/1",
            "records":2,"refused":1,"checked":1,"violations":1,"gaps":1}});
    assert_eq!(batch("pre", "c1", &TWO), expected);
}

#[test]
#[trace("FR-350-AC-35")]
fn an_admitted_second_snapshot_is_not_refused() {
    let document = batch("current", "c1", &TWO);
    assert!(
        document["events"]
            .as_array()
            .unwrap()
            .iter()
            .all(|event| event["category"] != "refusal"),
        "{document}"
    );
    assert_eq!(document["summary"]["refused"], 0, "{document}");
}

/// FR-350-AC-35: a complete later population that omits the clause's
/// position-0 `over` object is refused before field evaluation.
#[test]
#[trace("FR-350-AC-35")]
fn a_complete_empty_second_population_refuses_the_bound_object_at_its_position() {
    let (first_event, finish, clause) = first_position();
    let expected = json!({
        "events":[first_event, refusal_event(1, 1, "invalid_runtime_input", "wrong-role-mapping",
            json!({"object":"c1","population":"ix://test/counter/counters"}),
            "trace position 1: admission refused: invalid_runtime_input/wrong-role-mapping (object=c1, population=ix://test/counter/counters)"), finish],
        "format":"filament.monitor-run/1",
        "summary":{"clauses":[clause],"format":"filament.monitor-summary/1",
            "records":2,"refused":1,"checked":1,"violations":1,"gaps":1}});
    let document = batch_with_empty_second_population("current", "current", "c1", &TWO, true);
    assert_eq!(document, expected);
}

/// FR-350-AC-35: an earlier missing bound object refusal wins over a later
/// snapshot's unrelated admission failure.
#[test]
#[trace("FR-350-AC-35")]
fn a_later_bad_snapshot_is_reported_after_the_empty_population_attempt() {
    let document = batch_with_empty_second_population("current", "pre", "c1", &THREE, true);
    let refusals: Vec<&Value> = document["events"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|event| event["category"] == "refusal")
        .collect();
    assert_eq!(refusals.len(), 2, "{document}");
    assert_eq!(refusals[0]["record"], 1, "{document}");
    assert_eq!(refusals[0]["position"], 1, "{document}");
    assert_eq!(
        refusals[0]["disposition"]["diagnostics"][0]["cause"], "wrong-role-mapping",
        "{document}"
    );
    assert_eq!(refusals[1]["record"], 2, "{document}");
    assert_eq!(refusals[1]["position"], 1, "{document}");
    assert_eq!(
        refusals[1]["disposition"]["diagnostics"][0]["cause"], "wrong-observation",
        "{document}"
    );
}

/// FR-330-AC-3, FR-283-AC-13: an `over` naming no object is the clause's own
/// admit refusal, not a position's admission, even with valid snapshots.
#[test]
#[trace("FR-330-AC-3", "FR-283-AC-13", "FR-350-AC-35")]
fn an_over_naming_no_object_stays_a_clause_refusal() {
    let document = batch("current", "ghost", &TWO);
    let refusals: Vec<&Value> = document["events"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|event| event["category"] == "refusal")
        .collect();
    assert!(!refusals.is_empty(), "{document}");
    for event in refusals {
        let message = event["disposition"]["diagnostics"][0]["message"]
            .as_str()
            .unwrap();
        assert!(
            message.starts_with(
                "clause `Reach`: admission refused: invalid_runtime_input/wrong-role-mapping"
            ),
            "{document}"
        );
    }
}

/// FR-330-AC-3, FR-350-AC-35: a later snapshot admission failure remains
/// visible when the clause's `over` key did not bind at position 0.
#[test]
#[trace("FR-330-AC-3", "FR-350-AC-35")]
fn a_later_snapshot_admission_failure_precedes_an_unbound_over_refusal() {
    let document = batch("pre", "ghost", &TWO);
    let refusal = document["events"]
        .as_array()
        .unwrap()
        .iter()
        .find(|event| event["category"] == "refusal" && event["record"] == 1)
        .unwrap();
    assert_eq!(refusal["record"], 1, "{document}");
    assert_eq!(refusal["position"], 0, "{document}");
    assert_eq!(
        refusal["disposition"]["diagnostics"][0]["cause"], "wrong-observation",
        "{document}"
    );
}

/// FR-644-AC-6: a record the stream does not take is a `refusal` event,
/// `invalid-request`, naming the member, with its reason; a repeated member
/// is named however its second spelling escapes it.
#[test]
#[trace("FR-644-AC-6")]
fn a_refused_record_names_its_member_and_reason() {
    let document = batch(
        "current",
        "c1",
        &[
            r#"{"end":"closed"}"#,
            r#"{"observation":"s0","\u006fbservation":"s1"}"#,
        ],
    );
    let refused: Vec<(&Value, &Value, &Value)> = document["events"]
        .as_array()
        .unwrap()
        .iter()
        .map(|event| &event["disposition"])
        .filter(|disposition| disposition["category"] == "refusal")
        .map(|disposition| {
            (
                &disposition["cause"],
                &disposition["member"],
                &disposition["message"],
            )
        })
        .collect();
    let invalid = json!("invalid-request");
    let end = (
        json!("end"),
        json!("is true; the stream ends, the trace takes no closure"),
    );
    let repeated = (json!("observation"), json!("duplicate JSON member"));
    assert_eq!(
        refused,
        [
            (&invalid, &end.0, &end.1),
            (&invalid, &repeated.0, &repeated.1)
        ],
        "{document}"
    );
}

const LOAD: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.infinite-trace/v1\";\n\
    record Load { bins: Int[0, 15]; }\n\
    temporal StaysLow using t over (s: Load) clock \"steps\" on origin {\n\
        always holds(s.bins <= 6)\n\
    }\n";

fn sample_batch(values: &[u8]) -> Vec<Value> {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    std::fs::write(path.join("load.fsl"), LOAD).unwrap();
    let lines: String = values
        .iter()
        .map(|value| {
            format!(
                "{}\n",
                json!({"observation":{"sample":{"bins":{"integer":value.to_string()}}}})
            )
        })
        .collect();
    std::fs::write(path.join("records.jsonl"), lines).unwrap();
    let request = json!({"format":"native-monitor/1","request":{
        "models":[],"program":{"source":{"file":"load.fsl","authority":"monitor-contracts",
            "identity":"load","document":"LoadMonitor","formal_revision":1}},
        "clauses":[{"name":"StaysLow"}],"trace":{"kind":"finite"},"records":"records.jsonl"}});
    let file = path.join("monitor.json");
    std::fs::write(&file, serde_json::to_vec(&request).unwrap()).unwrap();
    let document = command::run(&mut fsl_command::command::RunRequest {
        limits: command::RunLimits::default(),
        overrides: command::RequestOverrides::default(),
        ..fsl_command::command::RunRequest::new(&file, &mut crate::negotiation::Fr290)
    })
    .expect("the batch run completes")
    .value
    .as_value()
    .clone();
    document["events"].as_array().unwrap().clone()
}

/// The sample route's Admission refusal sits at the position it names (the
/// refused record's own position, 0 for the first record), as the snapshot
/// route does, not at the previous observation's position.
#[test]
#[trace("FR-350-AC-35")]
fn a_sample_admission_refusal_event_sits_at_its_own_position() {
    let events = sample_batch(&[2, 99]);
    let refusal = events.iter().find(|e| e["category"] == "refusal").unwrap();
    assert_eq!(
        (&refusal["record"], &refusal["position"]),
        (&json!(1), &json!(1))
    );
    let events = sample_batch(&[99, 2]);
    let refusal = events.iter().find(|e| e["category"] == "refusal").unwrap();
    assert_eq!(
        (&refusal["record"], &refusal["position"]),
        (&json!(0), &json!(0))
    );
}
