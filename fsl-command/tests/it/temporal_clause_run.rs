// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-312-AC-7: temporal lasso requests run through the public command route.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile t = \"filament.temporal.infinite-trace/v1\";\n\
    model M = \"test/counter\";\n\
    temporal Reaches using t over (c: M::Counter) clock \"model-steps\" on origin { eventually holds(c.value = 2) }\n";

fn source() -> Value {
    json!({"file":"unit.native", "authority":"tests", "identity":"test:qsl-3178:temporal",
        "document":"TemporalClauseRun", "formal_revision":1})
}

fn write_request(directory: &Path, name: &str, request: &Value) -> PathBuf {
    let path = directory.join(name);
    std::fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
    path
}

fn base_request(trace: Value) -> Value {
    json!({"format":"native-run/1", "request": {
        "models":[{"format":"semantic-ir/2.0.0", "source": {
            "file":"counter.semantic-ir.json", "authority":"tests",
            "identity":"test:counter:model", "document":"Counter", "formal_revision":1}}],
        "program":{"source":source()},
        "clause": {
            "selection":{"temporal":{"name":"Reaches", "trace":trace,
                "over":{"reference":{"population":"ix://test/counter/counters", "key":"c1"}}}},
            "observations":{"s0":"s0.json", "s1":"s1.json", "s2":"s2.json"}
        }
    }})
}

fn snapshot(key: &str, value: i64) -> Value {
    json!({"format":"filament.state.snapshot/v1",
        "identity":{"authority":"tests", "identity":format!("test:qsl-3178:{key}")},
        "observation":"current", "model":{"identity":"test/counter"},
        "anchor":{"kind":"initialization", "name":"start"},
        "populations":[{"population":"ix://test/counter/counters", "complete":true,
            "objects":[{"key":"c1", "type":"ix://test/counter/Counter",
                "fields":{"value":{"integer":value.to_string()}}}]}]
    })
}

fn setup(directory: &Path) {
    std::fs::write(directory.join("unit.native"), UNIT).unwrap();
    std::fs::write(
        directory.join("counter.semantic-ir.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    for (key, value) in [("s0", 0), ("s1", 1), ("s2", 2)] {
        std::fs::write(
            directory.join(format!("{key}.json")),
            serde_json::to_vec(&snapshot(key, value)).unwrap(),
        )
        .unwrap();
    }
}

fn run(path: &Path) -> (u8, Value) {
    match command::run(&mut fsl_command::command::RunRequest::new(
        path,
        &mut crate::negotiation::Fr290,
    )) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

#[test]
#[trace("FR-312-AC-7")]
fn temporal_lasso_run_phases_preserve_canonical_outcome_bytes() {
    use command::{AnalyzePhase, AnalyzePhaseObservation, RunRequest};

    let directory = tempfile::tempdir().unwrap();
    setup(directory.path());
    let request = base_request(json!({"lasso":{"prefix":[], "loop":["s0", "s1", "s2"]}}));
    let path = write_request(directory.path(), "observed.json", &request);
    let ordinary = command::run(&mut RunRequest::new(&path, &mut crate::negotiation::Fr290))
        .expect("ordinary lasso execution");
    let phases = std::cell::RefCell::new(Vec::new());
    let observed = command::run_observing_phases(
        &mut RunRequest::new(&path, &mut crate::negotiation::Fr290),
        &|event: AnalyzePhaseObservation| phases.borrow_mut().push(event.phase),
    )
    .expect("observed lasso execution");

    assert_eq!(ordinary.exit_code, 0);
    assert_eq!(observed.exit_code, ordinary.exit_code);
    assert_eq!(
        observed.value.to_bytes().unwrap(),
        ordinary.value.to_bytes().unwrap(),
    );
    assert_eq!(
        phases.into_inner(),
        [
            AnalyzePhase::Intake,
            AnalyzePhase::Preparation,
            AnalyzePhase::Preparation,
            AnalyzePhase::Evaluation,
            AnalyzePhase::Settlement,
        ]
    );
}

#[test]
#[trace("TC-1160", "FR-312-AC-7")]
fn temporal_lassos_run_and_success_matches_the_in_process_report_bytes() {
    let directory = tempfile::tempdir().unwrap();
    setup(directory.path());

    let violation_request = base_request(json!({"lasso":{"prefix":[], "loop":["s0", "s1"]}}));
    let violation_path = write_request(directory.path(), "violation.json", &violation_request);
    let violation_result = command::run(&mut fsl_command::command::RunRequest::new(
        &violation_path,
        &mut crate::negotiation::Fr290,
    ))
    .expect("the violation request runs through the command");
    let exit = violation_result.exit_code;
    let violation = violation_result.value.as_value().clone();
    assert_eq!(exit, 10, "{violation}");
    assert_eq!(violation["format"], "native-run-result/2", "{violation}");
    assert_eq!(violation["disposition"]["stage"], "evaluate", "{violation}");
    assert_eq!(
        violation["disposition"]["category"], "violation",
        "{violation}"
    );
    assert_eq!(violation["disposition"]["truth"], false, "{violation}");
    assert_eq!(violation["basis"], "closed-scope", "{violation}");
    assert!(violation.get("witness").is_none(), "{violation}");
    assert_eq!(
        violation["disposition"]["temporal"]["kind"], "violated",
        "{violation}"
    );
    assert_eq!(
        violation["disposition"]["temporal"]["position"], 0,
        "{violation}"
    );
    let counterexample = &violation["disposition"]["temporal"]["counterexample"];
    assert_eq!(counterexample["trace"], "observed", "{violation}");
    assert_eq!(counterexample["kind"], "formula", "{violation}");
    assert_eq!(counterexample["initial_state"], Value::Null, "{violation}");
    assert_eq!(counterexample["prefix"], json!([]), "{violation}");
    assert_eq!(
        counterexample["loop"],
        json!([
            {"document":{"authority":"tests", "identity":"test:qsl-3178:s0"}},
            {"document":{"authority":"tests", "identity":"test:qsl-3178:s1"}}
        ]),
        "{violation}"
    );
    assert_eq!(counterexample["over_binding"], Value::Null, "{violation}");
    assert_eq!(counterexample["fairness"], json!([]), "{violation}");
    assert_eq!(counterexample["interval"], Value::Null, "{violation}");
    assert_eq!(counterexample["trace_position"], 0, "{violation}");
    let command_bytes = violation_result
        .value
        .to_bytes()
        .expect("the command writes canonical result bytes");
    let rfc8785_bytes = fsl_foundation::canonical_json::encode(&violation)
        .expect("the violation result has RFC 8785 bytes");
    assert_eq!(
        command_bytes, rfc8785_bytes,
        "the violation bytes are RFC 8785"
    );

    let success_request = base_request(json!({"lasso":{"prefix":[], "loop":["s0", "s1", "s2"]}}));
    let success_path = write_request(directory.path(), "success.json", &success_request);
    let (exit, success) = run(&success_path);
    assert_eq!(exit, 0, "{success}");
    assert_eq!(success["format"], "native-run-result/2", "{success}");
    assert_eq!(success["disposition"]["stage"], "evaluate", "{success}");
    assert_eq!(success["disposition"]["category"], "success", "{success}");

    let request = command::read_clause_run_request(&success_path).expect("the request is admitted");
    let cancel = request.cancel.clone();
    let (report, selection) = fsl_replay_clause::spine::clause::run_clause_retaining_selection(
        request,
        &cancel,
    )
    .expect("the in-process clause request runs");
    let in_process = fsl_replay::spine::write_clause_run_result_for(&report, Some(&selection))
        .expect("the in-process report writes as native-run-result/2");
    let command_bytes = command::run(&mut fsl_command::command::RunRequest::new(
        &success_path,
        &mut crate::negotiation::Fr290,
    ))
    .expect("the same request runs through the command")
    .value
    .to_bytes()
    .expect("the command result has canonical bytes");
    assert_eq!(
        command_bytes, in_process,
        "the command and in-process reports are byte-identical"
    );
}

fn invocation_document() -> Value {
    json!({"format":"filament.state.invocation/v1",
        "identity":{"authority":"tests", "identity":"test:qsl-3178:invocation"},
        "model":{"identity":"test/counter"}, "context":"ix://test/counter/Counter",
        "operation":"inc", "self":{"population":"ix://test/counter/counters", "key":"c1"},
        "pre":{"identity":{"authority":"tests", "identity":"test:qsl-3178:s0"}},
        "post":{"identity":{"authority":"tests", "identity":"test:qsl-3178:s1"}},
        "parameters":{}, "result":null, "created":[], "deleted":[]
    })
}

#[test]
#[trace("TC-1160", "FR-312-AC-7", "FR-312-AC-18")]
fn malformed_temporal_trace_requests_refuse_at_request_stage() {
    let directory = tempfile::tempdir().unwrap();
    setup(directory.path());
    std::fs::write(
        directory.path().join("invocation.json"),
        serde_json::to_vec(&invocation_document()).unwrap(),
    )
    .unwrap();
    let mut pre = snapshot("pre", 0);
    pre["observation"] = json!("pre");
    std::fs::write(
        directory.path().join("pre.json"),
        serde_json::to_vec(&pre).unwrap(),
    )
    .unwrap();

    let mut invocation_key = base_request(json!({"lasso":{"prefix":[], "loop":["inv"]}}));
    invocation_key["request"]["clause"]["observations"]["inv"] = json!("invocation.json");
    let mut pre_key = base_request(json!({"lasso":{"prefix":[], "loop":["pre"]}}));
    pre_key["request"]["clause"]["observations"]["pre"] = json!("pre.json");
    let model_trace = base_request(json!({"model":{}}));
    let both_kinds = base_request(json!({"finite":["s0"], "lasso":{"prefix":[], "loop":["s0"]}}));
    let mut unknown_temporal_member = base_request(json!({"lasso":{"prefix":[], "loop":["s0"]}}));
    unknown_temporal_member["request"]["clause"]["selection"]["temporal"]["unexpected"] =
        json!(true);

    for (name, request, named) in [
        ("invocation-key", invocation_key, "trace"),
        ("pre-key", pre_key, "trace"),
        ("model-trace", model_trace, "initial"),
        ("two-trace-kinds", both_kinds, "trace"),
        ("unknown-member", unknown_temporal_member, "unexpected"),
    ] {
        let path = write_request(directory.path(), &format!("{name}.json"), &request);
        let (exit, refusal) = run(&path);
        assert_eq!(exit, 20, "{name}: {refusal}");
        assert_eq!(refusal["stage"], "request", "{name}: {refusal}");
        assert_eq!(refusal["code"], "invalid-request", "{name}: {refusal}");
        let message = refusal["message"]
            .as_str()
            .expect("the refusal carries its request diagnostic message");
        assert!(
            message.contains(named),
            "{name} diagnostic does not name {named}: {message}"
        );
        assert!(
            refusal.get("disposition").is_none(),
            "{name} wrote a result: {refusal}"
        );
    }

    let empty = base_request(json!({"finite":[]}));
    let path = write_request(directory.path(), "empty-finite.json", &empty);
    let (exit, result) = run(&path);
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["disposition"]["stage"], "evaluate", "{result}");
    assert_eq!(result["disposition"]["category"], "refusal", "{result}");
    assert_eq!(
        result["disposition"]["refusal"]["code"], "invalid_runtime_input",
        "{result}"
    );
    assert_eq!(
        result["disposition"]["refusal"]["cause"], "invalid-value",
        "{result}"
    );
}
