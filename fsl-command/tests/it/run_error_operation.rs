// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public command binds failures before projecting their outcome.

use std::path::Path;

use filament_exact::Cancel;
use fsl_command::command::{self, CommandLimits, ExportSelection, RunError, RunLimits, RunRequest};
use fsl_replay::Operation;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::negotiation::Fr290;
use crate::package_run::{compile_graph, graph_clause, source};

#[track_caller]
fn refusal<T>(result: Result<T, Box<RunError>>, expected: Operation) {
    let error = result.err().expect("expected a command refusal");
    let document = error.outcome_document();
    assert_eq!(document.operation(), expected, "{error}");
    assert_eq!(document.category(), error.category());
    assert_eq!(document.category().exit_code(), 20, "{error}");
}

fn run(path: &Path, request: Value) -> Result<command::RunResult, Box<RunError>> {
    std::fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
    command::run(&RunRequest::new(path, &Fr290))
}

#[test]
#[trace("FR-287-AC-15")]
fn only_explicit_export_selects_export_before_reading_the_request() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("request.json");
    let check = || {
        refusal(
            command::run(&RunRequest::new(&path, &Fr290)),
            Operation::Execute,
        );
        for selection in [ExportSelection::Ordinary, ExportSelection::Evidence] {
            refusal(
                command::run(&RunRequest {
                    export: Some(selection),
                    ..RunRequest::new(&path, &Fr290)
                }),
                Operation::Export,
            );
        }
    };
    check();
    std::fs::write(&path, b"{not-json").unwrap();
    check();
    refusal(
        run(&path, json!({"format":"native-monitor/2", "accounting_policy":"filament.value.accounting/v2","request":{}})),
        Operation::Execute,
    );
}

#[test]
#[trace("FR-287-AC-15")]
fn admitted_calls_and_clauses_keep_distinct_operations() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("run.json");
    let invoke = |request| run(&path, json!({"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":request}));
    std::fs::write(
        dir.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function add using v(a: Integer, b: Integer): Integer pure { a + b }\n",
    )
    .unwrap();
    let mut call = json!({"models":[],"program":{"source":source("unit.native")},
        "call":{"function":"add","arguments":[
            {"parameter":"a","value":{"type":"integer","value":"1"}},
            {"parameter":"b","value":{"type":"integer","value":"2"}}]}});
    assert_eq!(invoke(call.clone()).unwrap().exit_code, 0);
    call["call"]["function"] = json!("absent");
    refusal(invoke(call), Operation::Execute);

    let models = compile_graph(dir.path());
    let mut clause = json!({"models":models,"program":{"source":source("program.fsl")},
        "clause":graph_clause("Low","a")});
    assert_eq!(invoke(clause.clone()).unwrap().exit_code, 0);
    std::fs::write(dir.path().join("malformed.json"), b"{}").unwrap();
    clause["clause"]["observations"]["current"] = json!("malformed.json");
    refusal(invoke(clause), Operation::Monitor);
}

#[test]
#[trace("FR-287-AC-15")]
fn dispatched_routes_own_dependent_input_failures() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("run.json");
    let example = |format: &str, selection| {
        serde_json::from_str::<Value>(&command::request_example(format, selection).unwrap())
            .unwrap()
    };
    let mut monitor = example("native-monitor/2", None);
    monitor["request"]["records"] = json!("records.jsonl");
    refusal(run(&path, monitor), Operation::Monitor);
    refusal(
        run(&path, example("native-replay/2", None)),
        Operation::Replay,
    );
    for selection in [ExportSelection::Ordinary, ExportSelection::Evidence] {
        refusal(
            run(&path, example("native-run/2", Some(selection))),
            Operation::Export,
        );
    }
    refusal(run(&path, json!({"argv":["check"]})), Operation::Check);
}

#[test]
#[trace("FR-287-AC-15")]
fn direct_commands_bind_their_operation_before_intake() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("missing.json");
    let cancel = Cancel::new();
    let check = command::check_outcome(&path, &command::CheckInputs::default());
    assert_eq!(check.document().operation(), Operation::Check);
    assert_eq!(check.document().category().exit_code(), 20);
    refusal(
        command::compile(&command::CompileRequest::new(&path)),
        Operation::Package,
    );
    refusal(command::analyze(&path, &Fr290, &cancel), Operation::Analyze);
    refusal(command::prove(&path, &Fr290, &cancel), Operation::Prove);
    refusal(
        command::replay_with_limits(&path, RunLimits::default(), &CommandLimits::replay()),
        Operation::Replay,
    );
    refusal(command::read_clause_run_request(&path), Operation::Monitor);
    refusal(
        command::monitor(
            &path,
            std::iter::empty(),
            &mut |_| {},
            command::MonitorProviders {
                negotiate: &Fr290,
                providers: Vec::new(),
                options: &fsl_analyze::provider::ProviderOptions::default(),
            },
            RunLimits::default(),
            &CommandLimits::monitor(command::MonitorPreparationLimits {
                work: 16_777_216,
                storage: 268_435_456,
            }),
            &cancel,
        ),
        Operation::Monitor,
    );
}

#[test]
#[trace("FR-287-AC-15")]
fn direct_generation_owns_the_source_read_refusal() {
    let dir = tempfile::tempdir().unwrap();
    let request = json!({"format":"native-generate/2", "accounting_policy":"filament.value.accounting/v2","request":{
        "models":[],"program":{"source":source("missing.native")},
        "items":[{"claim":"Missing","kind":"temporal-satisfaction","target":"runtime-monitor"}]
    }});
    let result = command::generate_bytes(
        dir.path(),
        &serde_json::to_vec(&request).unwrap(),
        &mut crate::runtime_monitor_generation::refusal_driver(),
        &CommandLimits::generate(),
        RunLimits::default(),
        None,
        &Cancel::new(),
    )
    .expect("generate should project the missing source into a refusal");
    let outcome: Value = serde_json::from_slice(&result.bytes).unwrap();
    assert_eq!(result.exit_code, 20, "{outcome}");
    assert_eq!(outcome["operation"], "generate");
    assert_eq!(outcome["category"], "refusal");
}
