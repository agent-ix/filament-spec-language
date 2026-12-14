// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106-AC-91: a snapshot of a model unit is checked against the
//! `subsets` its objects declare.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::model_unit_request::source;

const SUBSETS: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/subsets\";
object Item { }
object Box { labels: Item [0, 3]; warnings: Item [0, 3] subsets labels; }
population items: Item;
population boxes: Box;
";

const SUBSETS_PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";
profile P = \"filament.model.complete/v1\";
model M = \"example/subsets\";
invariant Holds using P on M::Box at current { true }
";

/// A snapshot of the `subsets` model: items `i1` and `i2`, and the one box
/// `b1` holding the given `labels` and `warnings`.
fn subsets_snapshot(labels: &[&str], warnings: &[&str]) -> Value {
    let items = |keys: &[&str]| {
        json!({"set": keys.iter().map(|key| json!({"reference":
            {"population": "ix://example/subsets/items", "key": key}})).collect::<Vec<_>>()})
    };
    let item = |key: &str| json!({"key": key, "type": "ix://example/subsets/Item", "fields": {}});
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:subsets:current"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/subsets"},
        "populations": [
            {"population": "ix://example/subsets/items", "complete": true,
             "objects": [item("i1"), item("i2")]},
            {"population": "ix://example/subsets/boxes", "complete": true,
             "objects": [{"key": "b1", "type": "ix://example/subsets/Box",
                "fields": {"labels": items(labels), "warnings": items(warnings)}}]},
        ],
    })
}

/// Runs the `Holds` clause over box `b1` of `snapshot` through `fsl run`:
/// the exit code and the result document.
fn run_subsets(snapshot: &Value) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    std::fs::write(dir.join("subsets.fsl"), SUBSETS).unwrap();
    std::fs::write(dir.join("program.fsl"), SUBSETS_PROGRAM).unwrap();
    std::fs::create_dir_all(dir.join("data")).unwrap();
    std::fs::write(
        dir.join("data/current.json"),
        serde_json::to_vec(snapshot).unwrap(),
    )
    .unwrap();
    let request = json!({"format": "native-run/1", "request": {
        "models": [{"format": "native-model-unit/1", "source": source("subsets.fsl")}],
        "clause": {
            "selection": {"clause": {"name": "Holds", "observation": "current",
                "self": {"population": "ix://example/subsets/boxes", "key": "b1"},
                "anchor": {"kind": "handler", "name": "validate"}}},
            "observations": {"current": "data/current.json"}},
        "program": {"source": source("program.fsl")}}});
    let path = dir.join("run.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    match command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    )) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

#[test]
#[trace("FR-106-AC-91")]
fn run_refuses_subsets_violation_in_snapshot() {
    let (exit, value) = run_subsets(&subsets_snapshot(&["i1"], &["i2"]));
    assert_eq!(exit, 20, "{value}");
    let text = value.to_string();
    assert!(text.contains("invalid_runtime_input"), "{value}");
    assert!(text.contains("subsetting-violation"), "{value}");

    let (exit, value) = run_subsets(&subsets_snapshot(&["i1", "i2"], &["i2"]));
    assert_eq!(exit, 0, "a valid subset admits: {value}");

    let (exit, value) = run_subsets(&subsets_snapshot(&["i1"], &[]));
    assert_eq!(exit, 0, "an empty subset admits: {value}");
}
