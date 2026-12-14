// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106-AC-91: a snapshot of a model unit is checked against the
//! `subsets` its objects declare, after completeness and closure.

use fsl_command::command;
use fsl_replay::Operation;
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

/// FR-106-AC-91's scalar case: the `Child` of the inheritance fixture, whose
/// `few` subsets the inherited `items`.
const SCALARS: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/scalars\";
object Base { items: Integer [0, 5]; }
object Child extends Base { few: Integer [0, 2] subsets items; }
population children: Child;
";

const SCALARS_PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";
profile P = \"filament.model.complete/v1\";
model M = \"example/scalars\";
invariant Holds using P on M::Child at current { true }
";

fn references(keys: &[&str]) -> Value {
    json!({"set": keys.iter().map(|key| json!({"reference":
        {"population": "ix://example/subsets/items", "key": key}})).collect::<Vec<_>>()})
}

fn integers(values: &[&str]) -> Value {
    json!({"set": values.iter().map(|value| json!({"integer": value})).collect::<Vec<_>>()})
}

/// A snapshot of the `subsets` model: the `items` row lists `item_keys` and is
/// `items_complete`; the one box `b1` holds the given `labels` and `warnings`.
fn subsets_snapshot(
    items_complete: bool,
    item_keys: &[&str],
    labels: &[&str],
    warnings: &[&str],
) -> Value {
    let item = |key: &&str| json!({"key": key, "type": "ix://example/subsets/Item", "fields": {}});
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:subsets:current"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/subsets"},
        "populations": [
            {"population": "ix://example/subsets/items", "complete": items_complete,
             "objects": item_keys.iter().map(item).collect::<Vec<_>>()},
            {"population": "ix://example/subsets/boxes", "complete": true,
             "objects": [{"key": "b1", "type": "ix://example/subsets/Box",
                "fields": {"labels": references(labels), "warnings": references(warnings)}}]},
        ],
    })
}

/// A snapshot of the `scalars` model: one child `c1` holding the given
/// inherited `items` and subsetting `few`.
fn scalars_snapshot(items: &[&str], few: &[&str]) -> Value {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:scalars:current"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/scalars"},
        "populations": [
            {"population": "ix://example/scalars/children", "complete": true,
             "objects": [{"key": "c1", "type": "ix://example/scalars/Child",
                "fields": {"items": integers(items), "few": integers(few)}}]},
        ],
    })
}

/// Runs the `Holds` clause of `program` over `population`'s object `key` in
/// `snapshot` through `fsl run`: the exit code and the result document.
fn run_clause(
    model: &str,
    program: &str,
    (population, key): (&str, &str),
    snapshot: &Value,
) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    std::fs::write(dir.join("model.fsl"), model).unwrap();
    std::fs::write(dir.join("program.fsl"), program).unwrap();
    std::fs::create_dir_all(dir.join("data")).unwrap();
    std::fs::write(
        dir.join("data/current.json"),
        serde_json::to_vec(snapshot).unwrap(),
    )
    .unwrap();
    let request = json!({"format": "native-run/1", "request": {
        "models": [{"format": "native-model-unit/1", "source": source("model.fsl")}],
        "clause": {
            "selection": {"clause": {"name": "Holds", "observation": "current",
                "self": {"population": population, "key": key},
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
        Err(error) => (
            error.category().exit_code(),
            serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(
                    &error.outcome_document(Operation::Execute),
                )
                .unwrap(),
            )
            .unwrap(),
        ),
    }
}

fn run_subsets(snapshot: &Value) -> (u8, Value) {
    run_clause(
        SUBSETS,
        SUBSETS_PROGRAM,
        ("ix://example/subsets/boxes", "b1"),
        snapshot,
    )
}

fn run_scalars(snapshot: &Value) -> (u8, Value) {
    run_clause(
        SCALARS,
        SCALARS_PROGRAM,
        ("ix://example/scalars/children", "c1"),
        snapshot,
    )
}

/// Asserts the typed refusal of `outcome`: its exit code, `code` and `cause`.
fn assert_refusal(outcome: &(u8, Value), exit_code: u8, code: &str, cause: &str) -> Value {
    let (exit, document) = outcome;
    let refusal = &document["disposition"]["refusal"];
    assert_eq!(refusal["code"], code, "{document}");
    assert_eq!(refusal["cause"], cause, "{document}");
    assert_eq!(*exit, exit_code, "{document}");
    refusal.clone()
}

#[test]
#[trace("FR-106-AC-91")]
fn run_refuses_subsets_violation_in_snapshot() {
    let refusal = assert_refusal(
        &run_subsets(&subsets_snapshot(true, &["i1", "i2"], &["i1"], &["i2"])),
        20,
        "invalid_runtime_input",
        "subsetting-violation",
    );
    let fields = &refusal["fields"];
    assert_eq!(fields["object"], "b1", "{refusal}");
    assert!(
        fields["field"].as_str().unwrap().ends_with("/warnings"),
        "the subsetting field: {refusal}"
    );
    assert!(
        fields["subsetted"].as_str().unwrap().ends_with("/labels"),
        "the subsetted field: {refusal}"
    );

    let (exit, value) = run_subsets(&subsets_snapshot(
        true,
        &["i1", "i2"],
        &["i1", "i2"],
        &["i2"],
    ));
    assert_eq!(exit, 0, "a valid subset admits: {value}");
    let (exit, value) = run_subsets(&subsets_snapshot(true, &["i1", "i2"], &["i1"], &[]));
    assert_eq!(exit, 0, "an empty subset admits: {value}");
}

/// FR-106-AC-91: the subset check follows required completeness (check 7) and
/// reference closure (check 8).
#[test]
#[trace("FR-106-AC-91", "FR-106-AC-4")]
fn a_subsets_violation_follows_completeness_and_closure() {
    assert_refusal(
        &run_subsets(&subsets_snapshot(false, &["i1", "i2"], &["i1"], &["i2"])),
        22,
        "incomplete_population",
        "incomplete-scope",
    );
    assert_refusal(
        &run_subsets(&subsets_snapshot(true, &["i1"], &["i1"], &["i2"])),
        20,
        "dangling_reference",
        "absent-target-in-complete-population",
    );
}

/// FR-106-AC-91: a scalar subset is compared by value, as a reference subset
/// is.
#[test]
#[trace("FR-106-AC-91")]
fn run_refuses_a_scalar_subsets_violation_in_snapshot() {
    let refusal = assert_refusal(
        &run_scalars(&scalars_snapshot(&["1"], &["2"])),
        20,
        "invalid_runtime_input",
        "subsetting-violation",
    );
    assert_eq!(refusal["fields"]["object"], "c1", "{refusal}");

    let (exit, value) = run_scalars(&scalars_snapshot(&["1", "2"], &["2"]));
    assert_eq!(exit, 0, "a valid scalar subset admits: {value}");
    let (exit, value) = run_scalars(&scalars_snapshot(&["1"], &[]));
    assert_eq!(exit, 0, "an empty scalar subset admits: {value}");
}
