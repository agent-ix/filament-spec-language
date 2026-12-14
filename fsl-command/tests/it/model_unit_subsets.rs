// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106-AC-91 and AC-92: a snapshot of a model unit is checked against the
//! `subsets` its objects declare, after completeness and closure.

use fsl_command::command;
use fsl_replay::Operation;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::model_unit_request::source;

const SUBSETS: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/subsets\";
object Item { }
object Box {
  labels: Item [0, 3];
  warnings: Item [0, 3] subsets labels;
  operation touch(): Boolean modifies self.labels;
}
population items: Item;
population boxes: Box;
";

const SUBSETS_PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";
profile P = \"filament.model.complete/v1\";
model M = \"example/subsets\";
invariant Holds using P on M::Box at current { true }
post AfterTouch using P on M::Box::touch { true }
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

/// FR-106-AC-91's record case: the held values are whole records.
const PAIRS: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/pairs\";
record Pair { a: Integer; b: Integer; }
object Holder { pairs: Pair [0, 3]; chosen: Pair [0, 3] subsets pairs; }
population holders: Holder;
";

const PAIRS_PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";
profile P = \"filament.model.complete/v1\";
model M = \"example/pairs\";
invariant Holds using P on M::Holder at current { true }
";

fn references(keys: &[&str]) -> Value {
    json!({"set": keys.iter().map(|key| json!({"reference":
        {"population": "ix://example/subsets/items", "key": key}})).collect::<Vec<_>>()})
}

fn integers(values: &[&str]) -> Value {
    json!({"set": values.iter().map(|value| json!({"integer": value})).collect::<Vec<_>>()})
}

fn pair(a: &str, b: &str) -> Value {
    json!({"record": {"type": "ix://example/pairs/Pair",
        "fields": {"a": {"integer": a}, "b": {"integer": b}}}})
}

/// One box of a `subsets` snapshot: its key, `labels` and `warnings`.
type BoxRow<'a> = (&'a str, &'a [&'a str], &'a [&'a str]);

/// A snapshot of the `subsets` model taken as `observation`: the `items` row
/// lists `item_keys` and is `items_complete`, and `boxes` are the objects of
/// the `boxes` row in the given order.
fn boxes_snapshot(
    observation: &str,
    items_complete: bool,
    item_keys: &[&str],
    boxes: &[BoxRow<'_>],
) -> Value {
    let item = |key: &&str| json!({"key": key, "type": "ix://example/subsets/Item", "fields": {}});
    let row = |(key, labels, warnings): &BoxRow<'_>| {
        json!({"key": key, "type": "ix://example/subsets/Box",
            "fields": {"labels": references(labels), "warnings": references(warnings)}})
    };
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": format!("test:subsets:{observation}")},
        "observation": observation,
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/subsets"},
        "populations": [
            {"population": "ix://example/subsets/items", "complete": items_complete,
             "objects": item_keys.iter().map(item).collect::<Vec<_>>()},
            {"population": "ix://example/subsets/boxes", "complete": true,
             "objects": boxes.iter().map(row).collect::<Vec<_>>()},
        ],
    })
}

/// A `current` snapshot of the `subsets` model with the one box `b1`.
fn subsets_snapshot(
    items_complete: bool,
    item_keys: &[&str],
    labels: &[&str],
    warnings: &[&str],
) -> Value {
    boxes_snapshot(
        "current",
        items_complete,
        item_keys,
        &[("b1", labels, warnings)],
    )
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

/// A snapshot of the `pairs` model: one holder `h1` with the given records.
fn pairs_snapshot(pairs: &[Value], chosen: &[Value]) -> Value {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:pairs:current"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/pairs"},
        "populations": [
            {"population": "ix://example/pairs/holders", "complete": true,
             "objects": [{"key": "h1", "type": "ix://example/pairs/Holder",
                "fields": {"pairs": {"set": pairs}, "chosen": {"set": chosen}}}]},
        ],
    })
}

/// Writes `files` and a `native-run/1` request over them and runs it: the
/// exit code and the result document.
fn run_files(
    model: &str,
    program: &str,
    files: &[(&str, Value)],
    observations: Value,
    selection: Value,
) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    std::fs::write(dir.join("model.fsl"), model).unwrap();
    std::fs::write(dir.join("program.fsl"), program).unwrap();
    std::fs::create_dir_all(dir.join("data")).unwrap();
    for (name, document) in files {
        std::fs::write(
            dir.join("data").join(name),
            serde_json::to_vec(document).unwrap(),
        )
        .unwrap();
    }
    let request = json!({"format": "native-run/1", "request": {
        "models": [{"format": "native-model-unit/1", "source": source("model.fsl")}],
        "clause": {"selection": selection, "observations": observations},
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

/// Runs the `Holds` invariant over `population`'s object `key` in the
/// `current` `snapshot`.
fn run_current(
    (model, program): (&str, &str),
    (population, key): (&str, &str),
    snapshot: &Value,
) -> (u8, Value) {
    run_files(
        model,
        program,
        &[("current.json", snapshot.clone())],
        json!({"current": "data/current.json"}),
        json!({"clause": {"name": "Holds", "observation": "current",
            "self": {"population": population, "key": key},
            "anchor": {"kind": "handler", "name": "validate"}}}),
    )
}

fn run_subsets(snapshot: &Value, key: &str) -> (u8, Value) {
    run_current(
        (SUBSETS, SUBSETS_PROGRAM),
        ("ix://example/subsets/boxes", key),
        snapshot,
    )
}

fn run_scalars(snapshot: &Value) -> (u8, Value) {
    run_current(
        (SCALARS, SCALARS_PROGRAM),
        ("ix://example/scalars/children", "c1"),
        snapshot,
    )
}

fn run_pairs(snapshot: &Value) -> (u8, Value) {
    run_current(
        (PAIRS, PAIRS_PROGRAM),
        ("ix://example/pairs/holders", "h1"),
        snapshot,
    )
}

/// Float subset members, including leaves of records, retain their bits
/// through native snapshot admission rather than IEEE arithmetic equality.
#[test]
#[trace("FR-106-AC-57", "FR-106-AC-91")]
fn float_subset_snapshots_keep_signed_zero_and_nan_payloads_distinct() {
    const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";
profile P = \"filament.model.complete/v1\";
model M = \"example/floats\";
invariant Holds using P on M::Holder at current { true }
";
    for (float_type, kind, zero, negative_zero, nan, other_nan) in [
        (
            "Float32[exact]",
            "float32",
            "00000000",
            "80000000",
            "7fc00001",
            "7fc00002",
        ),
        (
            "Float64[exact]",
            "float64",
            "0000000000000000",
            "8000000000000000",
            "7ff8000000000001",
            "7ff8000000000002",
        ),
    ] {
        for nested in [false, true] {
            let member_type = if nested { "Cell" } else { float_type };
            let model = format!(
                "language \"ix:native\" edition \"1-draft\";
domain \"example/floats\";
record Cell {{ reading: {float_type}; }}
object Holder {{ items: {member_type} [0, 3]; few: {member_type} [0, 3] subsets items; }}
population holders: Holder;
"
            );
            let member = |bits| {
                let value = json!({"kind": kind, "bits": bits});
                if nested {
                    json!({"record": {"type": "ix://example/floats/Cell", "fields": {"reading": value}}})
                } else {
                    value
                }
            };
            for (all, some, equal) in [
                (zero, negative_zero, false),
                (nan, nan, true),
                (nan, other_nan, false),
            ] {
                let snapshot = json!({
                    "format": "filament.state.snapshot/v1",
                    "identity": {"authority": "agent-ix", "identity": "test:floats:current"},
                    "observation": "current", "anchor": {"kind": "handler", "name": "validate"},
                    "model": {"identity": "example/floats"},
                    "populations": [{"population": "ix://example/floats/holders", "complete": true,
                        "objects": [{"key": "h1", "type": "ix://example/floats/Holder",
                            "fields": {"items": {"set": [member(all)]}, "few": {"set": [member(some)]}}}]}]
                });
                let outcome = run_current(
                    (&model, PROGRAM),
                    ("ix://example/floats/holders", "h1"),
                    &snapshot,
                );
                if equal {
                    assert_eq!(outcome.0, 0, "same NaN payload admits: {}", outcome.1);
                } else {
                    assert_violation(&outcome, "h1");
                }
            }
        }
    }
}

/// Runs the `AfterTouch` postcondition of `b1.touch()` over the invocation
/// of `pre` and `post`.
fn run_invocation(pre: &Value, post: &Value) -> (u8, Value) {
    let identity = |observation: &str| json!({"authority": "agent-ix", "identity": format!("test:subsets:{observation}")});
    let invocation = json!({
        "format": "filament.state.invocation/v1",
        "identity": {"authority": "agent-ix", "identity": "test:subsets:invocation"},
        "model": {"identity": "example/subsets"},
        "context": "ix://example/subsets/Box",
        "operation": "touch",
        "self": {"population": "ix://example/subsets/boxes", "key": "b1"},
        "pre": {"identity": identity("pre")},
        "post": {"identity": identity("post")},
        "parameters": {},
        "result": {"boolean": true},
        "created": [],
        "deleted": [],
    });
    run_files(
        SUBSETS,
        SUBSETS_PROGRAM,
        &[
            ("invocation.json", invocation),
            ("pre.json", pre.clone()),
            ("post.json", post.clone()),
        ],
        json!({"i": "data/invocation.json", "pre": "data/pre.json", "post": "data/post.json"}),
        json!({"clause": {"name": "AfterTouch", "observation": "i"}}),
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

fn assert_violation(outcome: &(u8, Value), object: &str) -> Value {
    let refusal = assert_refusal(outcome, 20, "invalid_runtime_input", "subsetting-violation");
    assert_eq!(refusal["fields"]["object"], object, "{refusal}");
    refusal
}

#[test]
#[trace("FR-106-AC-91")]
fn run_refuses_subsets_violation_in_snapshot() {
    let refusal = assert_violation(
        &run_subsets(
            &subsets_snapshot(true, &["i1", "i2"], &["i1"], &["i2"]),
            "b1",
        ),
        "b1",
    );
    let fields = &refusal["fields"];
    assert!(
        fields["field"].as_str().unwrap().ends_with("/warnings"),
        "the subsetting field: {refusal}"
    );
    assert!(
        fields["subsetted"].as_str().unwrap().ends_with("/labels"),
        "the subsetted field: {refusal}"
    );

    let valid = subsets_snapshot(true, &["i1", "i2"], &["i1", "i2"], &["i2"]);
    let (exit, value) = run_subsets(&valid, "b1");
    assert_eq!(exit, 0, "a valid subset admits: {value}");
    let empty = subsets_snapshot(true, &["i1", "i2"], &["i1"], &[]);
    let (exit, value) = run_subsets(&empty, "b1");
    assert_eq!(exit, 0, "an empty subset admits: {value}");
}

/// FR-106-AC-91: the subset check follows required completeness (check 7) and
/// reference closure (check 8).
#[test]
#[trace("FR-106-AC-91", "FR-106-AC-4")]
fn a_subsets_violation_follows_completeness_and_closure() {
    assert_refusal(
        &run_subsets(
            &subsets_snapshot(false, &["i1", "i2"], &["i1"], &["i2"]),
            "b1",
        ),
        22,
        "incomplete_population",
        "incomplete-scope",
    );
    assert_refusal(
        &run_subsets(&subsets_snapshot(true, &["i1"], &["i1"], &["i2"]), "b1"),
        20,
        "dangling_reference",
        "absent-target-in-complete-population",
    );
}

/// FR-106-AC-91: snapshot admission reports the first violation in document
/// order, so with `z1` listed before `a1` it names `z1`.
#[test]
#[trace("FR-106-AC-91", "FR-106-AC-93")]
fn snapshot_admission_names_the_first_violating_object_in_document_order() {
    let items = ["i1", "i2"];
    let violating: &[&str] = &["i1"];
    let outside: &[&str] = &["i2"];
    let snapshot = boxes_snapshot(
        "current",
        true,
        &items,
        &[("z1", violating, outside), ("a1", violating, outside)],
    );
    assert_violation(&run_subsets(&snapshot, "a1"), "z1");
}

/// FR-106-AC-91: a scalar subset is compared by value, as a reference subset
/// is.
#[test]
#[trace("FR-106-AC-91")]
fn run_refuses_a_scalar_subsets_violation_in_snapshot() {
    assert_violation(&run_scalars(&scalars_snapshot(&["1"], &["2"])), "c1");

    let (exit, value) = run_scalars(&scalars_snapshot(&["1", "2"], &["2"]));
    assert_eq!(exit, 0, "a valid scalar subset admits: {value}");
    let (exit, value) = run_scalars(&scalars_snapshot(&["1"], &[]));
    assert_eq!(exit, 0, "an empty scalar subset admits: {value}");
}

/// FR-106-AC-91: a record is compared whole, so `Pair(1, 2)` is not
/// `Pair(2, 1)`.
#[test]
#[trace("FR-106-AC-91")]
fn run_compares_whole_records_in_a_subsets_check() {
    let swapped = pairs_snapshot(&[pair("2", "1")], &[pair("1", "2")]);
    assert_violation(&run_pairs(&swapped), "h1");

    let equal = pairs_snapshot(&[pair("1", "2")], &[pair("1", "2")]);
    let (exit, value) = run_pairs(&equal);
    assert_eq!(exit, 0, "an equal pair admits: {value}");
}

/// FR-106-AC-92: an invocation's pre and post snapshots are each checked,
/// pre before post, after both closures.
#[test]
#[trace("FR-106-AC-92")]
fn an_invocation_checks_its_pre_and_post_snapshots_for_subsets() {
    let items = ["i1", "i2"];
    let good: &[&str] = &["i1"];
    let none: &[&str] = &[];
    let outside: &[&str] = &["i2"];
    let valid =
        |observation: &str| boxes_snapshot(observation, true, &items, &[("b1", good, none)]);
    let bad = |observation: &str, key: &str| {
        boxes_snapshot(
            observation,
            true,
            &items,
            &[("b1", good, none), (key, good, outside)],
        )
    };

    let (exit, value) = run_invocation(&valid("pre"), &valid("post"));
    assert_eq!(exit, 0, "a valid pair admits: {value}");
    assert_violation(
        &run_invocation(&bad("pre", "pre-bad"), &valid("post")),
        "pre-bad",
    );
    assert_violation(
        &run_invocation(&valid("pre"), &bad("post", "post-bad")),
        "post-bad",
    );
    assert_violation(
        &run_invocation(&bad("pre", "pre-bad"), &bad("post", "post-bad")),
        "pre-bad",
    );

    let dangling = boxes_snapshot("post", true, &["i1"], &[("b1", good, outside)]);
    assert_refusal(
        &run_invocation(&bad("pre", "pre-bad"), &dangling),
        20,
        "dangling_reference",
        "absent-target-in-complete-population",
    );
}
