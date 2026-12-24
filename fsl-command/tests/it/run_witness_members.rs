// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl run` of a refuted Boolean clause names the members it read.

use super::run_friction::{
    boolean, integer, request, run_text, selection, snapshot, write_request,
};
use filament_semantic_value::catalog::Category;
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// QSL-4973: a refuted Boolean clause reports each member it read and the
/// value the snapshot gave it.
#[test]
#[trace("FR-266-AC-5")]
fn a_refuted_boolean_clause_names_the_members_it_read() {
    let directory = tempfile::tempdir().unwrap();
    let path = request(
        directory.path(),
        "CloseAfterMerge",
        json!({"merged": boolean(false), "closed": boolean(true), "last_push_at": integer(1)}),
    );
    let (exit, text, outcome) = run_text(&path);
    assert_eq!(exit, Category::Violation.exit_code(), "{outcome}");
    let schema: Value = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("the outcome schema compiles");
    assert!(schema.is_valid(&outcome), "{outcome}");
    let item = &outcome["items"][0];
    assert!(item.get("witness").is_none(), "{outcome}");
    assert_eq!(
        &item["member_reads"],
        &json!([
            {"member": "closed", "value": {"boolean": true}},
            {"member": "merged", "value": {"boolean": false}}
        ]),
        "{outcome}"
    );
    assert!(
        text.contains("witness: self.closed = true, self.merged = false"),
        "{text}"
    );
}

/// QSL-4973: only the members read on the clause's own `self` are listed, not
/// the members of another object a quantifier reads.
#[test]
#[trace("FR-266-AC-5")]
fn a_member_read_on_another_object_is_not_a_witness_member() {
    let directory = tempfile::tempdir().unwrap();
    let both = |closed: bool, merged: bool| json!({"merged": boolean(merged), "closed": boolean(closed), "last_push_at": integer(1)});
    let path = write_request(
        directory.path(),
        snapshot(&[("c", both(true, false)), ("d", both(true, false))]),
        "clause",
        json!({"selection": selection("SomeChangeIsMerged", "c"),
               "observations": {"current": "snap.json"}}),
    );
    let (exit, text, outcome) = run_text(&path);
    assert_eq!(exit, Category::Violation.exit_code(), "{outcome}");
    assert_eq!(
        outcome["items"][0]["member_reads"],
        json!([{"member": "closed", "value": {"boolean": true}}]),
        "{outcome}"
    );
    assert!(text.contains("witness: self.closed = true"), "{text}");
    assert!(!text.contains("self.merged"), "{text}");
}
