// SPDX-License-Identifier: AGPL-3.0-or-later
//! One `fsl run` request carries several clauses over many objects.

use super::run_friction::{boolean, integer, selection, snapshot, write_request};
use filament_semantic_value::catalog::Category;
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// QSL-4974: one request carries two clauses over every object of a
/// population and answers one item per pair, in request order, each the same
/// as the run of that pair alone.
#[test]
#[trace("FR-651-AC-2")]
fn two_clauses_over_three_objects_answer_six_items_in_request_order() {
    let directory = tempfile::tempdir().unwrap();
    let objects = [
        (
            "a",
            json!({"merged": boolean(true), "closed": boolean(true), "last_push_at": integer(1)}),
        ),
        (
            "b",
            json!({"merged": boolean(false), "closed": boolean(true), "last_push_at": integer(2)}),
        ),
        (
            "c",
            json!({"merged": boolean(false), "closed": boolean(false), "last_push_at": integer(-3)}),
        ),
    ];
    let each = json!({"each": {"population": "ix://t/b/changes"}});
    let many_selection = |clause: &str| {
        let mut selection = selection(clause, "a");
        selection["clause"]["self"] = each.clone();
        selection
    };
    let many = write_request(
        directory.path(),
        snapshot(&objects),
        "items",
        json!({"observations": {"current": "snap.json"},
               "selections": [many_selection("CloseAfterMerge"), many_selection("PushIsPositive")]}),
    );
    let output = crate::command_harness::run_file(&many);
    let document: Value = serde_json::from_slice(&output.stdout).expect("items document");
    assert_eq!(document["format"], "native-run-items/1", "{document}");
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 6, "{document}");

    let mut expected = Vec::new();
    for clause in ["CloseAfterMerge", "PushIsPositive"] {
        for (key, _) in &objects {
            let single = write_request(
                directory.path(),
                snapshot(&objects),
                "clause",
                json!({"selection": selection(clause, key),
                       "observations": {"current": "snap.json"}}),
            );
            let alone = crate::command_harness::run_file(&single);
            let alone: Value = serde_json::from_slice(&alone.stdout).expect("clause result");
            expected.push((*key, alone["disposition"]["category"].clone()));
        }
    }
    for (item, (key, category)) in items.iter().zip(&expected) {
        assert_eq!(item["object"]["key"], *key, "{item}");
        assert_eq!(
            &item["result"]["disposition"]["category"], category,
            "{item}"
        );
    }
}
