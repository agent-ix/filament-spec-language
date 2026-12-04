// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 Agent-IX

//! Value-invariant qualification for the package-backed analysis front end.

use super::*;

fn models() -> Value {
    json!([{"format":"semantic-ir/2.0.0",
        "source":source("model.semantic-ir.json", "K2")}])
}

/// The `value_invariants_run` model without its state machine and process.
/// A strict read-back of a guarded state machine is refused today (the
/// checked-package reader admits a transition guard only as a
/// `{clauseId, language}` object, which model intake does not yet produce),
/// and the package route's model world holds no state-machine or process
/// object type its snapshot admission would need. Nothing here depends on
/// either; `Money`'s invariant and the `Order` objects are the original
/// model's.
fn package_model() -> Value {
    let mut document = model();
    document["types"]
        .as_array_mut()
        .expect("types")
        .retain(|declared| {
            let identity = declared["identity"].as_str().unwrap_or("");
            !identity.ends_with("/OrderLifecycle") && !identity.ends_with("/Fulfilment")
        });
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .retain(|construct| {
            let name = construct["kind"]["name"].as_str().unwrap_or("");
            name != "lifecycle" && name != "saga"
        });
    document
}

fn items() -> Value {
    json!({"observations":{"s1":"snapshot.json"},
        "selections":[{"value_invariants":{"snapshot":"s1"}}]})
}

fn write_inputs(directory: &Path, amount: i64) {
    std::fs::write(directory.join("unit.native"), UNIT).unwrap();
    std::fs::write(
        directory.join("model.semantic-ir.json"),
        package_model().to_string(),
    )
    .unwrap();
    let mut state = snapshot(amount);
    let mut second = snapshot(7)["populations"][0]["objects"][0].clone();
    second["key"] = json!("o2");
    second["fields"]["order_id"]["text"] = json!("00112233-4455-6677-8899-aabbccddee02");
    state["populations"][0]["objects"]
        .as_array_mut()
        .unwrap()
        .push(second);
    std::fs::write(directory.join("snapshot.json"), state.to_string()).unwrap();
}

fn run_items(directory: &Path, package: bool) -> (i32, Value) {
    let mut request = json!({"models":models(), "items":items()});
    if package {
        request["package"] = json!({"directory":"handoff"});
    } else {
        request["program"] = json!({"source":source("unit.native", "Unit")});
    }
    let request_path = directory.join("request.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&json!({
            "format":"native-run/1", "request":request
        }))
        .unwrap(),
    )
    .unwrap();
    let output = run_file(&request_path);
    (
        output.status.code().expect("run terminates normally"),
        items_document(&output),
    )
}

fn compile(directory: &Path) -> Value {
    let request_path = directory.join("compile.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&json!({
            "format":"native-compile/1", "request":{
                "models":models(), "program":{"source":source("unit.native", "Unit")},
                "output":{"package":"package.json"},
                "handoff":{"directory":"handoff", "package_name":"shared-invariant-unit",
                    "native_join":{"work_units":1_u64 << 40,"storage":1_u64 << 24}}
            }
        }))
        .unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&request_path).unwrap_or_else(|error| {
        panic!(
            "genuine invariant package must compile: {}",
            error.value().unwrap()
        )
    });
    serde_json::from_slice(&std::fs::read(directory.join("package.json")).unwrap()).unwrap()
}

fn invariant_outcomes(document: &Value) -> Vec<Value> {
    document["items"]
        .as_array()
        .expect("items document")
        .iter()
        .filter(|item| item["invariant"]["node"] == id("Money/NonNegative"))
        .map(|item| {
            json!({"invariant":item["invariant"], "path":item["path"],
            "disposition":item["result"]["disposition"]})
        })
        .collect()
}

#[trace("FR-702-AC-3", "FR-940-AC-65", "FR-940-AC-68")]
#[test]
fn package_invariants_keep_each_runtime_path_after_program_source_is_deleted() {
    for (amount, expected_exit, expected_category) in [(-1, 10, "violation"), (7, 0, "success")] {
        let directory = tempfile::tempdir().unwrap();
        write_inputs(directory.path(), amount);
        let (source_exit, source_document) = run_items(directory.path(), false);
        assert_eq!(source_exit, expected_exit, "{source_document}");
        assert_eq!(
            source_document["category"], expected_category,
            "{source_document}"
        );
        let source_outcomes = invariant_outcomes(&source_document);
        assert_eq!(
            source_outcomes.len(),
            2,
            "one invariant at each object path: {source_document}"
        );
        assert_ne!(source_outcomes[0]["path"], source_outcomes[1]["path"]);
        for (outcome, category) in source_outcomes.iter().zip([expected_category, "success"]) {
            assert_eq!(outcome["disposition"]["category"], category, "{outcome}");
        }

        let wire = compile(directory.path());
        let rows = wire["type_invariant_forms"]
            .as_array()
            .expect("genuine producer emits the invariant facts instead of unavailable facts");
        let row = rows
            .iter()
            .find(|row| row["clause"] == "NonNegative")
            .expect("the original Money clause is carried");
        for member in ["owner", "body", "self_parameter"] {
            assert!(row[member].is_object(), "{row}");
        }
        assert!(!row["applies_to"]
            .as_array()
            .expect("effective applicability")
            .is_empty());

        std::fs::remove_file(directory.path().join("unit.native")).unwrap();
        assert!(!directory.path().join("unit.native").exists());
        let (package_exit, package_document) = run_items(directory.path(), true);
        assert_eq!(package_exit, expected_exit, "{package_document}");
        assert_eq!(
            package_document["category"], expected_category,
            "{package_document}"
        );
        assert_eq!(
            invariant_outcomes(&package_document),
            source_outcomes,
            "{package_document}"
        );
    }
}
