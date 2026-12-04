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
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(tc235_k2::declaration(
            "TaxedMoney",
            "money",
            json!({
                "supertypes": [id("Money")],
                "fields": [tc235_k2::field(
                    "TaxedMoney", "tax_minor", "ix://filament/native/Integer")],
            }),
        ));
    document
}

fn items() -> Value {
    json!({"observations":{"s1":"snapshot.json"},
        "selections":[{"value_invariants":{"snapshot":"s1"}}]})
}

fn write_inputs(directory: &Path, amount: i64) {
    write_orders(directory, snapshot(amount));
}

/// `state`'s order `o1` and a second order `o2` holding a valid `Money`,
/// written beside the model and unit.
fn write_orders(directory: &Path, mut state: Value) {
    std::fs::write(directory.join("unit.native"), UNIT).unwrap();
    std::fs::write(
        directory.join("model.semantic-ir.json"),
        package_model().to_string(),
    )
    .unwrap();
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

/// FR-366-AC-7, FR-940-AC-65: a `TaxedMoney` value in a `Money` field is
/// walked once at its own path under the inherited `Money` invariant, and the
/// package route, run after the program source is deleted, reports the same
/// violation and the same success at the same two paths as the program route.
#[trace("FR-366-AC-7", "FR-940-AC-65", "FR-940-AC-68")]
#[test]
fn a_taxed_money_value_keeps_the_inherited_invariant_on_the_package_route() {
    let directory = tempfile::tempdir().unwrap();
    write_orders(directory.path(), snapshot(7));
    // `Order.total` is a `TaxedMoney`, so `Money`'s invariant reaches it only
    // by inheritance; the second order holds a valid one.
    let model_path = directory.path().join("model.semantic-ir.json");
    let mut model: Value = serde_json::from_slice(&std::fs::read(&model_path).unwrap()).unwrap();
    for field in tc235_k2::type_named_mut(&mut model, "Order")["fields"]
        .as_array_mut()
        .unwrap()
    {
        if field["name"] == "total" {
            field["typeRef"] = json!(id("TaxedMoney"));
        }
    }
    std::fs::write(&model_path, model.to_string()).unwrap();
    let snapshot_path = directory.path().join("snapshot.json");
    let mut state: Value = serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
    for (object, amount) in state["populations"][0]["objects"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .zip([-5, 7])
    {
        object["fields"]["total"] = json!({"record": {
            "type": id("TaxedMoney"),
            "fields": {
                "amount_minor": {"integer": amount.to_string()},
                "currency": {"kind": "string", "text": "EUR"},
                "tax_minor": {"integer": "20"},
            },
        }});
    }
    std::fs::write(&snapshot_path, state.to_string()).unwrap();
    let (source_exit, source_document) = run_items(directory.path(), false);
    assert_eq!(source_exit, 10, "{source_document}");
    let source_outcomes = invariant_outcomes(&source_document);
    let categories: Vec<_> = source_outcomes
        .iter()
        .map(|outcome| outcome["disposition"]["category"].clone())
        .collect();
    assert_eq!(
        categories,
        [json!("violation"), json!("success")],
        "the taxed value is evaluated once at o1, the plain value at o2: {source_document}"
    );

    compile(directory.path());
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    let (package_exit, package_document) = run_items(directory.path(), true);
    assert_eq!(package_exit, 10, "{package_document}");
    assert_eq!(
        invariant_outcomes(&package_document),
        source_outcomes,
        "{package_document}"
    );
}

/// Run the package route's `value_invariants` item with the caller's
/// `work_units` allowance, or under `cancel`, returning the exit code and the
/// items document.
fn run_package_items(
    directory: &Path,
    work_units: Option<u64>,
    cancel: &filament_exact::Cancel,
) -> Result<(i32, Value), Value> {
    let request_path = directory.join("package-request.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&json!({
            "format":"native-run/1",
            "request":{"models":models(), "items":items(),
                "package":{"directory":"handoff"}}
        }))
        .unwrap(),
    )
    .unwrap();
    let accounting = work_units.map(|bound| {
        std::collections::BTreeMap::from([(fsl_foundation::AccountingSetting::WorkUnits, bound)])
    });
    let overrides = fsl_command::command::RequestOverrides {
        accounting: accounting.as_ref(),
        ..Default::default()
    };
    let result = fsl_command::command::run_with_providers_and_limits_and_overrides(
        &request_path,
        fsl_command::command::RunLimits::default(),
        &overrides,
        &crate::negotiation::Fr290,
        Vec::new(),
        &fsl_analyze::provider::ProviderOptions::default(),
        cancel,
    )
    .map_err(|error| error.value().expect("a refusal envelope"))?;
    Ok((
        i32::from(result.exit_code),
        serde_json::from_str(&result.value.to_string()).unwrap(),
    ))
}

/// FR-940-AC-65: the walk pays the caller's own semantic allowance and the
/// request's cancel handle reaches it. The exact allowance walks both paths;
/// one unit short refuses at the first unpaid charge with no success at
/// either path; a cancelled handle reports cancellation, never a result.
#[trace("FR-940-AC-65", "FR-940-AC-68")]
#[test]
fn the_package_walk_pays_the_callers_allowance_and_honours_cancellation() {
    let directory = tempfile::tempdir().unwrap();
    write_inputs(directory.path(), 7);
    compile(directory.path());
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    let live = filament_exact::Cancel::new();
    let walks_both_paths = |work: Option<u64>| {
        let (exit, document) =
            run_package_items(directory.path(), work, &live).expect("the live run answers");
        let outcomes = invariant_outcomes(&document);
        let walked = outcomes.len() == 2
            && outcomes
                .iter()
                .all(|outcome| outcome["disposition"]["category"] == "success");
        (exit == 0 && walked, document)
    };
    assert!(walks_both_paths(None).0, "the default allowance suffices");

    let (mut low, mut high) = (0_u64, 1_u64 << 40);
    assert!(walks_both_paths(Some(high)).0);
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if walks_both_paths(Some(middle)).0 {
            high = middle;
        } else {
            low = middle;
        }
    }
    let (exact_ok, _) = walks_both_paths(Some(high));
    assert!(exact_ok, "the exact allowance {high} walks both paths");
    let (short_ok, short) = walks_both_paths(Some(high - 1));
    assert!(
        !short_ok,
        "one unit short must not walk both paths: {short}"
    );
    assert_eq!(
        short["category"], "incomplete",
        "the first unpaid charge stops the walk: {short}"
    );
    assert!(
        invariant_outcomes(&short).len() < 2,
        "the unpaid path has no result: {short}"
    );

    let cancelled = filament_exact::Cancel::new();
    cancelled.cancel(filament_exact::CancelCause::Requested);
    let refusal = run_package_items(directory.path(), None, &cancelled)
        .expect_err("a cancelled request stops with its own refusal, never an item result");
    assert!(refusal.to_string().contains("cancel"), "{refusal}");
}
