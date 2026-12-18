// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 Agent-IX

//! Value-invariant qualification for the package-backed analysis front end.

use super::*;

fn models() -> Value {
    json!([{"format":"semantic-ir/2.0.0",
        "source":source("model.semantic-ir.json", "K2")}])
}

/// The `value_invariants_run` model without its state machine and process.
/// The package route's model world holds no state-machine or process object
/// type its snapshot admission would need, so neither is carried here. Nothing
/// here depends on either; `Money`'s invariant and the `Order` objects are the
/// original model's.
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
            "format":"native-run/2", "accounting_policy":"filament.value.accounting/v2", "request":request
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
            "format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request":{
                "models":models(), "program":{"source":source("unit.native", "Unit")},
                "output":{"package":"package.json"},
                "handoff":{"directory":"handoff", "package_name":"shared-invariant-unit",
                    "native_join":{"work_units":1_u64 << 40,"storage":1_u64 << 24}}
            }
        }))
        .unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&request_path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .unwrap_or_else(|error| {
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

/// The allowances a package-route run states beside its request.
#[derive(Default)]
struct Allowances {
    /// The semantic `work_units` allowance of the walk.
    work_units: Option<u64>,
    /// The native `i2.work_units` allowance the admission and the funded
    /// invariant-table read share.
    native_work: Option<u64>,
}

/// Run the package route's `value_invariants` item under `allowances` and
/// `cancel`, retaining the original typed refusal if the request stops.
fn run_package_items(
    directory: &Path,
    allowances: &Allowances,
    cancel: &filament_exact::Cancel,
    selections: Value,
) -> Result<(i32, Value), Box<fsl_command::command::RunError>> {
    let request_path = directory.join("package-request.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&json!({
            "format":"native-run/2", "accounting_policy":"filament.value.accounting/v2",
            "request":{"models":models(), "items":selections,
                "package":{"directory":"handoff"}}
        }))
        .unwrap(),
    )
    .unwrap();
    let accounting = allowances.work_units.map(|bound| {
        std::collections::BTreeMap::from([(fsl_foundation::AccountingSetting::WorkUnits, bound)])
    });
    let limits = allowances.native_work.map(|bound| {
        std::collections::BTreeMap::from([(fsl_foundation::Setting::I2WorkUnits, bound)])
    });
    let overrides = fsl_command::command::RequestOverrides {
        accounting: accounting.as_ref(),
        limits: limits.as_ref(),
        ..Default::default()
    };
    let result = fsl_command::command::run(&fsl_command::command::RunRequest {
        limits: fsl_command::command::RunLimits::default(),
        overrides,
        providers: Vec::new(),
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(cancel),
        ..fsl_command::command::RunRequest::new(&request_path, &crate::negotiation::Fr290)
    })?;
    Ok((
        i32::from(result.exit_code),
        serde_json::from_str(&result.value.to_string()).unwrap(),
    ))
}

/// Whether the package walk ran both paths to success under `allowances`.
fn walks_both_paths(directory: &Path, allowances: &Allowances) -> (bool, Result<Value, Value>) {
    match run_package_items(
        directory,
        allowances,
        &filament_exact::Cancel::new(),
        items(),
    ) {
        Ok((exit, document)) => {
            let outcomes = invariant_outcomes(&document);
            let walked = exit == 0
                && outcomes.len() == 2
                && outcomes
                    .iter()
                    .all(|outcome| outcome["disposition"]["category"] == "success");
            (walked, Ok(document))
        }
        Err(refusal) => (false, Err(refusal.value().expect("a refusal envelope"))),
    }
}

/// The smallest bound in `1..=ceiling` for which `succeeds` holds, which the
/// bound's monotone effect on one allowance makes a bisection.
fn smallest_sufficient(ceiling: u64, succeeds: impl Fn(u64) -> bool) -> u64 {
    assert!(succeeds(ceiling), "the ceiling suffices");
    let (mut low, mut high) = (0_u64, ceiling);
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if succeeds(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

fn compiled_package_without_source(amount: i64) -> tempfile::TempDir {
    let directory = tempfile::tempdir().unwrap();
    write_inputs(directory.path(), amount);
    compile(directory.path());
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    directory
}

/// FR-940-AC-65: the walk pays the caller's own semantic allowance. The exact
/// allowance walks both paths; one unit short stops at the first unpaid
/// charge, so the unpaid path has no result.
#[trace("FR-940-AC-65", "FR-940-AC-68")]
#[test]
fn the_package_walk_pays_the_callers_semantic_allowance() {
    let directory = compiled_package_without_source(7);
    let path = directory.path();
    assert!(walks_both_paths(path, &Allowances::default()).0);
    let exact = smallest_sufficient(1 << 40, |bound| {
        walks_both_paths(
            path,
            &Allowances {
                work_units: Some(bound),
                ..Allowances::default()
            },
        )
        .0
    });
    let (_, short) = walks_both_paths(
        path,
        &Allowances {
            work_units: Some(exact - 1),
            ..Allowances::default()
        },
    );
    let short = short.expect("a short semantic allowance is an item result");
    assert_eq!(short["category"], "incomplete", "{short}");
    assert!(invariant_outcomes(&short).len() < 2, "{short}");
}

/// FR-940-AC-65: the funded read of the invariant table pays the request's
/// native `i2.work_units` allowance through the command route. The exact
/// allowance walks both paths; one unit short is the typed stage-limit
/// refusal of that setting at the table read, never an invalid request.
#[trace("FR-940-AC-65")]
#[test]
fn the_package_table_read_pays_the_callers_native_allowance() {
    let directory = compiled_package_without_source(7);
    let path = directory.path();
    let native = |bound: u64| Allowances {
        native_work: Some(bound),
        ..Allowances::default()
    };
    let exact = smallest_sufficient(1 << 40, |bound| walks_both_paths(path, &native(bound)).0);
    let (_, short) = walks_both_paths(path, &native(exact - 1));
    let short = short.expect("a short native allowance is an item result");
    let result = &short["items"][0]["result"];
    assert_eq!(result["code"], "stage_limit_exceeded", "{short}");
    let text = result["message"].as_str().unwrap_or_default();
    assert!(text.contains("i2.work_units"), "{short}");
    assert!(text.contains("type invariant table read"), "{short}");
}

/// A live handle that counts the charges made under it and trips itself at
/// the `trip_at`th, so a request is cancelled in the middle of a read.
fn counting_cancel(
    trip_at: Option<usize>,
) -> (
    std::sync::Arc<filament_exact::Cancel>,
    std::sync::Arc<std::sync::atomic::AtomicUsize>,
) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Weak};
    let polls = Arc::new(AtomicUsize::new(0));
    let cancel = Arc::new_cyclic(|handle: &Weak<filament_exact::Cancel>| {
        let (polls, handle) = (Arc::clone(&polls), handle.clone());
        filament_exact::Cancel::observing(move || {
            let seen = polls.fetch_add(1, Ordering::SeqCst) + 1;
            if trip_at == Some(seen) {
                handle
                    .upgrade()
                    .unwrap()
                    .cancel(filament_exact::CancelCause::Requested);
            }
        })
    });
    (cancel, polls)
}

/// A cancellation observed during model preparation stops the request
/// before another package selection can replace its original cause.
#[trace("FR-940-AC-65", "FR-940-AC-68", "FR-940-AC-67")]
#[test]
fn a_cancel_tripped_mid_walk_stops_the_package_request_as_cancelled() {
    use std::sync::atomic::Ordering;
    let directory = compiled_package_without_source(7);
    let path = directory.path();
    let (live, polls) = counting_cancel(None);
    let (exit, _) =
        run_package_items(path, &Allowances::default(), &live, items()).expect("a live run");
    assert_eq!(exit, 0);
    let complete = polls.load(Ordering::SeqCst);
    assert!(complete > 2, "the walk charges the request's Cancel");

    let middle = complete / 2;
    let mut repeated = items();
    let selections = repeated["selections"].as_array_mut().unwrap();
    selections.push(selections[0].clone());
    for request in [items(), repeated] {
        let (tripping, polls) = counting_cancel(Some(middle));
        let before = fsl_command::command::package_admissions();
        let refusal = run_package_items(path, &Allowances::default(), &tripping, request)
            .expect_err("a handle tripped mid-walk stops the request");
        assert_eq!(fsl_command::command::package_admissions() - before, 1);
        assert_eq!(polls.load(Ordering::SeqCst), middle);
        assert_eq!(
            tripping.tripped(),
            Some(filament_exact::CancelCause::Requested)
        );
        assert!(
            matches!(&refusal.cause, fsl_command::command::RunCause::SpineRun(stop)
            if matches!(**stop, fsl_replay::spine::RunRefusal::Cancelled(filament_exact::CancelCause::Requested)))
        );
        assert_eq!(refusal.category().exit_code(), 22);
        let outcome = refusal.outcome_document();
        assert_eq!(outcome.last_stage(), None);
        let document: Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&outcome).unwrap(),
        )
        .unwrap();
        assert_eq!(document["category"], "incomplete");
        assert_eq!(document["diagnostics"].as_array().unwrap().len(), 1);
        assert_eq!(document["diagnostics"][0]["code"], "cancelled");
        assert_eq!(document["diagnostics"][0]["cause"], "requested");
        let error = refusal.value().unwrap();
        assert_eq!(error["format"], "native-run-result/3");
        assert_eq!(error["stage"], "request");
        assert_eq!(error["code"], "cancelled");
        assert_eq!(error["cause"], "requested");
        assert!(error.get("items").is_none() && error.get("result").is_none());
    }
}

/// FR-366-AC-7, FR-940-AC-65: a `TaxedMoney` value at a `Money` slot (a
/// subtype where its supertype is declared) is admitted and walked once at
/// its path under the inherited `Money` invariant on the program route, which
/// runs over its own strict read-back, and on the package route after the
/// source is deleted, with the same violation and success at the same paths.
#[trace("FR-366-AC-7", "FR-940-AC-65", "FR-940-AC-68")]
#[test]
fn a_subtype_value_at_a_supertype_slot_passes_on_both_routes() {
    let directory = tempfile::tempdir().unwrap();
    write_orders(directory.path(), snapshot(7));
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

    let reads = || fsl_package::test_support::strict_read_count();
    let before = reads();
    let (program_exit, program_document) = run_items(directory.path(), false);
    assert!(
        reads() > before,
        "the program route walks over its own strict read-back"
    );
    assert_eq!(program_exit, 10, "{program_document}");
    let program_outcomes = invariant_outcomes(&program_document);
    let categories: Vec<_> = program_outcomes
        .iter()
        .map(|outcome| outcome["disposition"]["category"].clone())
        .collect();
    assert_eq!(categories, [json!("violation"), json!("success")]);

    compile(directory.path());
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    let (package_exit, package_document) = run_items(directory.path(), true);
    assert_eq!(package_exit, 10, "{package_document}");
    assert_eq!(invariant_outcomes(&package_document), program_outcomes);
}

fn add_bare_text_note(directory: &Path) {
    let model_path = directory.join("model.semantic-ir.json");
    let mut model: Value = serde_json::from_slice(&std::fs::read(&model_path).unwrap()).unwrap();
    tc235_k2::type_named_mut(&mut model, "Order")["fields"]
        .as_array_mut()
        .unwrap()
        .push(tc235_k2::field(
            "Order",
            "note",
            "ix://filament/native/Text",
        ));
    std::fs::write(&model_path, model.to_string()).unwrap();
}

/// An omitted untyped member leaves the typed sibling's invariant and its
/// concrete object paths available through both genuine package preparations.
#[trace("FR-056-AC-43", "FR-940-AC-65")]
#[test]
fn omitted_bare_text_members_keep_typed_invariant_results_on_both_routes() {
    let directory = tempfile::tempdir().unwrap();
    write_orders(directory.path(), snapshot(-5));
    add_bare_text_note(directory.path());
    let (source_exit, source_document) = run_items(directory.path(), false);
    let source_outcomes = invariant_outcomes(&source_document);
    compile(directory.path());
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    let (package_exit, package_document) = run_items(directory.path(), true);
    for (exit, document) in [
        (source_exit, &source_document),
        (package_exit, &package_document),
    ] {
        assert_eq!(exit, 10, "{document}");
        assert_eq!(document["category"], "violation", "{document}");
        let outcomes = invariant_outcomes(document);
        assert_eq!(outcomes.len(), 2, "both typed siblings run: {document}");
        for (outcome, (object, category)) in outcomes
            .iter()
            .zip([("o1", "violation"), ("o2", "success")])
        {
            assert_eq!(
                outcome["invariant"],
                json!({"package": PACKAGE, "node": id("Money/NonNegative")})
            );
            assert_eq!(outcome["disposition"]["category"], category, "{outcome}");
            assert_eq!(outcome["path"]["kind"], "runtime_value", "{outcome}");
            assert_eq!(
                outcome["path"]["root"]["observation"],
                json!({"authority": "agent-ix", "identity": "ix://test/fr-702/current"})
            );
            assert_eq!(
                outcome["path"]["root"]["subject"]["tag"], "object",
                "{outcome}"
            );
            assert_eq!(
                outcome["path"]["root"]["subject"]["object_identity"], object,
                "{outcome}"
            );
            assert_eq!(
                outcome["path"]["steps"],
                json!([{"tag": "member", "name": "total"}]),
                "{outcome}"
            );
        }
    }
    assert_eq!(invariant_outcomes(&package_document), source_outcomes);
}

/// Supplying an untyped member refuses before its payload is decoded, with
/// the actual model owner and snapshot field pointer, on both routes.
#[trace("FR-056-AC-43")]
#[test]
fn supplied_bare_text_members_refuse_unread_on_both_routes() {
    for note in [
        json!({"kind": "text", "text": "a"}),
        json!({"kind": "text", "text": 7, "extra": true}),
    ] {
        let directory = tempfile::tempdir().unwrap();
        write_orders(directory.path(), snapshot(-5));
        add_bare_text_note(directory.path());
        let snapshot_path = directory.path().join("snapshot.json");
        let mut state: Value =
            serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
        state["populations"][0]["objects"][0]["fields"]["note"] = note;
        std::fs::write(&snapshot_path, state.to_string()).unwrap();
        let (source_exit, source_document) = run_items(directory.path(), false);
        compile(directory.path());
        std::fs::remove_file(directory.path().join("unit.native")).unwrap();
        let (package_exit, package_document) = run_items(directory.path(), true);
        for (exit, document) in [
            (source_exit, &source_document),
            (package_exit, &package_document),
        ] {
            assert_eq!(exit, 20, "{document}");
            let [item] = document["items"].as_array().unwrap().as_slice() else {
                panic!("one unadmitted item: {document}")
            };
            assert!(
                item.get("invariant").is_none() && item.get("path").is_none(),
                "no evaluated row: {item}"
            );
            let result = &item["result"];
            assert_eq!(result["disposition"]["category"], "refusal", "{result}");
            assert_eq!(result["disposition"]["stage"], "admit", "{result}");
            assert_eq!(result["basis"], "unavailable", "{result}");
            assert_eq!(
                result["axes"],
                json!({"activation": "unavailable", "execution": null, "settlement": "unavailable", "truth": null}),
                "{result}"
            );
            assert_eq!(result["usage"]["evaluation_admissions"], 0, "{result}");
            assert_eq!(
                result["usage"]["evaluation_consumed"],
                json!([]),
                "{result}"
            );
            assert_eq!(
                result["disposition"]["refusal"],
                json!({
                    "code": "ill_typed", "cause": "operator-ineligible", "fields": {
                        "type": "Order", "member": "note", "field": "note", "locus": "Field.typeRef",
                        "object": "o1", "population": id("orders"), "path": "/populations/0/objects/0/fields/note"
                    }
                }),
                "{result}"
            );
        }
        assert_eq!(
            package_document["items"][0]["result"]["disposition"],
            source_document["items"][0]["result"]["disposition"]
        );
    }
}

/// Run the program route's `value_invariants` item with the request-level
/// `limits` overrides, returning the exit code and the document, or the
/// refusal envelope the request stops with.
fn run_program_items_under(
    directory: &Path,
    limits: &std::collections::BTreeMap<fsl_foundation::Setting, u64>,
) -> Result<(i32, Value), Value> {
    let request_path = directory.join("program-request.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&json!({
            "format":"native-run/2", "accounting_policy":"filament.value.accounting/v2",
            "request":{"models":models(), "items":items(),
                "program":{"source":source("unit.native", "Unit")}}
        }))
        .unwrap(),
    )
    .unwrap();
    let overrides = fsl_command::command::RequestOverrides {
        limits: Some(limits),
        ..Default::default()
    };
    let result = fsl_command::command::run(&fsl_command::command::RunRequest {
        limits: fsl_command::command::RunLimits::default(),
        overrides,
        providers: Vec::new(),
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&request_path, &crate::negotiation::Fr290)
    })
    .map_err(|error| error.value().expect("a refusal envelope").clone())?;
    Ok((
        i32::from(result.exit_code),
        serde_json::from_str(&result.value.to_string()).unwrap(),
    ))
}

/// FR-940-AC-66: a program whose strict read-back the reader refuses (here
/// under a one-node `i2.nodes` allowance) stops its `value_invariants` item
/// with the reader's own typed refusal and runs no item, rather than
/// evaluating over the checked graph instead.
#[trace("FR-940-AC-66")]
#[test]
fn a_refused_program_read_back_stops_the_item_with_the_readers_refusal() {
    let directory = tempfile::tempdir().unwrap();
    write_inputs(directory.path(), 7);
    let generous = std::collections::BTreeMap::new();
    let (exit, _) = run_program_items_under(directory.path(), &generous).expect("the control runs");
    assert_eq!(
        exit, 0,
        "the program reads back under the default allowance"
    );
    let tight = std::collections::BTreeMap::from([(fsl_foundation::Setting::I2Nodes, 1_u64)]);
    let refusal = run_program_items_under(directory.path(), &tight)
        .expect_err("a refused read-back stops the request");
    assert_ne!(refusal["code"], "runtime_invariant", "{refusal}");
    assert!(
        refusal.get("items").is_none() && refusal["stage"] != "output",
        "no item ran: {refusal}"
    );
    assert_eq!(refusal["code"], "resource_exhausted", "{refusal}");
}

/// Run the `value_invariants` item on the package route (`package`) or the
/// source route with the caller limit `setting=bound`, returning the exit
/// code and the items document, or the refusal envelope.
fn run_with_native_limit(
    directory: &Path,
    package: bool,
    setting: fsl_foundation::Setting,
    bound: u64,
) -> Result<(i32, Value), Value> {
    let mut request = json!({"models":models(), "items":items()});
    if package {
        request["package"] = json!({"directory":"handoff"});
    } else {
        request["program"] = json!({"source":source("unit.native", "Unit")});
    }
    let request_path = directory.join("native-limit-request.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&json!({"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2", "request":request})).unwrap(),
    )
    .unwrap();
    let limits = std::collections::BTreeMap::from([(setting, bound)]);
    let result = fsl_command::command::run(&fsl_command::command::RunRequest {
        overrides: fsl_command::command::RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..fsl_command::command::RunRequest::new(&request_path, &crate::negotiation::Fr290)
    })
    .map_err(|error| error.value().expect("a refusal envelope").clone())?;
    Ok((
        i32::from(result.exit_code),
        serde_json::from_str(&result.value.to_string()).unwrap(),
    ))
}

/// Earlier intake denials do not demonstrate the funded table-read boundary.
fn check_table_limit(
    directory: &Path,
    on_package: bool,
    setting: fsl_foundation::Setting,
    expected_bound: u64,
    expected_actual: u64,
) {
    let run = |bound| run_with_native_limit(directory, on_package, setting, bound);
    let passes = |bound| {
        run(bound).is_ok_and(|(exit, document)| {
            exit == 0 && document["format"] == "native-run-items/1"
                && document["category"] == "success"
                && matches!(invariant_outcomes(&document).as_slice(), [a,b]
                    if a["disposition"]["category"] == "success" && b["disposition"]["category"] == "success")
        })
    };
    let need = smallest_sufficient(1 << 40, passes);
    assert!(
        need > 0 && passes(need),
        "{} bounds the route",
        setting.name()
    );
    assert_eq!(need - 1, expected_bound, "package={on_package}");
    assert_eq!(need, expected_actual, "package={on_package}");
    let (exit, short) = run(need - 1).expect("the item owns an exhausted table read");
    assert_eq!(exit, 22, "{short}");
    assert_eq!(short["format"], "native-run-items/1");
    assert_eq!(short["category"], "incomplete");
    assert!(short.get("code").is_none());
    assert_eq!(short["selections"], json!([{"index":0,"expanded":1}]));
    let [item] = short["items"].as_array().unwrap().as_slice() else {
        panic!("expected one exhausted item: {short}");
    };
    assert_eq!(item["selection"], 0);
    let result = &item["result"];
    assert_eq!(result["format"], "native-run-result/3");
    assert_eq!(result["stage"], "request");
    assert_eq!(result["code"], "stage_limit_exceeded");
    let kind = match setting {
        fsl_foundation::Setting::I2WorkUnits => "work-budget-exceeded",
        fsl_foundation::Setting::I2NativeJoinStorage => "logical-storage-exceeded",
        _ => panic!("the table-read control uses a native join limit"),
    };
    assert_eq!(result["cause"], kind);
    assert_eq!(
        result["details"],
        json!({
            "kind": kind,
            "setting": setting.name(),
            "bound": expected_bound.to_string(),
            "actual": expected_actual.to_string(),
        }),
        "package={on_package}, {short}"
    );
    assert!(
        result["message"].as_str().unwrap().starts_with(&format!(
            "stage_limit_exceeded: {setting}: type invariant table read:"
        )),
        "package={on_package}, need={need}, {short}"
    );
}

/// The funded invariant table read owns the first denied charge on both
/// routes. Its native work and storage limits are item results (FR-651).
#[trace("FR-255-AC-66")]
#[test]
fn the_callers_i2_limits_bound_the_native_join_budget_on_both_routes() {
    use fsl_foundation::Setting;
    let package = compiled_package_without_source(7);
    let source = tempfile::tempdir().unwrap();
    write_inputs(source.path(), 7);

    // The package route also prepares imported operation clauses. That scan
    // charges one setup unit and one per admitted graph node, even when no
    // node carries an imported clause; all nodes must be visited to know the
    // match set is empty.
    check_table_limit(package.path(), true, Setting::I2WorkUnits, 24_384, 24_385);
    check_table_limit(
        package.path(),
        true,
        Setting::I2NativeJoinStorage,
        10_945,
        10_946,
    );
    check_table_limit(
        source.path(),
        false,
        Setting::I2NativeJoinStorage,
        13_231,
        13_232,
    );
}
