// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-850 "Equality with the source route", FR-940-AC-13 (QSL-2767): a
//! `value-validity` item of a `native-analyze/2` request that selects a v2
//! checked package settles over the package's own rows exactly as the item
//! of the request over the source settles, and never settles `unsupported`
//! for a fact the source route reads.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, bounded, counter_request, label, package_selection, request_members, Workspace,
};

/// A Boolean value clause over a bounded integer that holds everywhere.
const SMALL: &str = "function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n";
/// A Boolean value clause the check refutes at `n = 5`.
const LOW: &str = "function Low using v(n: Int[0, 9]): Boolean pure { n < 5 }\n";
/// A scalar operation that stays inside its result bound everywhere.
const WIDE: &str = "function Wide using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }\n";
const ENUM: &str = "ordered enum Status { ZED, ALPHA, MID }\nfunction Ready using v(s: Status): Boolean pure { s = Status::MID }\n";

/// The source route's document for `items` over `declarations`, the
/// package route's document for the same request, and the package bytes.
fn both(name: &str, declarations: &str, items: &Value) -> (Value, i32, Value, i32) {
    let body = format!("{declarations}{}", bounded());
    let ws = Workspace::new(name);
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    let (members, _) = package_selection(&ws, &request_members(Some(items.clone())));
    let document = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": members});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    (
        source.document(),
        source.exit,
        package.document(),
        package.exit,
    )
}

/// The package route's items and exit equal the source route's.
fn assert_parity(name: &str, declarations: &str, items: Value) -> Value {
    assert_result_parity(both(name, declarations, &items))
}

fn assert_result_parity(
    (source, source_exit, package, package_exit): (Value, i32, Value, i32),
) -> Value {
    assert_eq!(package["items"], source["items"], "{package}");
    assert_eq!(package["registry"], source["registry"], "{package}");
    assert_eq!(package["aggregate"], source["aggregate"], "{package}");
    assert_eq!(package_exit, source_exit, "{package}");
    package["items"][0].clone()
}

/// A genuine function-only request has no model or observation provision.
fn function_only_both(name: &str, declarations: &str, items: Value) -> (Value, i32, Value, i32) {
    let ws = Workspace::new(name);
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{declarations}"
    );
    ws.write("program.fsl", unit.as_bytes());
    let members = json!({"models": [],
        "program": {"source": {"file": "program.fsl", "authority": "test",
            "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}},
        "items": items});
    let document = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": members});
    let source = analyze(&ws.write("analyze.json", document.to_string().as_bytes()));
    let (members, _) = package_selection(&ws, &members);
    std::fs::remove_file(ws.path("program.fsl")).expect("the package needs no source");
    let document = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": members});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    (
        source.document(),
        source.exit,
        package.document(),
        package.exit,
    )
}

/// FR-940-AC-13: a Boolean value clause that holds settles `proved` over
/// the package route as it does over the source.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_value_clause_that_holds_equals_the_source() {
    let item = assert_parity(
        "package-value-holds",
        SMALL,
        json!([{"claim": "Small", "kind": "value-validity"}]),
    );
    assert_eq!(label(&item), "proved", "{item}");
}

/// FR-940-AC-13: a Boolean value clause the check refutes carries the
/// source route's counterexample and replay.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_value_clause_refutation_equals_the_source() {
    let item = assert_parity(
        "package-value-refutes",
        LOW,
        json!([{"claim": "Low", "kind": "value-validity"}]),
    );
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

/// A non-Boolean function declaration is inapplicable on both routes;
/// its owned scalar operation records are distinct claims.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_value_item_over_a_scalar_function_is_inapplicable() {
    let item = assert_parity(
        "package-value-scalar-inapplicable",
        WIDE,
        json!([{"claim": "Wide", "kind": "value-validity"}]),
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "inapplicable-kind",
        "{item}"
    );
}

/// An enum parameter enumerates and spells the same first counterexample
/// from authenticated package identities, including canonical member order.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_value_clause_over_an_enum_parameter_equals_the_source() {
    let item = assert_result_parity(function_only_both(
        "package-value-enum-parameter",
        ENUM,
        json!([{"claim": "Ready", "kind": "value-validity"}]),
    ));
    assert_eq!(
        item["request"]["candidates"]["backends"],
        json!([fsl_analyze::value_check::manifest::BACKEND_ID]),
        "{item}"
    );
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
    assert_eq!(
        item["counterexample"]["values"][0]["value"]["member"], "ZED",
        "{item}"
    );
    // One assignment consumes the entire budget before a body can run.
    // Both routes must retain that charge boundary and withhold a witness.
    let limited = assert_result_parity(function_only_both(
        "package-value-enum-one-case",
        ENUM,
        json!([{"claim": "Ready", "kind": "value-validity",
            "check": {"limits": {"max_cases": 1}}}]),
    ));
    assert_eq!(label(&limited), "incomplete", "{limited}");
    assert!(limited.get("counterexample").is_none(), "{limited}");
}

/// The authenticated source enum remains available beside a selected model,
/// with the source route's counterexample identity and replay.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_source_enum_beside_a_model_equals_the_source() {
    let item = assert_parity(
        "package-value-enum-model-parity",
        ENUM,
        json!([{"claim": "Ready", "kind": "value-validity"}]),
    );
    assert_eq!(
        item["request"]["candidates"]["backends"],
        json!([fsl_analyze::value_check::manifest::BACKEND_ID]),
        "{item}"
    );
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
    assert_eq!(
        item["counterexample"]["values"][0]["value"]["member"], "ZED",
        "{item}"
    );
}

/// Source unions use their already admitted payload form for value validity.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_value_union_parameter_equals_the_source() {
    let declarations = "union Shape { Empty, Circle(Boolean) }\nfunction Same using v(s: Shape): Boolean pure { s = s }\n";
    let item = assert_parity(
        "package-value-union-shape",
        declarations,
        json!([{"claim":"Same","kind":"value-validity"}]),
    );
    assert_eq!(label(&item), "proved", "{item}");
}

#[test]
#[trace("FR-940-AC-13")]
fn a_package_value_record_parameter_has_the_source_domain_refusal() {
    let result = function_only_both(
        "package-value-record-parameter",
        "record Rec { bit: Boolean; }\nfunction RecordHolds using v(p: Rec): Boolean pure { p.bit or not p.bit }\n",
        json!([{"claim":"RecordHolds","kind":"value-validity"}]),
    );
    assert_eq!(result.1, 21, "{}", result.0);
    let item = assert_result_parity(result);
    assert_eq!(label(&item), "unsupported", "{item}");
    assert_eq!(item["record"]["cause"]["code"], "unsupported_projection", "{item}");
    assert_eq!(
        item["record"]["cause"]["refusal"],
        "parameter-domain-not-enumerable",
        "{item}"
    );
}

/// FR-940-AC-13: value items mixed with a temporal clause keep the request's
/// item order and every record.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_value_item_runs_beside_a_clause_item() {
    let declarations = format!("{SMALL}{LOW}");
    assert_parity(
        "package-value-mixed",
        &declarations,
        json!([{"claim": "Bounded"},
            {"claim": "Low", "kind": "value-validity"},
            {"claim": "Small", "kind": "value-validity"}]),
    );
}

/// FR-940 "never settles `unsupported` for a fact the source route reads": a
/// value clause over the mathematical `Integer` has no bounded candidate; the
/// package route settles the record the source route settles.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_value_item_with_no_candidate_equals_the_source() {
    let declarations = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n";
    let items = json!([{"claim": "Even", "kind": "value-validity"}]);
    let (source, source_exit, package, package_exit) =
        both("package-value-unbounded", declarations, &items);
    assert_eq!(package["items"], source["items"], "{package}");
    assert_eq!(package_exit, source_exit, "{package}");
}

/// FR-850-AC-3 (negative): package bytes the strict reader refuses refuse
/// the request `invalid_package` at the request stage, with no value item
/// settled and no internal failure.
#[trace("TC-2410", "FR-850-AC-3")]
#[test]
fn malformed_package_bytes_refuse_a_value_item_typed() {
    let body = format!("{SMALL}{}", bounded());
    let ws = Workspace::new("package-value-malformed");
    let items = json!([{"claim": "Small", "kind": "value-validity"}]);
    let _ = counter_request(&ws, &body, items.clone());
    let (members, package) = package_selection(&ws, &request_members(Some(items)));
    let good: Value = serde_json::from_slice(&package).expect("package JSON");
    let mut no_rows = good.clone();
    no_rows["requirement_items"] = json!([{"kind": "value-validity"}]);
    let mut no_nodes = good;
    no_nodes["nodes"] = json!([]);
    for (name, bytes) in [
        ("empty", b"{}".to_vec()),
        ("bad-requirement-row", no_rows.to_string().into_bytes()),
        ("no-nodes", no_nodes.to_string().into_bytes()),
    ] {
        ws.write("handoff/checked-package.json", &bytes);
        let document = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": members});
        let run = analyze(&ws.write("analyze-bad.json", document.to_string().as_bytes()));
        let document = run.document();
        assert_eq!(
            document["diagnostics"][0]["code"], "invalid_package",
            "{name}: {document}"
        );
        assert_eq!(document["items"], json!([]), "{name}");
        assert_eq!(run.exit, 20, "{name}");
    }
}

/// FR-940-AC-13: a Boolean parameter's counterexample is spelled and
/// replayed as the source route does.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_package_value_clause_over_a_boolean_parameter_equals_the_source() {
    let declarations =
        "function Flagged using v(p: Boolean, n: Int[0, 3]): Boolean pure { (not p) or n <= 2 }\n";
    let item = assert_parity(
        "package-value-boolean-parameter",
        declarations,
        json!([{"claim": "Flagged", "kind": "value-validity"}]),
    );
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}
