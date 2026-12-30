// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-5118: ordinary and CheckAndWrite consume the same exact invariant
//! outcomes while keeping replay/checking opt-in.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, clause, counter_request, label, native_with_search_checkpoint_evidence,
    package_selection, Fr290, Workspace,
};
use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};

fn invariant_run(name: &str, invariant: &str, claim: &str, checked: bool) -> Value {
    let ws = Workspace::new(name);
    let path = counter_request(&ws, invariant, json!([{"claim": claim}]));
    if !checked {
        return analyze(&path).document();
    }

    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the generated request is readable"))
            .expect("the generated request is valid JSON");
    request["request"]["evidence"] = json!("checked");
    let path = ws.write(
        "checked.json",
        &serde_json::to_vec(&request).expect("request encodes"),
    );
    analyze(&path).document()
}

fn assert_counterexample_binding(item: &Value, result: &Value) {
    let counterexample = &item["counterexample"];
    let binding = &counterexample["over_binding"];
    assert_eq!(binding["type"], "reference", "{result}");
    assert_eq!(binding["identity"], "61", "{result}");
    assert_eq!(
        binding["universe"],
        json!({
            "ordinal": 0,
            "package": "test/counter",
            "path": ["model", "object_type", "ix://test/counter/Counter"]
        }),
        "{result}"
    );
    assert_eq!(
        binding["object_type"]["original"],
        json!({"package": "test/counter", "node": "ix://test/counter/Counter"}),
        "{result}"
    );
    assert_eq!(
        binding["object_type"]["owner_effective_type"],
        Value::Null,
        "{result}"
    );
    let prefix = counterexample["prefix"]
        .as_array()
        .expect("a concrete finite witness");
    assert_eq!(prefix.len(), 3, "{result}");
    assert!(
        prefix.iter().all(|step| {
            step["transition"]["operation"] == "ix://test/counter/Counter/inc"
                && step["transition"]["arguments"] == json!([])
                && step["transition"]["receiver"]["identity"] == "61"
                && step["transition"]["receiver"]["universe"] == binding["universe"]
                && step["transition"]["receiver"]["object_type"] == binding["object_type"]
        }),
        "the witness increments the bound Counter: {result}"
    );
    assert_eq!(
        prefix
            .iter()
            .map(|step| counter_state_value(&step["post_state"]))
            .collect::<Vec<_>>(),
        ["1", "2", "3"],
        "{result}"
    );
}

fn counter_state_value(post_state: &Value) -> String {
    let state = crate::analyze_cli_support::decoded_state(post_state);
    let fields = state["semantic"]["entries"][0]["value"]["entries"][0]["value"]["fields"]
        .as_array()
        .expect("the admitted Counter fields");
    let field = fields
        .iter()
        .find(|field| field["name"] == "value")
        .expect("the Counter.value field");
    assert_eq!(
        field["value"]["type"], "integer",
        "the Counter scalar type"
    );
    field["value"]["value"]
        .as_str()
        .expect("the canonical integer")
        .to_owned()
}

/// Ordinary holds keep the exact proof uncertified; checked holds retain a
/// certificate, and a violated invariant keeps its concrete witness in both
/// modes while replay is reported only for CheckAndWrite.
#[trace("FR-127-AC-22", "FR-951-AC-1", "FR-951-AC-2")]
#[test]
fn invariant_settlement_keeps_outcomes_and_gates_checking() {
    let holding = "invariant AtMostThree using v on M::Counter at current { self.value <= 3 }\n";
    let violated = "invariant AtMostTwo using v on M::Counter at current { self.value <= 2 }\n";

    let ordinary_hold = invariant_run("qsl5118-hold-ordinary", holding, "AtMostThree", false);
    assert_eq!(label(&ordinary_hold["items"][0]), "proved");
    assert_eq!(
        ordinary_hold["items"][0]["record"]["basis"]["type"],
        "exhaustive"
    );
    assert_eq!(
        ordinary_hold["items"][0]["record"]["certification"],
        "uncertified"
    );
    assert_eq!(ordinary_hold["items"][0]["checking"], "not-checked");

    let checked_hold = invariant_run("qsl5118-hold-checked", holding, "AtMostThree", true);
    assert_eq!(label(&checked_hold["items"][0]), "proved");
    assert_eq!(
        checked_hold["items"][0]["record"]["certification"],
        "certified"
    );
    assert_eq!(checked_hold["items"][0]["checking"], "checked");

    let ordinary_violation =
        invariant_run("qsl5118-violation-ordinary", violated, "AtMostTwo", false);
    assert_eq!(label(&ordinary_violation["items"][0]), "refuted");
    assert_eq!(ordinary_violation["items"][0]["checking"], "not-checked");
    assert!(ordinary_violation["items"][0].get("replay").is_none());
    assert!(!ordinary_violation["items"][0]["counterexample"]["prefix"]
        .as_array()
        .expect("the ordinary result keeps its concrete witness")
        .is_empty());

    let checked_violation = invariant_run("qsl5118-violation-checked", violated, "AtMostTwo", true);
    assert_eq!(label(&checked_violation["items"][0]), "refuted");
    assert_eq!(checked_violation["items"][0]["checking"], "checked");
    assert_eq!(checked_violation["items"][0]["replay"]["reproduced"], true);
}

/// An inexact clean completion is retained as non-proof, with its request
/// fingerprint accounting and no independent replay receipt.
#[trace("FR-126-AC-33", "FR-127-AC-20", "FR-127-AC-21")]
#[test]
fn ordinary_fingerprint_completion_is_not_a_proof() {
    let ws = Workspace::new("qsl5118-fingerprint-confirmation");
    let path = counter_request(
        &ws,
        "invariant AtMostThree using v on M::Counter at current { self.value <= 3 }\n",
        json!([{"claim": "AtMostThree"}]),
    );
    let run = native_with_search_checkpoint_evidence(
        &ws,
        &path,
        Some(FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"ab".repeat(32)).expect("valid fingerprint seed"),
        }),
        None,
        &filament_exact::Cancel::new(),
        &mut Fr290,
        &|_| None,
        fsl_foundation::evidence::EvidenceMode::Off,
    );
    let item = &run["items"][0];
    assert_eq!(label(item), "inconclusive", "{item}");
    assert_eq!(item["checking"], "not-checked", "{item}");
    assert!(item.get("replay").is_none(), "{item}");
    assert!(item.get("counterexample").is_none(), "{item}");
    assert!(item["accounting"]["fingerprint"].is_object(), "{item}");
    fsl_replay::read_outcome_document(&serde_json::to_vec(&run).expect("outcome encodes"))
        .expect("inexact completion has an admitted non-proof shape");
}

/// A fingerprint candidate takes the existing exact confirmation path even
/// when independent checking was not requested.
#[trace("FR-126-AC-33", "FR-127-AC-21")]
#[test]
fn ordinary_fingerprint_candidate_is_exactly_confirmed() {
    let ws = Workspace::new("qsl5118-fingerprint-candidate-confirmation");
    let path = counter_request(
        &ws,
        &clause("AtMostTwo", "", "always holds(c.value <= 2)"),
        json!([{"claim": "AtMostTwo"}]),
    );
    let run = native_with_search_checkpoint_evidence(
        &ws,
        &path,
        Some(FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"cd".repeat(32)).expect("valid fingerprint seed"),
        }),
        None,
        &filament_exact::Cancel::new(),
        &mut Fr290,
        &|_| None,
        fsl_foundation::evidence::EvidenceMode::Off,
    );
    let item = &run["items"][0];
    assert_eq!(label(item), "refuted", "{item}");
    assert_eq!(
        item["axes"]["settlement"], "decisive-counterexample",
        "{item}"
    );
    assert_eq!(item["checking"], "not-checked", "{item}");
    assert!(item.get("replay").is_none(), "{item}");
    assert!(item["accounting"]["fingerprint"].is_object(), "{item}");
    assert!(
        item["counterexample"]["prefix"]
            .as_array()
            .is_some_and(|path| !path.is_empty()),
        "{item}"
    );
    fsl_replay::read_outcome_document(&serde_json::to_vec(&run).expect("outcome encodes"))
        .expect("confirmed fingerprint candidate has an admitted result shape");
}

/// The C6 claim binding does not take ownership of source or package
/// counterexample projection for an ordinary temporal refutation.
#[trace("FR-127-AC-21", "FR-951-AC-1", "FR-951-AC-2")]
#[test]
fn ordinary_temporal_refutation_keeps_source_and_package_projection() {
    let ws = Workspace::new("qsl5118-temporal-refutation-projection");
    let path = counter_request(
        &ws,
        &clause("AtMostTwo", "", "always holds(c.value <= 2)"),
        json!([{"claim": "AtMostTwo"}]),
    );
    let source_result = analyze(&path).document();
    let source_item = &source_result["items"][0];
    assert_eq!(label(source_item), "refuted", "{source_result}");
    assert_eq!(source_item["checking"], "not-checked", "{source_result}");
    assert!(source_item.get("replay").is_none(), "{source_result}");
    assert!(source_item["counterexample"].is_object(), "{source_result}");
    assert_counterexample_binding(source_item, &source_result);
    assert_eq!(
        source_item["axes"]["settlement"], "engine-finding",
        "{source_result}"
    );
    fsl_replay::read_outcome_document(
        &serde_json::to_vec(&source_result).expect("source result encodes"),
    )
    .expect("source result keeps its accepted output shape");

    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the source request remains readable"))
            .expect("the source request is valid JSON");
    let (package_members, _) = package_selection(&ws, &request["request"]);
    let package_path = ws.write(
        "ordinary-package-refutation.json",
        &serde_json::to_vec(&json!({"format": "native-analyze/1", "request": package_members}))
            .expect("package request encodes"),
    );
    let package_result = analyze(&package_path).document();
    let package_item = &package_result["items"][0];
    assert_eq!(label(package_item), "refuted", "{package_result}");
    assert_eq!(package_item["checking"], "not-checked", "{package_result}");
    assert!(package_item.get("replay").is_none(), "{package_result}");
    assert!(
        package_item["counterexample"].is_object(),
        "{package_result}"
    );
    assert_counterexample_binding(package_item, &package_result);
    assert_eq!(
        package_item["axes"]["settlement"], "engine-finding",
        "{package_result}"
    );
    fsl_replay::read_outcome_document(
        &serde_json::to_vec(&package_result).expect("package result encodes"),
    )
    .expect("package result keeps its accepted output shape");
}

/// Checked settlement retains the original nonempty universe selector list
/// when it reconstructs the subject used by the certificate checker.
#[trace("FR-1030-AC-13", "FR-127-AC-22", "FR-951-AC-1")]
#[test]
fn checked_temporal_clause_keeps_admitted_universe_selectors() {
    let ws = Workspace::new("qsl5118-universe-selectors");
    let path = counter_request(
        &ws,
        &clause("AtMostThree", "", "always holds(c.value <= 3)"),
        json!([{"claim": "AtMostThree"}]),
    );
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the generated request is readable"))
            .expect("the request is valid JSON");
    let mut universe: Value = serde_json::from_slice(
        &std::fs::read(ws.path("start.json")).expect("the initial document is readable"),
    )
    .expect("the initial document is valid JSON");
    universe["identity"]["identity"] = json!("universe");
    ws.write(
        "universe.json",
        &serde_json::to_vec(&universe).expect("universe encodes"),
    );
    request["request"]["documents"]
        .as_array_mut()
        .expect("the document list is an array")
        .push(json!({"file": "universe.json"}));
    request["request"]["subject"] = json!({
        "initial_states": [{"authority": "test", "identity": "start"}],
        "universes": [{"authority": "test", "identity": "universe"}],
        "proof_bounds": []
    });
    request["request"]["evidence"] = json!("checked");
    let path = ws.write(
        "checked-universe.json",
        &serde_json::to_vec(&request).expect("request encodes"),
    );
    let result = analyze(&path).document();
    assert_eq!(label(&result["items"][0]), "proved", "{result}");
    assert_eq!(result["items"][0]["checking"], "checked", "{result}");
    assert_eq!(
        result["items"][0]["record"]["certification"], "certified",
        "{result}"
    );

    let (mut package_members, _) = package_selection(&ws, &request["request"]);
    package_members["subject"] = request["request"]["subject"].clone();
    package_members["evidence"] = json!("checked");
    let package_path = ws.write(
        "checked-package-universe.json",
        &serde_json::to_vec(&json!({"format": "native-analyze/1", "request": package_members}))
            .expect("package request encodes"),
    );
    let package_result = analyze(&package_path).document();
    assert_eq!(
        label(&package_result["items"][0]),
        "proved",
        "{package_result}"
    );
    assert_eq!(
        package_result["items"][0]["checking"], "checked",
        "{package_result}"
    );
    assert_eq!(
        package_result["items"][0]["record"]["certification"], "certified",
        "{package_result}"
    );
}
