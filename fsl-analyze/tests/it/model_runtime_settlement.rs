// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-5118: ordinary and CheckAndWrite consume the same exact invariant
//! outcomes while keeping replay/checking opt-in.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, clause, counter_request, label, native_with_search_controls, package_selection,
    Workspace,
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

/// An inexact search candidate still takes the exact confirmation route even
/// when ordinary evidence was requested.
#[trace("FR-126-AC-33", "FR-127-AC-20", "FR-127-AC-21")]
#[test]
fn fingerprint_candidate_is_confirmed_before_ordinary_refutation() {
    let ws = Workspace::new("qsl5118-fingerprint-confirmation");
    let path = counter_request(
        &ws,
        "invariant AtMostTwo using v on M::Counter at current { self.value <= 2 }\n",
        json!([{"claim": "AtMostTwo"}]),
    );
    let run = native_with_search_controls(
        &ws,
        &path,
        Some(FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"ab".repeat(32)).expect("valid fingerprint seed"),
        }),
        None,
    );
    let item = &run["items"][0];
    assert_eq!(label(item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
    assert!(!item["counterexample"]["prefix"]
        .as_array()
        .expect("confirmation retains the concrete witness")
        .is_empty());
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
    request["request"]["initial_states"] = json!([{"authority": "test", "identity": "start"}]);
    request["request"]["universes"] = json!([{"authority": "test", "identity": "universe"}]);
    request["request"]["evidence"] = json!("checked");
    let path = ws.write(
        "checked-universe.json",
        &serde_json::to_vec(&request).expect("request encodes"),
    );
    let result = analyze(&path).document();
    assert_eq!(label(&result["items"][0]), "proved", "{result}");
    assert_eq!(result["items"][0]["checking"], "checked", "{result}");
    assert_eq!(
        result["items"][0]["record"]["certification"],
        "certified",
        "{result}"
    );

    let (mut package_members, _) = package_selection(&ws, &request["request"]);
    package_members["initial_states"] = request["request"]["initial_states"].clone();
    package_members["universes"] = request["request"]["universes"].clone();
    package_members["evidence"] = json!("checked");
    let package_path = ws.write(
        "checked-package-universe.json",
        &serde_json::to_vec(&json!({"format": "native-analyze/1", "request": package_members}))
            .expect("package request encodes"),
    );
    let package_result = analyze(&package_path).document();
    assert_eq!(label(&package_result["items"][0]), "proved", "{package_result}");
    assert_eq!(package_result["items"][0]["checking"], "checked", "{package_result}");
    assert_eq!(
        package_result["items"][0]["record"]["certification"],
        "certified",
        "{package_result}"
    );
}
