// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-5118: ordinary and CheckAndWrite consume the same exact invariant
//! outcomes while keeping replay/checking opt-in.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, counter_request, label, Workspace};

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
