// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise default item selection through both native-analyze/1 routes.

use super::{delayed_rmw_case, load_ordered, put, steps, unit_with};
use crate::analyze_cli_support::{
    analyze, label, litmus_request, package_selection, zero_diagnostic_grant, Workspace,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// Neither request supplies any items or a reachability answer. Compile the
/// checked handoff once, then select the memory model at request time.
fn check_selection(body: &str, formulas: usize, weak_verdict: Option<&str>) {
    let ws = Workspace::new("race-selection");
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    let source_path = litmus_request(
        &ws,
        body,
        json!({"subject": {"protocol": {
            "protocol": "SB",
            "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
            "roles": {"w": binding, "c": binding}
        }}}),
    );
    let source: Value = serde_json::from_slice(&std::fs::read(source_path).unwrap()).unwrap();
    let (package, _) = package_selection(&ws, &source["request"]);
    assert!(package.get("program").is_none());
    assert!(package.get("package").is_some());
    for (route, request) in [("source", &source["request"]), ("bare", &package)] {
        assert!(request.get("items").is_none());
        for model in ["ra", "tso", "sc"] {
            let mut document = json!({"format": "native-analyze/1", "request": request});
            document["request"]["memory"] = json!([{"parallel": "SB::Main::Both", "model": model}]);
            if model == "ra" {
                document["request"]["diagnostics"] =
                    json!({"load_buffering": zero_diagnostic_grant()});
            }
            let result =
                analyze(&ws.write("selection.json", document.to_string().as_bytes())).document();
            let context = format!("{route} {model}");
            let items = result["items"]
                .as_array()
                .unwrap_or_else(|| panic!("{context}: {result}"));
            let selected = |kind: &str| {
                items
                    .iter()
                    .filter(|item| item["request"]["temporal"]["item_kind"] == kind)
                    .collect::<Vec<_>>()
            };
            assert_eq!(selected("formula").len(), formulas, "{context}");
            assert_eq!(selected("deadlock-freedom").len(), 1, "{context}");
            let races = selected("race-freedom");
            let expected = if model == "sc" { None } else { weak_verdict };
            assert_eq!(races.len(), usize::from(expected.is_some()), "{context}");
            if let Some(verdict) = expected {
                let race = races[0];
                assert_eq!(label(race), verdict, "{context}: {race}");
                if verdict == "refuted" {
                    assert_eq!(race["counterexample"]["kind"], "race", "{context}: {race}");
                    assert_eq!(race["replay"]["reproduced"], true, "{context}: {race}");
                }
            }
        }
    }
}

#[trace("FR-224-AC-7")]
#[test]
fn delayed_rmw_document_selection_on_source_and_strict_package() {
    check_selection(&delayed_rmw_case("acquire").body, 1, Some("proved"));
    check_selection(&delayed_rmw_case("relaxed").body, 1, Some("refuted"));
}

/// Both authored formulas select the same subject. The second store passes
/// the selected operation precondition on x but its attempt always rejects.
#[trace("FR-224-AC-3", "FR-224-AC-8")]
#[test]
fn two_claims_share_one_proved_item_when_the_conflict_cannot_execute() {
    let a = steps("A", &[put("Sa", "x", "")]);
    let b = steps("B", &[put("Sb", "x", "").replace("{ true }", "{ false }")]);
    let mut body = unit_with("", "", &a, &b).body;
    body.push_str("temporal Unchanged using t0 over (k: M::Core) clock \"model-steps\" on origin { always holds(k.r1 = 3) }\n");
    check_selection(&body, 2, Some("proved"));
}

#[trace("FR-224-AC-3")]
#[test]
fn ordered_stores_have_no_race_item() {
    let a = steps("A", &[put("Sa", "x", "relaxed")]);
    let b = steps("B", &[put("Sb", "x", "relaxed")]);
    check_selection(&unit_with("", "", &a, &b).body, 1, None);
}

/// Reading y stores zero into the register that initially holds three.
/// After that step both plain writes of x can execute.
#[trace("FR-224-AC-3")]
#[test]
fn a_later_true_attempt_predicate_keeps_the_race_item() {
    let a = steps("A", &[put("Sa", "x", "")]);
    let b = steps(
        "B",
        &[
            load_ordered("ReadY", "y", 2, ""),
            put("Sb", "x", "").replace("{ true }", "{ k.r2 = 0 }"),
        ],
    );
    check_selection(&unit_with("", "", &a, &b).body, 1, Some("refuted"));
}
