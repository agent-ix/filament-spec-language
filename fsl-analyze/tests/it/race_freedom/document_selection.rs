// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise default item selection through both native-analyze/2 routes.

use super::{delayed_rmw_case, load_ordered, put, steps, unit_with};
use crate::analyze_cli_support::{
    analyze, label, litmus_request, package_selection, zero_diagnostic_grant, Workspace,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// Neither request supplies any items or a reachability answer. Compile the
/// checked handoff once, then select the memory model at request time.
fn each_document(body: &str, check: impl Fn(&std::path::Path, &str, &str)) {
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
            let mut document = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": request});
            document["request"]["memory"] = json!([{"parallel": "SB::Main::Both", "model": model}]);
            if model == "ra" {
                document["request"]["diagnostics"] =
                    json!({"load_buffering": zero_diagnostic_grant()});
            }
            let path = ws.write("selection.json", document.to_string().as_bytes());
            check(&path, route, model);
        }
    }
}

fn selected<'a>(result: &'a Value, kind: &str) -> Vec<&'a Value> {
    result["items"]
        .as_array()
        .unwrap_or_else(|| panic!("missing items: {result}"))
        .iter()
        .filter(|item| item["request"]["temporal"]["item_kind"] == kind)
        .collect()
}

fn check_selection(
    body: &str,
    formulas: usize,
    weak_verdict: Option<&str>,
    inspect: impl Fn(&Value),
) {
    each_document(body, |path, route, model| {
        let result = analyze(path).document();
        let context = format!("{route} {model}");
        assert_eq!(selected(&result, "formula").len(), formulas, "{context}");
        assert_eq!(selected(&result, "deadlock-freedom").len(), 1, "{context}");
        let races = selected(&result, "race-freedom");
        let expected = if model == "sc" { None } else { weak_verdict };
        assert_eq!(races.len(), usize::from(expected.is_some()), "{context}");
        if let Some(verdict) = expected {
            let race = races[0];
            assert_eq!(label(race), verdict, "{context}: {race}");
            if verdict == "refuted" {
                assert_eq!(race["counterexample"]["kind"], "race", "{context}: {race}");
                assert_eq!(race["replay"]["reproduced"], true, "{context}: {race}");
                inspect(&race["counterexample"]);
            }
        }
    });
}

fn delayed_conflict(counterexample: &Value) {
    let race = &counterexample["race"];
    let location = &race["location"];
    assert_eq!(location["type"], "location", "{race}");
    assert_eq!(location["object"]["identity"], "x", "{race}");
    assert_eq!(location["field"], "v", "{race}");
    let prefix = counterexample["prefix"].as_array().expect("race prefix");
    let position = |member: &str| {
        race[member]
            .as_str()
            .and_then(|text| text.parse::<usize>().ok())
            .unwrap_or_else(|| panic!("missing race position {member}: {race}"))
    };
    let earlier = position("earlier");
    let later = position("later");
    assert!(
        0 < earlier && earlier < later && later <= prefix.len(),
        "{race}"
    );
    for (at, node) in [(earlier, "Main/Both/a/A/Lx"), (later, "Main/Both/b/B/Rmw")] {
        let transition = &prefix[at - 1]["transition"];
        assert_eq!(transition["type"], "protocol-transition", "{transition}");
        assert_eq!(transition["step"], "attempt", "{transition}");
        assert_eq!(transition["node"], node, "{transition}");
    }
}

#[trace("FR-224-AC-7")]
#[test]
fn delayed_rmw_document_selection_on_source_and_strict_package() {
    check_selection(&delayed_rmw_case("acquire").body, 1, Some("proved"), |_| {});
    check_selection(
        &delayed_rmw_case("relaxed").body,
        1,
        Some("refuted"),
        delayed_conflict,
    );
}

/// The candidate receivers are x and y, even though IsX will only admit x.
/// Limit selection alone and rerun the same request at the default bound.
#[trace("FR-224-AC-9")]
#[test]
fn stopped_candidate_selection_never_returns_a_partial_item_list() {
    use crate::analyze_cli_support::{Fr290, Run};

    each_document(&super::two_plain_stores().body, |path, route, model| {
        let context = format!("{route} {model}");
        let run = |bound| {
            let mut limits = fsl_command::command::CommandLimits::analyze();
            limits.protocol_selection_bound = bound;
            Run::from_analyze_result(fsl_command::command::analyze_with_limits(
                path,
                fsl_command::command::RunLimits::default(),
                &limits,
                &Fr290,
                &filament_exact::Cancel::new(),
            ))
        };
        let low = run(Some(1));
        let result = low.document();
        if model == "sc" {
            assert_eq!(
                selected(&result, "deadlock-freedom").len(),
                1,
                "{context}: {result}"
            );
            assert!(
                selected(&result, "race-freedom").is_empty(),
                "{context}: {result}"
            );
            return;
        }
        assert_eq!(low.exit, 22, "{context}: {result}");
        assert_eq!(result["category"], "incomplete", "{context}: {result}");
        assert_eq!(result["items"], json!([]), "{context}: {result}");
        let refusal = &result["diagnostics"][0];
        assert_eq!(refusal["code"], "resource_exhausted", "{context}: {result}");
        assert_eq!(
            refusal["cause"], "insufficient-next-charge",
            "{context}: {result}"
        );
        assert_eq!(
            refusal["details"],
            json!({"limit":"max_candidates", "value":1}),
            "{context}: {result}"
        );

        let funded = run(None).document();
        let races = selected(&funded, "race-freedom");
        let [race] = races.as_slice() else {
            panic!("{context}: {funded}");
        };
        assert_eq!(label(race), "refuted", "{context}: {race}");
        assert_eq!(race["replay"]["reproduced"], true, "{context}: {race}");
    });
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
    check_selection(&body, 2, Some("proved"), |_| {});
}

#[trace("FR-224-AC-3")]
#[test]
fn ordered_stores_have_no_race_item() {
    let a = steps("A", &[put("Sa", "x", "relaxed")]);
    let b = steps("B", &[put("Sb", "x", "relaxed")]);
    check_selection(&unit_with("", "", &a, &b).body, 1, None, |_| {});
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
    check_selection(&unit_with("", "", &a, &b).body, 1, Some("refuted"), |_| {});
}
