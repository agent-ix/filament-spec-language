// SPDX-License-Identifier: AGPL-3.0-or-later
//! Named-reward documents are recomputed by a fresh qualified-core process.

use super::bounded::{
    alter_keys, document, document_limits, key, mutate, request_with, requests_with_accounting,
    run, run_with,
};
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const DOMAIN: &[u8] = include_bytes!("../fixtures/reward.semantic-ir.json");
const SNAPSHOT: &[u8] = include_bytes!("../fixtures/link.snapshot.json");
// Checker conformance fixtures need room for analyzer certificate production.
const CHECKER_FIXTURE_WORK: u64 = 10_000_000;
fn header() -> String {
    // Retain the production fixture's admitted language identity.
    let language = include_str!("../fixtures/link.native")
        .lines()
        .next()
        .unwrap();
    format!(
        "{language}\nprofile v = \"filament.model.complete/v1\";\nprofile inf = \"filament.temporal.infinite-trace/v1\";\nmodel M = \"test/link\";\n"
    )
}

fn claim(model: &str, scheduler: &str, op: &str, threshold: &str, target: &str) -> String {
    format!(
        "{model}\nprobabilistic Likely using inf on M over (m: M::Msg) under {scheduler} on origin {{ expected accumulate cost until holds({target}) {op} {threshold} }}\n"
    )
}

fn retry_value_two() -> String {
    format!(
        "{}\n\
        pre A using v on M::Msg::send_a {{ self.attempts = 0 or (self.attempts = 1 and not self.delivered) }}\n\
        post A_done using v on M::Msg::send_a {{ self.attempts - pre(self.attempts) = (if pre(self.attempts) = 0 then 1 else if lost then 1 else 0) and self.delivered = (pre(self.attempts) = 1 and lost) }}\n\
        pre B using v on M::Msg::send_b {{ false }}\n\
        post B_done using v on M::Msg::send_b {{ false }}\n\
        pre C using v on M::Msg::send_c {{ false }}\n\
        post C_done using v on M::Msg::send_c {{ false }}\n\
        random Msg::send_a(lost) ~ {{ true: 1, false: 1 }};\n\
        random Msg::send_b(lost) ~ {{ true: 1, false: 1 }};\n\
        random Msg::send_c(lost) ~ {{ true: 1, false: 1 }};\n\
        reward cost on Msg::send_a = 1;\n\
        workload Steady on M {{ weight Msg::send_a = 1; weight Msg::send_b = 0; weight Msg::send_c = 0; }}\n\
        terminal Stop using v on M when {{ self.delivered }};\n",
        header()
    )
}

fn two_step() -> String {
    format!(
        "{}\n\
        pre A using v on M::Msg::send_a {{ self.attempts = 0 }}\n\
        post A_done using v on M::Msg::send_a {{ self.attempts = 1 and not self.delivered }}\n\
        pre B using v on M::Msg::send_b {{ self.attempts = 0 }}\n\
        post B_done using v on M::Msg::send_b {{ self.attempts = 2 and self.delivered }}\n\
        pre C using v on M::Msg::send_c {{ self.attempts = 1 }}\n\
        post C_done using v on M::Msg::send_c {{ self.attempts = 2 and self.delivered }}\n\
        random Msg::send_a(lost) ~ {{ true: 1, false: 1 }};\n\
        random Msg::send_b(lost) ~ {{ true: 1, false: 1 }};\n\
        random Msg::send_c(lost) ~ {{ true: 1, false: 1 }};\n\
        reward cost on Msg::send_a = 1;\n\
        reward cost on Msg::send_b = 4;\n\
        reward cost on Msg::send_c = 2;\n\
        terminal Stop using v on M when {{ self.attempts = 2 }};\n\
        workload Even on M {{ weight Msg::send_a = 1; weight Msg::send_b = 1; weight Msg::send_c = 1; }}\n",
        header()
    )
}

fn draws(cost: &str) -> String {
    format!(
        "{}\n\
        pre A using v on M::Msg::send_a {{ self.attempts = 0 }}\n\
        post A_done using v on M::Msg::send_a {{ self.attempts = 1 and self.delivered = (not lost) }}\n\
        pre B using v on M::Msg::send_b {{ false }}\n\
        post B_done using v on M::Msg::send_b {{ self.attempts = 2 and self.delivered }}\n\
        pre C using v on M::Msg::send_c {{ false }}\n\
        post C_done using v on M::Msg::send_c {{ self.attempts = 2 and self.delivered }}\n\
        random Msg::send_a(lost) ~ {{ true: 1, false: 1 }};\n\
        random Msg::send_b(lost) ~ {{ true: 1, false: 1 }};\n\
        random Msg::send_c(lost) ~ {{ true: 1, false: 1 }};\n\
        reward cost on Msg::send_a = {cost};\n\
        terminal Stop using v on M when {{ self.attempts = 1 }};\n\
        workload Even on M {{ weight Msg::send_a = 1; weight Msg::send_b = 1; weight Msg::send_c = 1; }}\n",
        header()
    )
}

fn proof(source: &str) -> Value {
    let (request, settlement) = request_with(source, SNAPSHOT, ExactProbLimits::default(), DOMAIN);
    request.unwrap_or_else(|| {
        panic!("reward proof must retain its document: {settlement:?}\n{source}")
    })
}

fn replace_source(request: &mut Value, source: &str) {
    request["source"]["content"] = json!(source);
    request["byte_provision"][0][2] = json!(source.as_bytes());
}

fn accepted(request: &Value, n: &str, d: &str) {
    let (code, output) = run(request);
    assert_eq!(code, 0, "{output}");
    assert_eq!(output["value"], json!({"numerator": n, "denominator": d}));
}

#[trace("TC-3151")]
#[test]
fn partial_reward_lower_certificate_uses_infinite_upper_bound() {
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 1;
    let source = claim(&two_step(), "Even", ">=", "rational(0,1)", "m.delivered");
    let (request, settlement) = request_with(&source, SNAPSHOT, limits, DOMAIN);
    let request = request.unwrap_or_else(|| {
        panic!("the explored reward prefix proves the zero lower bound: {settlement:?}")
    });
    let doc = document(&request);
    assert_eq!(doc["kind"], "lower");
    let (code, output) = run(&request);
    assert_eq!(code, 0, "{output}");
    let fsl_analyze::analyze::Settlement::Terminal(record) = settlement else {
        panic!("partial reward proof settles: {settlement:?}");
    };
    assert!(matches!(
        record.value(),
        fsl_replay::TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::ValueBounds {
                upper: fsl_replay::ExactBound::Infinity,
                exploration: fsl_replay::BoundsExploration::Partial,
                ..
            },
            ..
        }
    ));
}

/// The partial expected-reward `lower` document, read over its one named state
/// and that state's successors or over the whole graph, rejects the same false
/// documents.
#[trace("TC-3212", "FSpec-FR-412-AC-5")]
#[test]
fn a_partial_reward_lower_checked_either_way_refuses_a_false_document() {
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 1;
    let source = claim(&two_step(), "Even", ">=", "rational(0,1)", "m.delivered");
    let (request, settlement) = request_with(&source, SNAPSHOT, limits, DOMAIN);
    let wide = request.unwrap_or_else(|| panic!("a partial reward proof: {settlement:?}"));
    let mut narrow = wide.clone();
    narrow["limits"]["states"] = json!(1);
    let emitted = document(&wide);
    let initial = emitted["values"][0]["state"].clone();
    let ordinal = emitted["identity"]["ordinal"].as_u64().unwrap();
    for request in [&narrow, &wide] {
        // `1/2 (1 + 0) + 1/2 (4 + 0)` with both successors unnamed.
        accepted(request, "5", "2");
        let (code, output) = run(&mutate(request, |doc| {
            doc["values"][0]["value"] = json!({"numerator": "3", "denominator": "1"});
        }));
        assert_eq!(code, 1, "{output}");
        assert_eq!(output["rule"], "inequality-fails", "{output}");
        assert_eq!(output["at"], json!({"product_key": initial}), "{output}");
        let (code, output) = run(&mutate(request, |doc| doc["ranking"] = json!([])));
        assert_eq!(code, 1, "{output}");
        assert_eq!(output["rule"], "malformed", "{output}");
        assert_eq!(output["at"], json!({"member": "ranking"}), "{output}");
        let (code, output) = run(&mutate(request, |doc| {
            doc["identity"]["ordinal"] = json!(ordinal + 1);
        }));
        assert_eq!(code, 2, "{output}");
        assert_eq!(output["status"], "refused", "{output}");
        assert!(
            output["reason"]
                .as_str()
                .unwrap()
                .contains("conflicting_identity"),
            "{output}"
        );
    }
}

/// An unnamed continuation cannot invalidate the lower prefix: a cycle or
/// failure to reach the target has positive-infinite expected reward.
#[trace("FR-201-AC-68")]
#[test]
fn a_partial_reward_lower_does_not_admit_the_whole_continuation() {
    for continuation in ["self.attempts = 1 and not self.delivered", "false"] {
        let model = two_step()
            .replace("pre C using v on M::Msg::send_c { self.attempts = 1 }", &format!("pre C using v on M::Msg::send_c {{ {continuation} }}"))
            .replace("post C_done using v on M::Msg::send_c { self.attempts = 2 and self.delivered }", "post C_done using v on M::Msg::send_c { self.attempts = 1 and not self.delivered }");
        let source = claim(&model, "Even", ">=", "rational(0,1)", "m.delivered");
        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_states = 1;
        let (request, settlement) = request_with(&source, SNAPSHOT, limits, DOMAIN);
        let request = request.unwrap_or_else(|| {
            panic!("the named acyclic prefix has a lower proof: {settlement:?}")
        });
        assert_eq!(document(&request)["values"].as_array().unwrap().len(), 1);
        for max_states in [1, 1000] {
            let mut offered = request.clone();
            offered["limits"]["states"] = json!(max_states);
            accepted(&offered, "5", "2");
        }
        let mut counterpart = request.clone();
        counterpart["claim_side"] = json!(false);
        let (code, output) = run(&counterpart);
        assert_eq!(
            code, 2,
            "the counterpart retains whole-graph admission: {output}"
        );
        assert_eq!(output["status"], "unsupported", "{output}");
    }
}

/// The acyclic expected-reward `upper` keeps its properness ranking through
/// the value-bounds wrapping (FR-1042 "Conditions"): the checker accepts it,
/// and refuses it with a changed rank, no ranking or a lowered value.
#[trace("TC-3151")]
#[test]
fn an_acyclic_reward_upper_keeps_its_ranking_and_refuses_a_changed_one() {
    let source = claim(&two_step(), "Even", "<=", "rational(4,1)", "m.delivered");
    let exact = proof(&source);
    let limits = document_limits(&exact);
    let cancel = filament_exact::Cancel::new();
    let read = fsl_replay::read_probability_proof_document(
        exact["certificate"].as_str().unwrap().as_bytes(),
        limits,
        &cancel,
    )
    .unwrap();
    let bytes = fsl_replay::write_value_bounds_proof_document(
        &read,
        fsl_replay::SubsystemBoundKind::Upper,
        fsl_analyze::analyze::proof_members(&read, fsl_replay::SubsystemBoundKind::Upper).unwrap(),
        limits,
        &cancel,
        None,
    )
    .unwrap();
    let mut upper = exact.clone();
    upper["certificate"] = json!(String::from_utf8(bytes).unwrap());
    let emitted = document(&upper);
    assert_eq!(emitted["kind"], "upper");
    assert_eq!(emitted["ranking"], document(&exact)["ranking"]);
    // `1/2 (1 + 2) + 1/2 * 4`.
    accepted(&upper, "7", "2");

    let value = json!({"numerator": "7", "denominator": "2"});
    let initial = emitted["values"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["value"] == value)
        .expect("the initial row")["state"]
        .clone();
    let at_initial = json!({"product_key": initial});
    let row = |doc: &Value, list: &str| {
        doc[list]
            .as_array()
            .unwrap()
            .iter()
            .position(|row| row["state"] == initial)
            .expect("the initial row")
    };
    let refused = |request: &Value, rule: &str, at: &Value| {
        let (code, output) = run(request);
        assert_eq!(code, 1, "{output}");
        assert_eq!(output["rule"], rule, "{output}");
        assert_eq!(output["at"], *at, "{output}");
    };
    let reranked = mutate(&upper, |doc| {
        let at = row(doc, "ranking");
        doc["ranking"][at]["rank"] = json!(0);
    });
    refused(&reranked, "rank-broken", &at_initial);
    let unranked = mutate(&upper, |doc| doc["ranking"] = json!([]));
    refused(&unranked, "malformed", &json!({"member": "ranking"}));
    let lowered = mutate(&upper, |doc| {
        let at = row(doc, "values");
        doc["values"][at]["value"] = json!({"numerator": "3", "denominator": "1"});
    });
    refused(&lowered, "inequality-fails", &at_initial);
}

/// FR-1042-AC-20: the geometric retry reward is two; both interval bounds are
/// independently accepted and reject a changed value.
#[trace("TC-3212", "FR-1042-AC-20")]
#[test]
fn low_budget_expected_reward_bounds_are_accepted_by_the_separate_checker() {
    let source = claim(
        &retry_value_two(),
        "Steady",
        ">=",
        "rational(3,2)",
        "m.delivered",
    );
    let limits = ExactProbLimits {
        max_rational_bits: 1,
        precision_bits: 4,
        max_precision_bits: 16,
        ..ExactProbLimits::default()
    };
    let mut accounting = fsl_replay::AccountingLimits::default().0;
    accounting.work_units = CHECKER_FIXTURE_WORK;
    let (requests, settlement) =
        requests_with_accounting(&source, SNAPSHOT, limits, DOMAIN, accounting, false);
    let [lower, upper] = requests.as_slice() else {
        panic!("the reward interval has two documents: {settlement:?}");
    };
    let fsl_analyze::analyze::Settlement::Terminal(record) = settlement else {
        panic!("the reward interval settles terminal: {settlement:?}");
    };
    assert!(matches!(
        record.value(),
        fsl_replay::TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::ValueBounds { .. },
            certification: fsl_replay::Certification::Certified,
        }
    ));
    assert_eq!(document(lower)["kind"], "lower");
    assert_eq!(document(upper)["kind"], "upper");
    for request in [lower, upper] {
        let (code, output) = run(request);
        assert_eq!(code, 0, "{output}");
        let changed = mutate(request, |doc| {
            doc["values"][0]["value"] = json!({"numerator":"1","denominator":"7"});
        });
        assert_ne!(run(&changed).0, 0, "mutated reward bound must fail");
    }
}

/// FR-201-AC-6 / FR-1042-AC-19: an omitted undecided successor uses the lower
/// bound zero; the full upper counterpart still names every product state.
#[trace("TC-3212", "TC-1197", "FR-1042-AC-19", "FR-201-AC-6")]
#[test]
fn subset_reward_lower_and_full_upper_are_accepted_by_the_separate_checker() {
    let source = claim(
        &retry_value_two(),
        "every scheduler",
        ">=",
        "rational(1,2)",
        "m.delivered",
    );
    let (base_request, settlement) =
        request_with(&source, SNAPSHOT, ExactProbLimits::default(), DOMAIN);
    let base_request = base_request
        .unwrap_or_else(|| panic!("the exact reward base has a document: {settlement:?}"));
    let base = document(&base_request);
    let values = base["values"].as_array().unwrap();
    let target = base["objective"]["targets"][0].clone();
    let rows = base["ranking"].as_array().unwrap();
    let initial = rows
        .iter()
        .max_by_key(|row| row["rank"].as_u64().unwrap())
        .unwrap()["state"]
        .clone();
    let omitted = values
        .iter()
        .find(|row| row["state"] != initial && row["state"] != target)
        .expect("the undecided retry successor")["state"]
        .clone();
    let mut lower = json!({
        "identity": base["identity"],
        "objective": {"profile": "filament.probability-objective/value-bounds/v1", "base": base["objective"]},
        "kind": "lower",
        "values": values.iter().filter(|row| row["state"] != omitted).cloned().collect::<Vec<_>>(),
    });
    for row in lower["values"].as_array_mut().unwrap() {
        if row["state"] == initial {
            row["value"] = json!({"numerator":"1","denominator":"1"});
        }
        if row["state"] == target {
            row["value"] = json!({"numerator":"0","denominator":"1"});
        }
    }
    let mut ranked_lower = lower.clone();
    ranked_lower["ranking"] = base["ranking"].clone();
    let mut upper = json!({
        "identity": base["identity"],
        "objective": {"profile": "filament.probability-objective/value-bounds/v1", "base": base["objective"]},
        "kind": "upper",
        "values": base["values"],
        "ranking": base["ranking"],
    });
    for row in upper["values"].as_array_mut().unwrap() {
        if row["state"] == initial {
            row["value"] = json!({"numerator":"3","denominator":"1"});
        } else if row["state"] == omitted {
            row["value"] = json!({"numerator":"2","denominator":"1"});
        } else if row["state"] == target {
            row["value"] = json!({"numerator":"0","denominator":"1"});
        }
    }
    for (doc, claim_side) in [(&lower, true), (&upper, false)] {
        let mut request = base_request.clone();
        request["certificate"] = json!(serde_json::to_string(doc).unwrap());
        request["claim_side"] = json!(claim_side);
        let (code, output) = run(&request);
        assert_eq!(code, 0, "claim_side={claim_side}: {output}");
        if claim_side {
            let changed = mutate(&request, |doc| {
                for row in doc["values"].as_array_mut().unwrap() {
                    if row["state"] == initial {
                        row["value"] = json!({"numerator":"2","denominator":"1"});
                    }
                }
            });
            assert_eq!(run(&changed).1["rule"], "inequality-fails");
        }
    }
    let mut request = base_request.clone();
    request["certificate"] = json!(serde_json::to_string(&ranked_lower).unwrap());
    request["claim_side"] = json!(true);
    let (code, output) = run(&request);
    assert_eq!(
        code, 1,
        "a supplied expected-reward lower ranking must be malformed: {output}"
    );
    assert_eq!(output["rule"], "malformed", "{output}");
    assert_eq!(output["at"]["member"], "ranking", "{output}");
}

/// FR-201-AC-6 / FR-1042-AC-19: expected-reward lower bounds need no progress
/// ranking, while a supplied ranking is outside FR-1042's exact member contract.
#[trace("TC-3212", "TC-1197", "FR-1042-AC-19", "FR-201-AC-6")]
#[test]
fn whole_expected_reward_lower_omits_and_rejects_ranking() {
    let source = claim(
        &retry_value_two(),
        "Steady",
        ">=",
        "rational(1,2)",
        "m.delivered",
    );
    let limits = ExactProbLimits {
        max_rational_bits: 1,
        precision_bits: 4,
        max_precision_bits: 16,
        ..ExactProbLimits::default()
    };
    let mut accounting = fsl_replay::AccountingLimits::default().0;
    accounting.work_units = CHECKER_FIXTURE_WORK;
    let (requests, settlement) =
        requests_with_accounting(&source, SNAPSHOT, limits, DOMAIN, accounting, false);
    let [lower, _upper] = requests.as_slice() else {
        panic!("the reward interval has two documents: {settlement:?}");
    };
    assert_eq!(document(lower)["kind"], "lower");
    assert!(document(lower).get("ranking").is_none());
    let (unranked_code, unranked_output) = run(lower);
    assert_eq!(
        unranked_code, 0,
        "a whole expected-reward lower needs no ranking: {unranked_output}"
    );

    let (base_request, base_settlement) =
        request_with(&source, SNAPSHOT, ExactProbLimits::default(), DOMAIN);
    let base_request = base_request
        .unwrap_or_else(|| panic!("the exact reward base has a document: {base_settlement:?}"));
    let ranked = mutate(lower, |doc| {
        doc["ranking"] = document(&base_request)["ranking"].clone();
    });
    let (code, output) = run(&ranked);
    assert_eq!(
        code, 1,
        "a supplied expected-reward ranking must be malformed: {output}"
    );
    assert_eq!(output["rule"], "malformed", "{output}");
    assert_eq!(output["at"]["member"], "ranking", "{output}");
}

#[trace("TC-636", "FR-201-AC-22", "FR-282-AC-17")]
#[test]
fn reward_core_keys_costs_and_rows_share_the_exact_working_storage_boundary() {
    let request = proof(&claim(
        &two_step(),
        "Even",
        ">=",
        "rational(7,2)",
        "m.delivered",
    ));
    accepted(&request, "7", "2");
    let mut lower = 0;
    let mut upper = request["limits"]["storage_bytes"].as_u64().unwrap();
    while upper - lower > 1 {
        let offered = lower + (upper - lower) / 2;
        let mut bounded = request.clone();
        bounded["limits"]["storage_bytes"] = json!(offered);
        let (code, output) = run(&bounded);
        if code == 0 {
            upper = offered;
        } else {
            assert_eq!(code, 2, "{output}");
            assert_eq!(output["status"], "stopped");
            assert_eq!(
                output["limit"]["setting"],
                "certificate_check.max_working_bytes"
            );
            assert_eq!(output["limit"]["bound"], json!(offered));
            assert!(output["limit"]["actual"].as_u64().unwrap() > offered);
            assert!(output.get("value").is_none());
            lower = offered;
        }
    }
    let mut exact = request.clone();
    exact["limits"]["storage_bytes"] = json!(upper);
    accepted(&exact, "7", "2");
    exact["limits"]["storage_bytes"] = json!(lower);
    let (code, output) = run(&exact);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["limit"]["bound"], json!(lower));
    assert_eq!(output["limit"]["actual"], json!(upper));
    assert!(output.get("value").is_none());
}

#[trace("TC-636", "FR-201-AC-19", "FR-282-AC-16")]
#[test]
fn two_step_named_reward_checks_minimum_maximum_and_both_workload_bounds() {
    for (scheduler, op, threshold, n, d, beyond) in [
        ("every scheduler", ">=", "3", "3", "1", "4"),
        ("every scheduler", "<=", "4", "4", "1", "3"),
        ("Even", ">=", "rational(7,2)", "7", "2", "4"),
        ("Even", "<=", "rational(7,2)", "7", "2", "3"),
    ] {
        let source = claim(&two_step(), scheduler, op, threshold, "m.delivered");
        let request = proof(&source);
        accepted(&request, n, d);
        let doc = document(&request);
        assert_eq!(
            doc["objective"]["profile"],
            "filament.probability-objective/expected-reward/v1"
        );
        assert_eq!(doc["objective"]["reward"][1], "cost");
        assert!(doc["objective"]["unit"].is_null());
        for row in doc["values"].as_array().unwrap() {
            let full = key(&row["state"]);
            assert!(!full[1].is_null());
            assert_eq!(
                &full.as_array().unwrap()[5..],
                &[Value::Null, Value::Null, Value::Null]
            );
        }
        let mut stronger = request.clone();
        super::bounded::replace_source_and_rebind(
            &mut stronger,
            &claim(&two_step(), scheduler, op, beyond, "m.delivered"),
        );
        let (code, output) = run(&stronger);
        assert_eq!(code, 1, "{output}");
        assert_eq!(output["rule"], "threshold-missed");
        let false_claim = claim(&two_step(), scheduler, op, beyond, "m.delivered");
        let (emitted, settlement) =
            request_with(&false_claim, SNAPSHOT, ExactProbLimits::default(), DOMAIN);
        assert!(
            emitted.is_none(),
            "reward refutations have no proof document"
        );
        assert!(
            matches!(&settlement,
            fsl_analyze::analyze::Settlement::Terminal(terminal)
                if terminal.value() == &fsl_replay::TerminalValue::Refuted),
            "a failing expected-reward claim is refuted by a replayed certificate (FR-202): {settlement:?}"
        );
        if scheduler == "Even" {
            let changed_model =
                two_step().replace("weight Msg::send_a = 1", "weight Msg::send_a = 3");
            let mut changed_workload = request.clone();
            super::bounded::replace_source_and_rebind(
                &mut changed_workload,
                &claim(&changed_model, scheduler, op, threshold, "m.delivered"),
            );
            let (code, output) = run(&changed_workload);
            assert_eq!(code, 1, "{output}");
            assert_eq!(output["rule"], "inequality-fails");
        }
        let target = doc["objective"]["targets"][0].clone();
        let target_one = mutate(&request, |doc| {
            let row = doc["values"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|row| row["state"] == target)
                .unwrap();
            row["value"]["numerator"] = json!("1");
        });
        let (code, output) = run(&target_one);
        assert_eq!(code, 1, "{output}");
        assert_eq!(output["rule"], "inequality-fails");
    }
}

#[trace("TC-636", "FR-201-AC-20", "FR-201-AC-21", "FR-282-AC-16")]
#[test]
fn independent_draw_costs_accept_value_preserving_swap_and_reject_changed_equation() {
    let source = claim(
        &draws("if lost then 2 else 6"),
        "every scheduler",
        ">=",
        "4",
        "m.attempts = 1",
    );
    let request = proof(&source);
    accepted(&request, "4", "1");
    for (cost, code) in [
        ("if lost then 6 else 2", 0),
        ("if lost then 2 else 8", 1),
        ("1", 1),
    ] {
        let edited = claim(&draws(cost), "every scheduler", ">=", "4", "m.attempts = 1");
        let mut changed = request.clone();
        replace_source(&mut changed, &edited);
        let (stale_code, stale) = run(&changed);
        assert_eq!(stale_code, 2, "{cost}: {stale}");
        assert_eq!(stale["status"], "refused");
        assert_eq!(
            stale["reason"],
            "conflicting_identity: probability certificate"
        );
        super::bounded::replace_source_and_rebind(&mut changed, &edited);
        let (actual, output) = run(&changed);
        assert_eq!(actual, code, "{cost}: {output}");
        if code == 1 {
            assert_eq!(output["rule"], "inequality-fails");
        }
    }
    let edited_weights = source.replace(
        "Msg::send_a(lost) ~ { true: 1, false: 1 }",
        "Msg::send_a(lost) ~ { true: 3, false: 1 }",
    );
    let mut changed_weights = request.clone();
    replace_source(&mut changed_weights, &edited_weights);
    let (stale_code, stale) = run(&changed_weights);
    assert_eq!(stale_code, 2, "{stale}");
    assert_eq!(stale["status"], "refused");
    assert_eq!(
        stale["reason"],
        "conflicting_identity: probability certificate"
    );
    super::bounded::replace_source_and_rebind(&mut changed_weights, &edited_weights);
    let (code, output) = run(&changed_weights);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["rule"], "inequality-fails");
    let initial = proof(&claim(
        &draws("99"),
        "every scheduler",
        ">=",
        "0",
        "m.attempts >= 0",
    ));
    accepted(&initial, "0", "1");
    assert_eq!(document(&initial)["values"].as_array().unwrap().len(), 1);
    let stopped = proof(&claim(
        &two_step(),
        "every scheduler",
        ">=",
        "1",
        "m.attempts >= 1",
    ));
    accepted(&stopped, "1", "1");
    let missing = two_step().replace("reward cost on Msg::send_c = 2;", "");
    let missing_reward = proof(&claim(
        &missing,
        "every scheduler",
        ">=",
        "1",
        "m.delivered",
    ));
    accepted(&missing_reward, "1", "1");
}

#[trace("TC-636", "FR-201-AC-21", "FR-282-AC-16")]
#[test]
fn quantity_reward_uses_checked_exact_conversion_and_retains_unit_identity() {
    let model = format!(
        "{}\ndimension Time;\nunit ms : Time = rational(1,1);\nunit s : Time = rational(1000,1) * ms;\n",
        draws("if lost then 2 ms else 6 ms")
    );
    let request = proof(&claim(
        &model,
        "every scheduler",
        ">=",
        "0.004 s",
        "m.attempts = 1",
    ));
    accepted(&request, "4", "1");
    let doc = document(&request);
    assert_eq!(doc["objective"]["unit"][0], "declared");
    let changed = mutate(&request, |doc| doc["objective"]["unit"] = Value::Null);
    let (code, output) = run(&changed);
    assert_eq!(code, 2, "{output}");
    assert_eq!(
        output["reason"],
        "invalid_runtime_input: probability certificate objective mismatch"
    );
    let wrong_dimension =
        format!("{model}\ndimension Length;\nunit metre : Length = rational(1,1);\n");
    let mut wrong_bound = request;
    replace_source(
        &mut wrong_bound,
        &claim(
            &wrong_dimension,
            "every scheduler",
            ">=",
            "4 metre",
            "m.attempts = 1",
        ),
    );
    let (code, output) = run(&wrong_bound);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "refused");
}

#[trace("TC-636", "FR-201-AC-22", "FR-282-AC-17")]
#[test]
fn source_quantity_normalization_stops_at_its_real_s3_representation_limit() {
    let model = format!(
        "{}\ndimension Time;\nunit ms : Time = rational(1,1);\nunit s : Time = rational(2,1) * ms;\n",
        draws("if lost then 1 ms else 3 ms")
    );
    let request = proof(&claim(
        &model,
        "every scheduler",
        "<=",
        "2 s",
        "m.attempts = 1",
    ));
    accepted(&request, "2", "1");
    let mut limited = request;
    limited["limits"]["stages"]["s3.rational_bits"] = json!(2);
    let (code, output) = run(&limited);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "stopped");
    assert_eq!(output["limit"]["setting"], "s3.rational_bits");
    assert_eq!(output["limit"]["bound"], json!(2));
    assert!(output["limit"]["actual"].as_u64().unwrap() > 2);
    assert!(output.get("value").is_none());
}

#[trace("TC-636", "FR-201-AC-21", "FR-201-AC-22", "FR-282-AC-17")]
#[test]
fn reward_objective_keys_coverage_heights_and_caller_stops_are_checked() {
    let request = proof(&claim(
        &draws("if lost then 2 else 6"),
        "every scheduler",
        ">=",
        "4",
        "m.attempts = 1",
    ));
    for changed in [
        mutate(&request, |doc| {
            doc["objective"]["reward"][1] = json!("other")
        }),
        mutate(&request, |doc| {
            doc["objective"]["reward"][0] = doc["identity"]["node_id"].clone()
        }),
        mutate(&request, |doc| doc["objective"]["targets"] = json!([])),
        mutate(&request, |doc| {
            doc["objective"]["optimization"] = json!("maximum")
        }),
    ] {
        let (code, output) = run(&changed);
        assert_eq!(code, 2, "{output}");
        assert!(
            output["reason"]
                .as_str()
                .unwrap()
                .contains("objective mismatch"),
            "{output}"
        );
    }
    let altered = mutate(&request, |doc| {
        alter_keys(doc, |state| state[1] = Value::Null)
    });
    assert_ne!(run(&altered).0, 0);
    let omitted = mutate(&request, |doc| {
        doc["values"].as_array_mut().unwrap().pop();
    });
    assert_ne!(run(&omitted).0, 0);
    let rank = mutate(&request, |doc| {
        for row in doc["ranking"].as_array_mut().unwrap() {
            row["rank"] = json!(9);
        }
    });
    let (code, output) = run(&rank);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["rule"], "rank-broken");
    let missing_rank = mutate(&request, |doc| {
        let rows = doc["ranking"].as_array_mut().unwrap();
        let running = rows.iter().position(|row| row["rank"] == json!(1)).unwrap();
        rows.remove(running);
    });
    let (code, output) = run(&missing_rank);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["rule"], "malformed");
    assert_eq!(output["at"], json!({"member":"ranking"}));
    let zero = proof(&claim(
        &draws("0"),
        "every scheduler",
        ">=",
        "0",
        "m.attempts = 1",
    ));
    accepted(&zero, "0", "1");
    let wrong_zero_height = mutate(&zero, |doc| {
        for row in doc["ranking"].as_array_mut().unwrap() {
            row["rank"] = json!(0);
        }
    });
    let (code, output) = run(&wrong_zero_height);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["rule"], "rank-broken");
    for (setting, named_limit) in [
        ("bytes", "certificate_check.max_certificate_bytes"),
        ("storage_bytes", "certificate_check.max_working_bytes"),
        ("states", "exact_prob.max_states"),
        ("edges", "exact_prob.max_transitions"),
        ("scalar_bits", "exact_prob.max_rational_bits"),
    ] {
        let mut limited = request.clone();
        limited["limits"][setting] = json!(0);
        let (code, output) = run(&limited);
        assert_eq!(code, 2, "{setting}: {output}");
        assert_eq!(output["status"], "stopped");
        assert_eq!(output["limit"]["setting"], named_limit, "{output}");
        assert_eq!(output["limit"]["bound"], json!(0));
        assert!(output.get("value").is_none());
    }
    let (code, output) = run_with(&request, &["--cancel"]);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "stopped");
    assert!(
        output["reason"].as_str().unwrap().contains("Requested"),
        "{output}"
    );
    let mut arithmetic = request;
    arithmetic["limits"]["stages"]["accounting.work_units"] = json!(0);
    let (code, output) = run(&arithmetic);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "stopped");
    assert_eq!(output["limit"]["setting"], "accounting.work_units");
    assert!(output.get("value").is_none());
}

#[trace("TC-636", "FR-201-AC-20", "FR-201-AC-22", "FR-282-AC-17")]
#[test]
fn nonreaching_terminals_hidden_raw_cycles_and_negative_rewards_never_accept() {
    let model = draws("if lost then 2 else 6");
    let request = proof(&claim(
        &model,
        "every scheduler",
        ">=",
        "4",
        "m.attempts = 1",
    ));
    let mut nonreaching = request.clone();
    super::bounded::replace_source_and_rebind(
        &mut nonreaching,
        &claim(&model, "every scheduler", ">=", "4", "m.delivered"),
    );
    let (code, output) = run(&nonreaching);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "unsupported");
    let cycle = model
        .replace("pre B using v on M::Msg::send_b { false }", "pre B using v on M::Msg::send_b { self.attempts = 1 }")
        .replace("post B_done using v on M::Msg::send_b { self.attempts = 2 and self.delivered }", "post B_done using v on M::Msg::send_b { self.attempts = 1 and self.delivered = pre(self.delivered) }")
        .replace("terminal Stop using v on M when { self.attempts = 1 }", "terminal Stop using v on M when { self.attempts = 2 }");
    let mut cyclic = request.clone();
    super::bounded::replace_source_and_rebind(
        &mut cyclic,
        &claim(&cycle, "every scheduler", ">=", "4", "m.attempts = 1"),
    );
    let (code, output) = run(&cyclic);
    assert_eq!(code, 2, "{output}");
    assert_eq!(output["status"], "unsupported");
    for cost in ["-1", "1 div 0"] {
        let mut invalid = request.clone();
        replace_source(
            &mut invalid,
            &claim(&draws(cost), "every scheduler", ">=", "4", "m.attempts = 1"),
        );
        let (code, output) = run(&invalid);
        assert_eq!(code, 2, "{output}");
        assert!(output.get("value").is_none());
        if cost == "-1" {
            let failure = match super::bounded::try_compile_source_with(
                invalid["source"]["content"].as_str().unwrap(),
                DOMAIN,
            ) {
                Ok(_) => panic!("a negative reward must refuse before a checked unit exists"),
                Err(failure) => failure,
            };
            let fsl_foundation::diagnostic::StageFailure::Refused(refusal) = &failure else {
                panic!("the negative reward retains its S3 refusal: {failure:?}");
            };
            let fsl_replay::spine::CompileRefusal::Check { refusals, .. } = refusal.as_ref() else {
                panic!("the negative reward is a checking refusal: {refusal:?}");
            };
            let [fsl_semantics::check::SemanticCheckRefusal { cause, .. }] = refusals.as_slice()
            else {
                panic!("one negative-reward refusal: {refusals:?}");
            };
            let fsl_semantics::check::CheckCause::Probabilistic(cause) = cause.as_ref() else {
                panic!("one negative-reward refusal: {refusals:?}");
            };
            assert_eq!(
                cause.as_ref(),
                &fsl_semantics::check::ProbabilisticCause::NegativeReward {
                    operation: "send_a".to_owned(),
                    reward: "cost".to_owned(),
                    arguments: vec![("lost".to_owned(), "Boolean(false)".to_owned())],
                }
            );
            assert_eq!(output["status"], "refused", "{output}");
            assert_eq!(
                output["reason"],
                format!("probability certificate compilation stopped: {failure:?}")
            );
            assert_eq!(invalid["certificate"], request["certificate"]);
        }
    }
    let mut foreign_item = request;
    foreign_item["item"]["ordinal"] = json!(99);
    let (code, output) = run(&foreign_item);
    assert_eq!(code, 2, "{output}");
    assert!(output["reason"]
        .as_str()
        .unwrap()
        .contains("conflicting_identity"));
}

#[trace("TC-636", "FR-201-AC-22", "FR-282-AC-17")]
#[test]
fn cancellation_inside_qualified_reward_evaluation_stops_and_old_actions_still_work() {
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    };
    use fsl_eval::simulation::TransitionSystem;
    use fsl_replay::spine::SpineLimits;
    use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, OnceLock};
    let source = claim(
        &draws("2 * (if lost then 1 else 3)"),
        "every scheduler",
        ">=",
        "4",
        "m.attempts = 1",
    );
    let (checked, packages) = super::bounded::compile_source_with(&source, DOMAIN);
    let document = DocumentRef {
        authority: "test".to_owned(),
        identity: "s0".to_owned(),
    };
    let snapshots = [(document.clone(), SNAPSHOT.to_vec())]
        .into_iter()
        .collect();
    let limits = SpineLimits::default();
    let simulation = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(checked.package()),
        packages: &packages,
        normalization: limits.model,
        snapshots: &snapshots,
        initial: vec![document],
        universes: vec![PopulationUniverse {
            population: DeclarationKey {
                package: "test/link".to_owned(),
                node: "ix://test/link/msgs".to_owned(),
            },
            keys: vec!["m".to_owned()],
        }],
        observation: ObservationLimits::default(),
        expansion: ExpansionLimits {
            max_candidates: 100_000,
        },
        meter: fsl_replay::AccountingLimits::default().0,
        emit: limits.package.emit(),
    };
    let system = ModelSystem::new(simulation.clone()).unwrap();
    let initial = system.try_initial().expect("initial states").remove(0);
    let ordinary = system.actions(&initial).unwrap().unwrap();
    assert_eq!(ordinary.len(), 1);
    assert_eq!(ordinary[0].draws.len(), 2);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let observed = Arc::new(AtomicBool::new(false));
        let seen = Arc::clone(&observed);
        let cancel = Cancel::observing(move || {
            seen.store(true, Ordering::Relaxed);
            weak.upgrade().unwrap().get().unwrap().cancel(cause);
        });
        slot.set(cancel.clone()).unwrap();
        assert!(ModelSystem::new_with_cancel(simulation.clone(), &cancel).is_err());
        assert_eq!(cancel.tripped(), Some(cause));
        assert!(
            observed.load(Ordering::Relaxed),
            "reward admission entered its qualified expression meter"
        );
        assert_eq!(system.actions(&initial).unwrap().unwrap()[0].draws.len(), 2);
    }
}

/// FR-201-AC-6 / FR-1042-AC-19 under a workload, over the cyclic chain base:
/// the omitted retry `r` is the only successor of `s`; this expected-reward
/// lower bound does not carry a progress ranking.
#[trace("TC-3212", "TC-1197", "FR-1042-AC-19", "FR-201-AC-6")]
#[test]
fn a_subset_cyclic_reward_lower_omits_the_only_successor_of_the_initial_state() {
    let source = claim(
        &retry_value_two(),
        "Steady",
        ">=",
        "rational(1,2)",
        "m.delivered",
    );
    let exact = proof(&source);
    let base = document(&exact);
    assert_eq!(
        base["objective"]["profile"],
        "filament.probability-objective/dtmc-expected-reward/v1"
    );
    let target = base["objective"]["targets"][0].clone();
    let rows = base["ranking"].as_array().unwrap();
    let initial = rows
        .iter()
        .max_by_key(|row| row["rank"].as_u64().unwrap())
        .unwrap()["state"]
        .clone();
    let valued = |state: &serde_json::Value, numerator: &str| {
        let value = json!({"numerator": numerator, "denominator": "1"});
        json!({"state": state, "value": value})
    };
    let values: Vec<_> = base["values"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|found| {
            if found["state"] == initial {
                Some(valued(&initial, "1"))
            } else {
                (found["state"] == target).then(|| valued(&target, "0"))
            }
        })
        .collect();
    assert_eq!(values.len(), 2);
    let objective = "filament.probability-objective/value-bounds/v1";
    let lower = json!({
        "identity": base["identity"],
        "objective": {"profile": objective, "base": base["objective"]},
        "kind": "lower",
        "values": values,
    });
    let mut request = exact.clone();
    request["certificate"] = json!(serde_json::to_string(&lower).unwrap());
    request["claim_side"] = json!(true);
    accepted(&request, "1", "1");
    let (code, output) = run(&mutate(&request, |doc| {
        for row in doc["values"].as_array_mut().unwrap() {
            if row["state"] == initial {
                row["value"] = json!({"numerator": "2", "denominator": "1"});
            }
        }
    }));
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["rule"], "inequality-fails", "{output}");
    assert_eq!(output["at"], json!({"product_key": initial}), "{output}");
}

/// The claim-side lower of the cyclic retry base naming only the initial state
/// and the boundary, so the named states never reach the boundary.
fn subset_lower_request(scheduler: &str) -> Value {
    let source = claim(
        &retry_value_two(),
        scheduler,
        ">=",
        "rational(1,2)",
        "m.delivered",
    );
    let exact = proof(&source);
    let base = document(&exact);
    let target = base["objective"]["targets"][0].clone();
    let initial = base["ranking"]
        .as_array()
        .unwrap()
        .iter()
        .max_by_key(|row| row["rank"].as_u64().unwrap())
        .unwrap()["state"]
        .clone();
    let values: Vec<_> = [(&initial, "1"), (&target, "0")]
        .into_iter()
        .map(|(state, numerator)| {
            json!({"state": state, "value": {"numerator": numerator, "denominator": "1"}})
        })
        .collect();
    let lower = json!({
        "identity": base["identity"],
        "objective": {
            "profile": "filament.probability-objective/value-bounds/v1",
            "base": base["objective"]
        },
        "kind": "lower",
        "values": values,
    });
    let mut request = exact;
    request["certificate"] = json!(serde_json::to_string(&lower).unwrap());
    request["claim_side"] = json!(true);
    request
}

/// FR-1042-AC-19: a subset lower whose named states miss the boundary is
/// checked over the whole product, and the discarded named-state attempt
/// leaves no working storage charged. The limits sit above what the whole
/// product needs alone (about 0.85 and 1.04 million bytes) and below what it
/// needed together with the discarded attempt (about 1.34 and 1.62 million).
#[trace("TC-3212", "FR-1042-AC-19")]
#[test]
fn a_discarded_named_attempt_does_not_charge_the_whole_product_check() {
    for (scheduler, storage_bytes) in [("Steady", 1_000_000), ("every scheduler", 1_300_000)] {
        let mut request = subset_lower_request(scheduler);
        request["limits"]["storage_bytes"] = json!(storage_bytes);
        let (code, output) = run(&request);
        assert_eq!(code, 0, "{scheduler} at {storage_bytes} bytes: {output}");
    }
}
