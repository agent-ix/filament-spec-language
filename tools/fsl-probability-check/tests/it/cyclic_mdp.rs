// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cyclic MDP certificates checked in a fresh analyzer-free process.
use super::bounded::{alter_keys, document, mutate, request_with, request_with_accounting, run};
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const SNAPSHOT: &[u8] = include_bytes!("../fixtures/link.snapshot.json");
const CYCLIC_MDP_PRODUCER_WORK: u64 = 10_000_000;
fn domain() -> String {
    include_str!("../fixtures/reward.semantic-ir.json").replace(
        "\"typeRef\":\"ix://filament/native/Boolean\"}],\"post\"",
        "\"typeRef\":\"ix://test/link/Attempts\"}],\"post\"",
    )
}
fn source(a: &str, b: &str, op: &str, threshold: &str, target: &str) -> String {
    let post = "self.attempts - (if lost = 0 then 0 else if lost = 1 then 1 else 2) = 0 and self.delivered = (lost = 1)";
    let apost = if a == "wait" {
        "self.attempts = 0 and not self.delivered"
    } else {
        post
    };
    let bpost = if b == "attempt" {
        "self.attempts - (if lost = 0 then 1 else 2) = 0 and self.delivered = (lost = 0)"
    } else {
        post
    };
    let a = if a == "wait" { "0: 1, 1: 1, 2: 1" } else { a };
    let b = if b == "attempt" {
        "0: 8, 1: 1, 2: 1"
    } else {
        b
    };
    format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nprofile inf = \"filament.temporal.infinite-trace/v1\";\nmodel M = \"test/link\";\npre A using v on M::Msg::send_a {{ self.attempts = 0 }}\npost AD using v on M::Msg::send_a {{ {apost} }}\npre B using v on M::Msg::send_b {{ self.attempts = 0 }}\npost BD using v on M::Msg::send_b {{ {bpost} }}\npre C using v on M::Msg::send_c {{ false }}\npost CD using v on M::Msg::send_c {{ self.attempts = 0 and not self.delivered }}\nrandom Msg::send_a(lost) ~ {{ {a} }};\nrandom Msg::send_b(lost) ~ {{ {b} }};\nrandom Msg::send_c(lost) ~ {{ 0: 1, 1: 1, 2: 1 }};\nterminal Stop using v on M when {{ self.attempts = 2 and not self.delivered }};\nprobabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin {{ probability {op} {threshold} [ eventually holds({target}) ] }}\n")
}
/// A minimum reward lower checks every action at the named state, including
/// the cheaper retry action that invalidates a forged bound.
#[trace("TC-3151", "FSpec-FR-411-AC-8", "FSpec-FR-412-AC-5", "FR-201-AC-67")]
#[test]
fn a_partial_mdp_reward_lower_checks_every_enabled_action() {
    let source = source("0: 1, 1: 1", "0: 1, 1: 1", ">=", "1.5", "m.delivered")
        .replace(
            "probability >= 1.5 [ eventually holds(m.delivered) ]",
            "expected accumulate cost until holds(m.delivered) >= 1.5",
        )
        .replace(
            "probabilistic Likely",
            "reward cost on Msg::send_a = 1;\nreward cost on Msg::send_b = 2;\nreward cost on Msg::send_c = 0;\nprobabilistic Likely",
        );
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 1;
    let mut accounting = fsl_replay::AccountingLimits::default().0;
    accounting.work_units = CYCLIC_MDP_PRODUCER_WORK;
    let (requests, settlement) = super::bounded::requests_with_accounting(
        &source,
        SNAPSHOT,
        limits,
        domain().as_bytes(),
        accounting,
        false,
    );
    let fsl_analyze::analyze::Settlement::Terminal(record) = &settlement else {
        panic!("a partial reward lower settles terminal: {settlement:?}");
    };
    assert!(
        matches!(record.value(), fsl_replay::TerminalValue::Proved {
        basis: fsl_replay::ProofBasis::ValueBounds {
            lower, upper: fsl_replay::ExactBound::Infinity,
            exploration: fsl_replay::BoundsExploration::Partial, ..
        }, certification: fsl_replay::Certification::Certified,
    } if lower.value() == &filament_exact::Rational::from_integer(2_i64.into())),
        "{record:?}"
    );
    let [request] = requests.as_slice() else {
        panic!("one lower without a counterpart: {requests:?}");
    };
    let doc = document(request);
    assert_eq!(
        doc["objective"]["base"]["profile"],
        "filament.probability-objective/cyclic-mdp-expected-reward/v1"
    );
    assert!(doc.get("ranking").is_none(), "{doc}");
    assert_eq!(doc["values"].as_array().unwrap().len(), 1, "{doc}");
    let mut named_target = mutate(request, |doc| {
        let target = doc["objective"]["base"]["targets"]
            .as_array()
            .expect("the source target set")
            .first()
            .expect("the reached target key")
            .clone();
        doc["values"].as_array_mut().unwrap().push(json!({
            "state": target, "value": {"numerator":"0", "denominator":"1"}
        }));
    });
    named_target["limits"]["states"] = json!(2);
    let (code, output) = run(&named_target);
    assert_eq!(
        code, 0,
        "the explicit target row is a valid lower: {output}"
    );
    named_target["limits"]["states"] = json!(1);
    let (code, output) = run(&named_target);
    assert_eq!(code, 2, "two named rows exceed the state ceiling: {output}");
    assert_eq!(
        output["limit"]["setting"], "exact_prob.max_states",
        "{output}"
    );
    let initial = doc["values"][0]["state"].clone();
    for states in [1, 100] {
        let mut request = request.clone();
        request["limits"]["states"] = json!(states);
        let (code, output) = run(&request);
        assert_eq!(
            code, 0,
            "the minimum reward lower checks at {states}: {output}"
        );
        let forged = mutate(&request, |doc| {
            doc["values"][0]["value"] = json!({"numerator":"3", "denominator":"1"})
        });
        let (code, output) = run(&forged);
        assert_eq!(
            code, 1,
            "the cheaper action rejects the forged lower: {output}"
        );
        assert_eq!(output["rule"], "inequality-fails", "{output}");
        assert_eq!(output["at"]["product_key"], initial, "{output}");
    }
}

fn proof(source: &str) -> Value {
    let (request, settlement) = request_with(
        source,
        SNAPSHOT,
        ExactProbLimits::default(),
        domain().as_bytes(),
    );
    request.unwrap_or_else(|| panic!("expected MDP proof: {settlement:?}\n{source}"))
}
fn proof_with_producer_allowance(source: &str) -> Value {
    let mut accounting = fsl_replay::AccountingLimits::default().0;
    accounting.work_units = CYCLIC_MDP_PRODUCER_WORK;
    let (request, settlement) = request_with_accounting(
        source,
        SNAPSHOT,
        ExactProbLimits::default(),
        domain().as_bytes(),
        accounting,
        false,
    );
    request
        .unwrap_or_else(|| panic!("cyclic MDP source emits its document: {settlement:?}\n{source}"))
}
fn replace_source(request: &mut Value, source: &str) {
    super::bounded::replace_source_and_rebind(request, source);
}
fn initial(row: &Value) -> bool {
    row["value"]["denominator"] != "1"
}

/// Both enabled retry actions have eventual value one half. A stopped
/// exploration can prove its minimum lower without completing the graph.
#[trace("TC-3151", "FSpec-FR-411-AC-8", "FSpec-FR-412-AC-5", "FR-201-AC-67")]
#[test]
fn a_partial_mdp_lower_checks_every_enabled_action() {
    let source = source(
        "0: 1, 1: 1, 2: 1",
        "0: 1, 1: 1, 2: 1",
        ">=",
        "rational(2,5)",
        "m.delivered",
    );
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 2;
    let (requests, settlement) =
        super::bounded::requests_with_mode(&source, SNAPSHOT, limits, domain().as_bytes(), false);
    let fsl_analyze::analyze::Settlement::Terminal(record) = &settlement else {
        panic!("a partial MDP proof settles terminal: {settlement:?}");
    };
    assert!(
        matches!(
            record.value(),
            fsl_replay::TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::ValueBounds {
                    exploration: fsl_replay::BoundsExploration::Partial,
                    ..
                },
                certification: fsl_replay::Certification::Certified,
            }
        ),
        "the partial MDP lower proves without an exact value: {record:?}"
    );
    let [request] = requests.as_slice() else {
        panic!("one partial MDP lower and no counterpart: {requests:?}");
    };
    let mut too_small = request.clone();
    too_small["limits"]["states"] = json!(1);
    let (code, output) = run(&too_small);
    assert_eq!(code, 2, "two named rows exceed the state ceiling: {output}");
    assert_eq!(
        output["limit"]["setting"], "exact_prob.max_states",
        "{output}"
    );
    let doc = document(request);
    assert_eq!(doc["kind"], "lower");
    assert_eq!(
        doc["objective"]["base"]["profile"],
        "filament.probability-objective/cyclic-mdp-eventual/v1"
    );
    let initial = doc["values"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| initial(row))
        .expect("the initial value is one half")["state"]
        .clone();
    for states in [2, 100] {
        let mut request = request.clone();
        request["limits"]["states"] = json!(states);
        let (code, output) = run(&request);
        assert_eq!(code, 0, "all actions admit the lower at {states}: {output}");
        let forged = mutate(&request, |doc| {
            let row = doc["values"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|row| row["state"] == initial)
                .unwrap();
            row["value"] = json!({"numerator":"3", "denominator":"4"});
        });
        let (code, output) = run(&forged);
        assert_eq!(code, 1, "false MDP lower rejects at {states}: {output}");
        assert_eq!(output["rule"], "inequality-fails", "{output}");
        assert_eq!(output["at"]["product_key"], initial, "{output}");
    }
}
#[trace("TC-1404", "FR-201-AC-39", "FR-201-AC-40", "FR-201-AC-41")]
#[test]
fn separate_retry_actions_roundtrip_both_extrema_and_interior_threshold_misses() {
    for (op, n, d, threshold, miss) in [
        (">=", "2", "5", "rational(2,5)", "rational(1,2)"),
        ("<=", "4", "5", "rational(4,5)", "rational(3,4)"),
    ] {
        let src = source(
            "0: 5, 1: 2, 2: 3",
            "0: 5, 1: 4, 2: 1",
            op,
            threshold,
            "m.delivered",
        );
        let request = proof(&src);
        let doc = document(&request);
        assert_eq!(
            doc["objective"]["profile"],
            "filament.probability-objective/cyclic-mdp-eventual/v1"
        );
        let (code, out) = run(&request);
        assert_eq!(code, 0, "{out}");
        assert_eq!(out["value"], json!({"numerator":n,"denominator":d}));
        let mut changed = request.clone();
        replace_source(
            &mut changed,
            &source(
                "0: 5, 1: 2, 2: 3",
                "0: 5, 1: 4, 2: 1",
                op,
                miss,
                "m.delivered",
            ),
        );
        let (code, out) = run(&changed);
        assert_eq!(code, 1, "{out}");
        assert_eq!(out["rule"], "threshold-missed");
        let opposite = mutate(&request, |d| {
            d["objective"]["optimization"] = json!(if op == ">=" { "maximum" } else { "minimum" })
        });
        assert_ne!(run(&opposite).0, 0);
        let bad = mutate(&request, |d| {
            let row = d["values"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|r| initial(r))
                .unwrap();
            row["value"] = json!({"numerator":"1","denominator":"2"});
        });
        assert_eq!(run(&bad).1["rule"], "inequality-fails");
    }
}
#[trace("TC-1404", "FR-201-AC-40", "FR-201-AC-41")]
#[test]
fn bellman_fixed_points_require_universal_min_and_tight_max_progress() {
    // A is pure wait. For MIN, all positive fixed points falsely pass Bellman.
    // For MAX, .9 has only a nonprogressing tight action: wait.
    for (op, b, truth, wrong) in [
        (">=", "attempt", "0", ("1", "2")),
        ("<=", "attempt", "4", ("9", "10")),
    ] {
        // Start from the valid MAX .8 evidence over the same source graph.
        let base = proof(&source("wait", b, "<=", "rational(9,10)", "m.delivered"));
        let initial_key = document(&base)["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| initial(r))
            .map(|r| r["state"].clone());
        let initial_key = initial_key.unwrap_or_else(|| {
            let doc = document(&base);
            doc["ranking"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["rank"] != 0)
                .unwrap()["state"]
                .clone()
        });
        let mut forged = mutate(&base, |d| {
            d["objective"]["optimization"] = json!(if op == ">=" { "minimum" } else { "maximum" });
            for r in d["values"].as_array_mut().unwrap() {
                if r["state"] == initial_key {
                    r["value"] = json!({"numerator":wrong.0,"denominator":wrong.1});
                }
            }
        });
        replace_source(
            &mut forged,
            &source(
                "wait",
                b,
                op,
                if op == ">=" {
                    "rational(1,4)"
                } else {
                    "rational(19,20)"
                },
                "m.delivered",
            ),
        );
        let (code, out) = run(&forged);
        assert_eq!(code, 1, "{truth}: {out}");
        assert_eq!(out["rule"], "rank-broken", "{out}");
    }
}

#[trace("TC-1404", "FR-201-AC-39", "FR-201-AC-41")]
#[test]
fn strict_rows_boundaries_and_quantitative_source_scope_are_closed() {
    let src = source(
        "0: 5, 1: 2, 2: 3",
        "0: 5, 1: 4, 2: 1",
        ">=",
        "rational(1,3)",
        "m.delivered",
    );
    let request = proof(&src);
    for malformed in [
        mutate(&request, |d| {
            d.as_object_mut().unwrap().remove("ranking");
        }),
        mutate(&request, |d| {
            d["ranking"][0]["extra"] = json!(0);
        }),
        mutate(&request, |d| {
            d["values"][0]["value"]["extra"] = json!(0);
        }),
        mutate(&request, |d| {
            let row = d["ranking"][0].clone();
            d["ranking"].as_array_mut().unwrap().push(row);
        }),
        mutate(&request, |d| {
            d["values"][0]["value"] = json!({"numerator":"-1","denominator":"1"});
        }),
    ] {
        assert_ne!(run(&malformed).0, 0);
    }
    let foreign_binding = mutate(&request, |d| alter_keys(d, |full| full[1] = Value::Null));
    assert_ne!(run(&foreign_binding).0, 0);
    let boundary = mutate(&request, |d| {
        let target = d["objective"]["targets"][0].clone();
        for row in d["ranking"].as_array_mut().unwrap() {
            if row["state"] == target {
                row["rank"] = json!(1);
            }
        }
    });
    assert_eq!(run(&boundary).1["rule"], "rank-broken");
    for (threshold, form) in [
        ("0", fsl_semantics::check::QualitativeForm::Possible),
        ("1", fsl_semantics::check::QualitativeForm::Always),
    ] {
        let outside_source = source(
            "0: 5, 1: 2, 2: 3",
            "0: 5, 1: 4, 2: 1",
            ">=",
            threshold,
            "m.delivered",
        );
        let failure =
            match super::bounded::try_compile_source_with(&outside_source, domain().as_bytes()) {
                Ok(_) => panic!("threshold {threshold} must refuse before a checked unit exists"),
                Err(failure) => failure,
            };
        let fsl_foundation::diagnostic::StageFailure::Refused(refusal) = &failure else {
            panic!("threshold {threshold} retains its S3 refusal: {failure:?}");
        };
        let fsl_replay::spine::CompileRefusal::Check { refusals, .. } = refusal.as_ref() else {
            panic!("threshold {threshold} is a checking refusal: {refusal:?}");
        };
        let [fsl_semantics::check::SemanticCheckRefusal { cause, .. }] = refusals.as_slice() else {
            panic!("one refusal for threshold {threshold}: {refusals:?}");
        };
        let fsl_semantics::check::CheckCause::Probabilistic(cause) = cause.as_ref() else {
            panic!("one refusal for threshold {threshold}: {refusals:?}");
        };
        let fsl_semantics::check::ProbabilisticCause::QualitativeThreshold {
            claim,
            qualitative_form,
            ..
        } = cause.as_ref()
        else {
            panic!("threshold {threshold} is a qualitative-threshold refusal: {cause:?}");
        };
        assert_eq!(claim, "Likely");
        assert_eq!(*qualitative_form, Some(form));
        let mut outside = request.clone();
        outside["source"]["content"] = json!(outside_source);
        outside["byte_provision"][0][2] = json!(outside_source.as_bytes());
        assert_ne!(run(&outside).0, 0);
    }
}

#[trace("TC-1404", "FR-201-AC-39", "FR-201-AC-40", "FR-201-AC-41")]
#[test]
fn cyclic_pair_accepts_equal_positive_ranks_with_only_zero_lower_successor() {
    for (op, threshold, s, t) in [
        (">=", "rational(2,5)", ("2", "5"), ("4", "5")),
        ("<=", "rational(2,3)", ("2", "3"), ("8", "9")),
    ] {
        let src = source("0: 2, 1: 1, 2: 1","0: 6, 1: 1, 2: 1",op,threshold,"m.delivered")
            .replace("self.attempts - (if lost = 0 then 0 else if lost = 1 then 1 else 2) = 0 and self.delivered = (lost = 1)",
                "self.attempts - (if lost = 0 then 1 else 2) = 0 and not self.delivered")
            .replace("pre C using v on M::Msg::send_c { false }","pre C using v on M::Msg::send_c { self.attempts = 1 }")
            .replace("post CD using v on M::Msg::send_c { self.attempts = 0 and not self.delivered }",
                "post CD using v on M::Msg::send_c { self.attempts = 0 and self.delivered = (lost = 0) }")
            .replace("random Msg::send_c(lost) ~ { 0: 1, 1: 1, 2: 1 }","random Msg::send_c(lost) ~ { 0: 4, 1: 1, 2: 1 }");
        let request = proof_with_producer_allowance(&src);
        let doc = document(&request);
        let offered: Vec<_> = doc["values"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r["value"].clone())
            .collect();
        assert!(offered.contains(&json!({"numerator":s.0,"denominator":s.1})));
        assert!(offered.contains(&json!({"numerator":t.0,"denominator":t.1})));
        let offered = mutate(&request, |d| {
            let positive: Vec<_> = d["values"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|r| r["value"]["denominator"] != "1")
                .map(|r| r["state"].clone())
                .collect();
            for row in d["ranking"].as_array_mut().unwrap() {
                if positive.contains(&row["state"]) {
                    row["rank"] = json!(1);
                }
            }
        });
        let (code, out) = run(&offered);
        assert_eq!(code, 0, "{out}");
    }
}
