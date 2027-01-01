// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-3152: finite-horizon products, independent payoff/rank checking and limits.
use super::*;
use crate::route::TestRoot;
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine as _};
use fsl_analyze::analyze::claim_identity;
use fsl_replay::ExactProbabilityCertificate;
use serde_json::{json, Value};

fn retry(claims: &str) -> prob_world::Model {
    prob_world::Model {
        package:"test/retry",object:"Msg",population:"msgs",key:"m",
        integers:vec![("Lost",0,1)],
        fields:vec![("delivered",prob_world::BOOLEAN.into())],
        operations:["fast","slow"].into_iter().map(|name| prob_world::Operation { name,parameters:vec![("lost","ix://test/retry/Lost".into())],modifies:vec!["delivered"],deletes:false }).collect(),
        body:format!("pre Fast using v on M::Msg::fast {{ not self.delivered }}\npost FastDone using v on M::Msg::fast {{ self.delivered = (lost = 1) }}\npre Slow using v on M::Msg::slow {{ not self.delivered }}\npost SlowDone using v on M::Msg::slow {{ self.delivered = (lost = 1) }}\nrandom Msg::fast(lost) ~ {{ 0:1,1:1 }};\nrandom Msg::slow(lost) ~ {{ 0:3,1:1 }};\nworkload Steady on M {{ weight Msg::fast=1; weight Msg::slow=0; }}\nterminal Done using v on M when {{ self.delivered }};\n{claims}"),
        initial:json!({"delivered":{"boolean":false}}),
    }
}
fn claim(name: &str, scheduler: &str, body: &str) -> String {
    format!("probabilistic {name} using ev on M over (m:M::Msg) under {scheduler} on origin {{ {body} }}\n")
}
fn steps() -> &'static str {
    "steps from holds(true) until holds(m.delivered) within 4"
}

fn strict_zero_choice(losing_weight: u32) -> prob_world::Model {
    let operation = |name, parameters| prob_world::Operation {
        name,
        parameters,
        modifies: vec!["phase"],
        deletes: false,
    };
    prob_world::Model {
        package: "test/quantile-choice",
        object: "Msg",
        population: "msgs",
        key: "m",
        integers: vec![("Phase", 0, 2)],
        fields: vec![("phase", "ix://test/quantile-choice/Phase".into())],
        operations: vec![
            operation("a_skip", Vec::new()),
            operation("z_go", Vec::new()),
            operation("finish", vec![("won", prob_world::BOOLEAN.into())]),
        ],
        body: format!(
            "pre Skip using v on M::Msg::a_skip {{ self.phase = 0 }}\n\
             post Skipped using v on M::Msg::a_skip {{ self.phase = 0 }}\n\
             pre Go using v on M::Msg::z_go {{ self.phase = 0 }}\n\
             post Gone using v on M::Msg::z_go {{ self.phase = 1 }}\n\
             pre Finish using v on M::Msg::finish {{ self.phase = 1 }}\n\
             post Finished using v on M::Msg::finish {{ (won and self.phase = 2) or (not won and self.phase = 1) }}\n\
             random Msg::finish(won) ~ {{ true:1, false:{losing_weight} }};\n\
             reward cost on Msg::a_skip = 0;\n\
             reward cost on Msg::z_go = 0;\n\
             reward cost on Msg::finish = 2;\n{}{}",
            claim(
                "Steps",
                "every scheduler",
                "quantile 0.5 of (steps from holds(m.phase = 1) until holds(m.phase = 2) within 2) >= 2",
            ),
            claim(
                "Reward",
                "every scheduler",
                "quantile 0.5 of (accumulate cost from holds(m.phase = 1) until holds(m.phase = 2) within 2) >= 3",
            ),
        ),
        initial: json!({"phase": {"integer": "0"}}),
    }
}

#[trace("FR-201-AC-5", "FR-203-AC-42", "FR-1043-AC-3")]
#[test]
fn ordinary_strict_zero_quantiles_inspect_all_tight_actions() {
    for (losing_weight, activates_tightly) in [(3, false), (1, true)] {
        let world = World::new(&strict_zero_choice(losing_weight));
        for claim in ["Steps", "Reward"] {
            let mut request = world.request(claim, ModelCheckLimits::default());
            request.limits.document.bytes = 1;
            let ordinary = settle_request_with_evidence(request, EvidenceMode::Off);
            let checked = settle(&world, claim, ModelCheckLimits::default());
            let ordinary = ordinary.terminal().expect("the ordinary quantile settles");
            assert!(ordinary.exact_certificate_document().is_none());
            if activates_tightly {
                assert!(
                    matches!(ordinary.value().native_value(), TerminalValue::Refuted),
                    "the activating action ties with skip: {claim}: {ordinary:?}"
                );
                assert!(matches!(
                    checked.terminal().unwrap().value().native_value(),
                    TerminalValue::Refuted
                ));
                let witness = checked.probabilistic_counterexample.as_ref().unwrap();
                assert_eq!(witness.mass(), Some(&ratio(1, 2)));
            } else {
                let TerminalValue::Proved {
                    basis: basis @ ProofBasis::ExactValue { value, .. },
                    certification: Certification::Uncertified,
                } = ordinary.value().native_value()
                else {
                    panic!("only inactive choices are tight: {claim}: {ordinary:?}");
                };
                let checked = checked.terminal().unwrap();
                let TerminalValue::Proved {
                    basis: checked_basis,
                    certification: Certification::Certified,
                } = checked.value().native_value()
                else {
                    panic!("the independent checker must accept {claim}: {checked:?}");
                };
                assert_eq!(value.value(), &ratio(0, 1));
                assert_eq!(basis, checked_basis);
                assert!(checked.exact_certificate_document().is_some());
            }
        }
    }
}

fn proof(world: &World, name: &str, expected: Rational) -> Value {
    let record = settle(world, name, ModelCheckLimits::default());
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("expected proof: {:?}", record.settlement));
    assert!(
        matches!(terminal.value(), TerminalValue::Proved { .. }),
        "{:?}",
        terminal.value()
    );
    assert_eq!(record.exact_probabilistic.as_ref().unwrap().value, expected);
    serde_json::from_slice(
        terminal
            .exact_certificate_document()
            .expect("a checked document"),
    )
    .unwrap()
}
fn check(
    world: &World,
    name: &str,
    document: &Value,
) -> Result<ExactProbabilityCertificateCheck, fsl_replay::ProbabilityDocumentError> {
    let subject = world.checker();
    let item = claim_identity(world.claim(name)).unwrap();
    subject.check_document(
        world.package.checked().probabilistic_model().claims(),
        &item,
        &serde_json::to_vec(document).unwrap(),
        document_limits(),
        &Cancel::new(),
    )
}
/// The producer's objective for `payoff`, for a hand-assembled document.
fn objective(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    payoff: fsl_replay::MeasurePayoffKind,
) -> fsl_replay::MeasureObjective {
    let limits = document_limits();
    let cancel = Cancel::new();
    fsl_analyze::analyze::measure_objective(
        system,
        claim,
        payoff,
        limits,
        &cancel,
        &crate::prob_world::item_exec(&fsl_analyze::exact_probabilistic::ExactProbLimits::default()),
        &mut 0,
    )
    .unwrap()
    .objective
}
fn key(row: &Value) -> Value {
    serde_json::from_slice(
        &URL_SAFE_NO_PAD
            .decode(row["state"].as_str().unwrap())
            .unwrap(),
    )
    .unwrap()
}
fn refuted(world: &World, name: &str) {
    let record = settle(world, name, ModelCheckLimits::default());
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("expected refutation: {:?}", record.settlement));
    assert!(
        matches!(terminal.value().native_value(), TerminalValue::Refuted),
        "{:?}",
        terminal.value()
    );
    assert!(record.probabilistic_counterexample.is_some());
}

#[trace("FR-203-AC-12", "FR-203-AC-42", "FR-1043-AC-1", "FR-1043-AC-4")]
#[test]
fn ordinary_workload_quantile_misses_keep_activation_conditioning() {
    let step_measure = "steps from holds(m.phase = 1) until holds(m.phase = 2) within 2";
    let claims = claim(
        "Holds",
        "Steady",
        &format!("quantile 0.4 of ({step_measure}) <= 1"),
    ) + &claim(
        "Closed",
        "Steady",
        &format!("quantile 0.6 of ({step_measure}) <= 1"),
    ) + &claim(
        "Strict",
        "Steady",
        "quantile 0.5 of (accumulate cost from holds(m.phase = 1) until holds(m.phase = 2) within 2) >= 3",
    );
    let operation = |name| prob_world::Operation {
        name,
        parameters: vec![("won", prob_world::BOOLEAN.into())],
        modifies: vec!["phase"],
        deletes: false,
    };
    let model = prob_world::Model {
        package: "test/workload-activation",
        object: "Msg",
        population: "msgs",
        key: "m",
        integers: vec![("Phase", 0, 3)],
        fields: vec![("phase", "ix://test/workload-activation/Phase".into())],
        operations: vec![operation("enter"), operation("finish")],
        body: format!(
            "pre Enter using v on M::Msg::enter {{ self.phase = 0 }}\n\
             post Entered using v on M::Msg::enter {{ (won and self.phase = 1) or (not won and self.phase = 3) }}\n\
             pre Finish using v on M::Msg::finish {{ self.phase = 1 }}\n\
             post Finished using v on M::Msg::finish {{ (won and self.phase = 2) or (not won and self.phase = 3) }}\n\
             random Msg::enter(won) ~ {{ true:1, false:1 }};\n\
             random Msg::finish(won) ~ {{ true:1, false:1 }};\n\
             reward cost on Msg::enter = 0;\n\
             reward cost on Msg::finish = 2;\n\
             workload Steady on M {{ weight Msg::enter = 1; weight Msg::finish = 1; }}\n\
             terminal Stop using v on M when {{ self.phase >= 2 }};\n{claims}"
        ),
        initial: json!({"phase": {"integer": "0"}}),
    };
    let world = World::new(&model);
    let document = proof(&world, "Holds", ratio(1, 2));
    for (part, denominator) in [("numerator", "4"), ("denominator", "2")] {
        let part = &document["conditional"][part];
        let initial = part["ranking"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["rank"] == 2)
            .unwrap();
        let value = part["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["state"] == initial["state"])
            .unwrap();
        assert_eq!(
            value["value"],
            json!({"numerator": "1", "denominator": denominator})
        );
    }

    for claim in ["Closed", "Strict"] {
        let checked = settle(&world, claim, ModelCheckLimits::default());
        assert!(matches!(
            checked.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ));
        let witness = checked.probabilistic_counterexample.as_ref().unwrap();
        assert_eq!(witness.mass(), Some(&ratio(3, 4)));
        assert_eq!(witness.evidence().paths.len(), 2);

        let mut request = world.request(claim, ModelCheckLimits::default());
        request.limits.document.bytes = 1;
        let ordinary = settle_request_with_evidence(request, EvidenceMode::Off);
        let terminal = ordinary.terminal().expect("the ordinary ratio miss settles");
        assert!(
            matches!(terminal.value().native_value(), TerminalValue::Refuted),
            "{claim}: {terminal:?}"
        );
        assert!(terminal.exact_certificate_document().is_none());
    }

    let inactive = World::with_initials(&model, &[json!({"phase": {"integer": "3"}})]);
    let mut request = inactive.request("Strict", ModelCheckLimits::default());
    request.limits.document.bytes = 1;
    let record = settle_request_with_evidence(request, EvidenceMode::Off);
    assert!(
        matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            }
        ),
        "the inactive start settles vacuously: {record:?}"
    );
}

#[trace("TC-3152", "FR-1043-AC-1")]
#[trace("FSpec-TC-364", "FSpec-FR-413-AC-9")]
#[test]
fn workload_quantile_has_independently_checked_numerator_denominator_and_ranks() {
    let world = World::new(&retry(
        &(claim(
            "Q",
            "Steady",
            &format!("quantile 0.5 of ({}) <= 2", steps()),
        ) + &claim(
            "No",
            "Steady",
            &format!("quantile 0.8 of ({}) <= 2", steps()),
        )),
    ));
    let doc = proof(&world, "Q", ratio(3, 4));
    assert_eq!(doc["kind"], "conditional");
    assert_eq!(doc["conditional"]["mode"], "ratio");
    let numerator = &doc["conditional"]["numerator"];
    let denominator = &doc["conditional"]["denominator"];
    assert_eq!(numerator["objective"]["payoff"], "satisfied");
    assert_eq!(denominator["objective"]["payoff"], "activated");
    for (remaining, amount, value) in [
        (4, "0", ratio(3, 4)),
        (3, "1", ratio(1, 2)),
        (2, "2", ratio(0, 1)),
    ] {
        let row = numerator["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| {
                let key = key(row);
                key[5][1] == json!(remaining.to_string())
                    && key[5][2] == "active"
                    && key[6][2] == amount
            })
            .expect("an active amount row");
        assert_eq!(
            row["value"],
            json!({"numerator":value.numerator().fixture_to_string(),"denominator":value.denominator().fixture_to_string()})
        );
        assert!(denominator["values"]
            .as_array()
            .unwrap()
            .iter()
            .any(|other| other["state"] == row["state"]
                && other["value"] == json!({"numerator":"1","denominator":"1"})));
    }
    let above = numerator["values"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| {
            let state = key(row);
            state[5] == json!(["measure", "1", "active"]) && state[6][2] == json!(["above-bound"])
        })
        .expect("the above-bound amount is a distinct active row");
    assert_eq!(above["value"], json!({"numerator":"0","denominator":"1"}));
    assert!(numerator["ranking"]
        .as_array()
        .unwrap()
        .iter()
        .any(|row| row["state"] == above["state"] && row["rank"] == 1));
    assert!(
        numerator["values"].as_array().unwrap().iter().any(|row| {
            let state = key(row);
            state[5][2] == "censored"
                && state[6][2] == json!(["censored"])
                && row["value"] == json!({"numerator":"0","denominator":"1"})
        }),
        "horizon censoring must remain distinct from saturation"
    );
    let accepted = check(&world, "Q", &doc);
    assert!(
        matches!(accepted, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{accepted:?}"
    );
    let mut altered = doc.clone();
    let ranks = altered["conditional"]["numerator"]["ranking"]
        .as_array_mut()
        .unwrap();
    let row = ranks.iter_mut().find(|row| row["rank"] == 3).unwrap();
    row["rank"] = json!(4);
    let checked = check(&world, "Q", &altered).unwrap();
    assert!(
        matches!(
            checked,
            ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::RankBroken,
                at: ProbabilityCertificateLocus::ProductPart {
                    part: fsl_replay::ProbabilityCertificatePart::Numerator,
                    ..
                }
            })
        ),
        "{checked:?}"
    );
    let counterexample = settle(&world, "No", ModelCheckLimits::default())
        .probabilistic_counterexample
        .expect("the quantile refutation carries replayed path evidence");
    assert_eq!(
        counterexample.mass().expect("replayed path-set mass"),
        &ratio(1, 4)
    );
    assert!(!counterexample.evidence().paths.is_empty());
    // FSpec FR-413 "Claim bound": a quantile keeps the claim's comparison,
    // its measure bound as `threshold` and its level apart.
    assert_eq!(
        counterexample.wire.as_ref().expect("a wire")["bound"],
        json!({"type": "quantile", "comparison": "less-or-equal",
            "threshold": {"numerator": "2", "denominator": "1"},
            "level": {"numerator": "4", "denominator": "5"}})
    );
}

#[trace("TC-3152", "FR-1043-AC-2", "FR-1043-AC-3")]
#[test]
fn every_scheduler_checks_shifted_extrema_and_the_strict_zero_edge() {
    let claims = claim(
        "Min",
        "every scheduler",
        &format!("quantile 0.4 of ({}) <= 2", steps()),
    ) + &claim(
        "MinNo",
        "every scheduler",
        &format!("quantile 0.5 of ({}) <= 2", steps()),
    ) + &claim(
        "Max",
        "every scheduler",
        &format!("quantile 0.6 of ({}) >= 2", steps()),
    ) + &claim(
        "MaxNo",
        "every scheduler",
        &format!("quantile 0.5 of ({}) >= 2", steps()),
    );
    let world = World::new(&retry(&claims));
    let doc = proof(&world, "Min", ratio(3, 80));
    assert_eq!(doc["objective"]["payoff"], "shifted");
    assert_eq!(doc["objective"]["optimization"], "minimum");
    for (remaining, amount, expected) in [
        (3, json!("1"), ratio(-3, 20)),
        (2, json!("2"), ratio(-2, 5)),
        (1, json!(["above-bound"]), ratio(-2, 5)),
    ] {
        let row = doc["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| {
                let state = key(row);
                state[5][1] == json!(remaining.to_string())
                    && state[5][2] == "active"
                    && state[6][2] == amount
            })
            .unwrap();
        assert_eq!(
            row["value"],
            json!({"numerator":expected.numerator().fixture_to_string(),"denominator":expected.denominator().fixture_to_string()})
        );
    }
    let maximum = proof(&world, "Max", ratio(-1, 10));
    for row in maximum["values"].as_array().unwrap() {
        let state = key(row);
        if state[5][2] == "active" && state[6][2] != "0" {
            assert_eq!(row["value"], json!({"numerator":"-3","denominator":"5"}));
        }
    }
    refuted(&world, "MinNo");
    refuted(&world, "MaxNo");
    let mut altered = doc.clone();
    let initial = altered["ranking"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["rank"] == 4)
        .unwrap()["state"]
        .clone();
    altered["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == initial)
        .unwrap()["value"] = json!({"numerator":"9","denominator":"40"});
    let checked = check(&world, "Min", &altered).unwrap();
    assert!(
        matches!(
            checked,
            ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                ..
            })
        ),
        "{checked:?}"
    );
}

#[trace("TC-3152", "FR-1043-AC-5")]
#[test]
fn comparison_event_and_fraction_mean_use_distinct_exact_payoffs() {
    let world = World::new(&retry(
        &(claim(
            "Event",
            "Steady",
            &format!("probability >= 0.7 [{} <= 2]", steps()),
        ) + &claim(
            "Mean",
            "Steady",
            "mean of (fraction holds(m.delivered) over [0,2]) >= rational(2,5)",
        )),
    ));
    let event = proof(&world, "Event", ratio(3, 4));
    assert_eq!(event["objective"]["payoff"], "event");
    let mean = proof(&world, "Mean", ratio(5, 12));
    assert_eq!(mean["objective"]["payoff"], "fraction");
    let checked = check(&world, "Mean", &mean);
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{checked:?}"
    );
}

#[trace("FR-203-AC-42", "FR-1043-AC-2", "FR-1043-AC-3")]
#[test]
fn ordinary_finite_measure_misses_refute_without_certificate_bytes() {
    let mut model = retry(
        &(claim(
            "LowerEvent",
            "every scheduler",
            &format!("probability >= 0.4 [{} <= 1]", steps()),
        ) + &claim(
            "UpperEvent",
            "Steady",
            "probability <= 0.4 [accumulate cost from holds(true) until holds(m.delivered) within 4 <= 2]",
        ) + &claim(
            "ClosedQuantile",
            "every scheduler",
            &format!("quantile 0.5 of ({}) <= 2", steps()),
        ) + &claim(
            "StrictQuantile",
            "every scheduler",
            &format!("quantile 0.4 of ({}) >= 2", steps()),
        )),
    );
    model.body.push_str("\nreward cost on Msg::fast = 2;\nreward cost on Msg::slow = 2;\n");
    let world = World::new(&model);
    let ordinary_request = |claim| {
        let mut request = world.request(claim, ModelCheckLimits::default());
        request.limits.document.bytes = 1;
        request
    };
    for claim in ["LowerEvent", "UpperEvent", "ClosedQuantile", "StrictQuantile"] {
        refuted(&world, claim);
        let record = settle_request_with_evidence(ordinary_request(claim), EvidenceMode::Off);
        let terminal = record.terminal().expect("an exact measure miss settles");
        assert!(
            matches!(terminal.value().native_value(), TerminalValue::Refuted),
            "ordinary measure miss {claim}: {terminal:?}"
        );
        assert!(terminal.exact_certificate_document().is_none());
    }

    let mut limited = ordinary_request("UpperEvent");
    limited.limits.max_witness_paths = 0;
    let record = settle_request_with_evidence(limited, EvidenceMode::Off);
    assert!(
        matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::ExactProbMaxWitnessPaths.setting())
                    && stop.bound == Some(0)
        ),
        "an unfunded ordinary measure witness: {record:?}"
    );
}

#[trace("FR-1042-AC-31", "FR-1043-AC-5", "FR-203-AC-24")]
#[test]
fn ordinary_measure_bounds_retain_the_checked_enclosures_without_document_bytes() {
    let world = World::new(&retry(
        &(claim(
            "Mean",
            "Steady",
            "mean of (fraction holds(m.delivered) over [0,2]) >= rational(2,5)",
        ) + &claim(
            "Closed",
            "every scheduler",
            "quantile rational(1,3) of (steps from holds(true) until holds(m.delivered) within 4) <= 2",
        ) + &claim(
            "Strict",
            "every scheduler",
            "quantile rational(2,3) of (steps from holds(true) until holds(m.delivered) within 4) >= 2",
        )),
    ));
    for (name, max_rational_bits) in [("Mean", 3), ("Closed", 3), ("Strict", 2)] {
        let request = || {
            let mut request = world.request(name, ModelCheckLimits::default());
            request.limits.max_rational_bits = max_rational_bits;
            request
        };
        let mut ordinary = request();
        ordinary.limits.document.bytes = 1;
        let ordinary = settle_request_with_evidence(ordinary, EvidenceMode::Off);
        let checked = settle_request_with_evidence(request(), EvidenceMode::Checked);
        let terminal = ordinary.terminal().expect("the ordinary measure settles");
        let TerminalValue::Proved {
            basis: basis @ ProofBasis::ValueBounds { .. },
            certification: Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary measure {name}: {terminal:?}");
        };
        let checked = checked.terminal().expect("the checked measure settles");
        let TerminalValue::Proved {
            basis: checked_basis,
            certification: Certification::Certified,
        } = checked.value().native_value()
        else {
            panic!("checked measure {name}: {checked:?}");
        };
        assert_eq!(basis, checked_basis, "{name}");
        assert!(terminal.exact_certificate_document().is_none());
    }
}

#[trace("TC-3152", "FR-1043-AC-7")]
#[test]
fn changed_objectives_full_keys_and_shifted_range_never_alias() {
    let world = World::new(&retry(&claim(
        "Q",
        "every scheduler",
        &format!("quantile 0.4 of ({}) <= 2", steps()),
    )));
    let doc = proof(&world, "Q", ratio(3, 80));
    for (member, value) in [
        ("window", json!(5)),
        ("threshold", json!({"numerator":"3","denominator":"1"})),
        ("comparison", json!("lt")),
        ("reward", json!([{}, "duration"])),
        ("unit", json!(["declared", {}])),
        ("level", json!({"numerator":"1","denominator":"2"})),
    ] {
        let mut altered = doc.clone();
        altered["objective"]["measure"][member] = value;
        let actual = check(&world, "Q", &altered);
        assert!(
            !matches!(actual, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
            "{member}: {actual:?}"
        );
    }
    let mut changed = doc.clone();
    changed["objective"]["payoff"] = json!("activated");
    let actual = check(&world, "Q", &changed);
    assert!(
        matches!(
            actual,
            Err(fsl_replay::ProbabilityDocumentError::ObjectiveMismatch)
        ),
        "{actual:?}"
    );
    let mut changed = doc.clone();
    changed["values"][0]["value"] = json!({"numerator":"-1","denominator":"1"});
    let actual = check(&world, "Q", &changed);
    assert!(
        matches!(
            actual,
            Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values")
                }
            ))
        ),
        "{actual:?}"
    );
    let mut changed = doc.clone();
    let mut decoded = key(&changed["values"][0]);
    decoded[5][2] = json!("unactivated");
    changed["values"][0]["state"] =
        json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&decoded).unwrap()));
    let actual = check(&world, "Q", &changed);
    assert!(
        !matches!(actual, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{actual:?}"
    );
}

#[trace(
    "TC-3152",
    "FR-1043-AC-7",
    "FR-196-AC-8",
    "FR-196-AC-9",
    "FR-196-AC-12"
)]
#[test]
fn a_draw_with_multiple_post_states_retains_its_full_pending_control() {
    let claim = claim(
        "Q",
        "every scheduler",
        "quantile 0.4 of (steps from holds(true) until holds(m.delivered) within 2) >= 1",
    );
    let mut model = retry(&claim);
    model.body = model.body.replace("self.delivered = (lost = 1)", "true");
    let world = World::new(&model);
    let doc = proof(&world, "Q", ratio(-2, 5));
    let pending = doc["values"]
        .as_array()
        .unwrap()
        .iter()
        .map(key)
        .filter(|key| !key[7].is_null())
        .collect::<Vec<_>>();
    assert!(
        !pending.is_empty(),
        "a genuine residual post-state choice must enter the graph"
    );
    assert!(pending
        .iter()
        .all(|key| key[7][0] == "drawn" && key[5][0] == "measure"));
    assert!(
        pending
            .iter()
            .any(|key| key[7][2][0] == json!({"type":"integer","value":"0"})),
        "{pending:?}"
    );
    assert!(
        pending
            .iter()
            .any(|key| key[7][2][0] == json!({"type":"integer","value":"1"})),
        "{pending:?}"
    );
    let checked = check(&world, "Q", &doc);
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{checked:?}"
    );

    let mut impossible = doc.clone();
    let pending_row = impossible["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| !key(row)[7].is_null())
        .expect("a pending key in the independently valid document");
    let mut forged = key(pending_row);
    assert_eq!(forged[7][0], "drawn");
    assert_eq!(forged[7][2][0]["value"], "0");
    // The random slot is well typed and canonically represented, but 2 is
    // outside the checked parameter domain [0,1] and is not a possible draw.
    forged[7][2][0]["value"] = json!("2");
    pending_row["state"] = json!(
        URL_SAFE_NO_PAD.encode(serde_json::to_vec(&forged).expect("canonical impossible key"))
    );
    impossible["values"]
        .as_array_mut()
        .unwrap()
        .sort_by(|left, right| {
            URL_SAFE_NO_PAD
                .decode(left["state"].as_str().unwrap())
                .unwrap()
                .cmp(
                    &URL_SAFE_NO_PAD
                        .decode(right["state"].as_str().unwrap())
                        .unwrap(),
                )
        });
    fsl_replay::ProductKeyMembershipProbe::reset();
    let impossible_result = check(&world, "Q", &impossible);
    assert!(
        matches!(
            &impossible_result,
            Err(fsl_replay::ProbabilityDocumentError::MalformedMember("values"))
                | Ok(ExactProbabilityCertificateCheck::Rejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::Malformed,
                        at: ProbabilityCertificateLocus::Member("values"),
                    }
                ))
        ),
        "a well-shaped but impossible pending draw is refused before membership: {impossible_result:?}"
    );
    assert_eq!(
        fsl_replay::ProductKeyMembershipProbe::checks(),
        0,
        "impossible pending draw refuses before certificate membership"
    );
}

/// FR-196-AC-9: a random pending vector is bound to the operation's declared
/// parameter order, even when both entries have the same primitive type.
#[trace("TC-3152", "FR-196-AC-9")]
#[test]
fn reordered_random_support_vector_refuses_before_membership() {
    let claim = claim(
        "Q",
        "every scheduler",
        "quantile 0.4 of (steps from holds(true) until holds(m.delivered) within 2) >= 1",
    );
    let mut model = retry(&claim);
    model.body = model.body.replace("self.delivered = (lost = 1)", "true");
    model.integers.push(("Extra", 2, 3));
    model.operations[0]
        .parameters
        .push(("extra", "ix://test/retry/Extra".into()));
    model.body = model.body.replace(
        "random Msg::fast(lost) ~ { 0:1,1:1 };",
        "random Msg::fast(lost) ~ { 0:1,1:1 };\nrandom Msg::fast(extra) ~ { 2:1,3:1 };",
    );
    let world = World::new(&model);
    let original = proof(&world, "Q", ratio(-2, 5));
    let mut reordered = original.clone();
    let row = reordered["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| {
            let state = key(row);
            !state[7].is_null()
                && state[7][0] == "drawn"
                && state[7][2].as_array().is_some_and(|v| v.len() == 2)
        })
        .expect("a drawn key with both ordered random values");
    let mut state = key(row);
    let random_values = state[7][2].as_array_mut().expect("random support vector");
    assert_eq!(random_values.len(), 2);
    assert!(matches!(
        random_values[0]["value"].as_str(),
        Some("0" | "1")
    ));
    assert!(matches!(
        random_values[1]["value"].as_str(),
        Some("2" | "3")
    ));
    random_values.reverse();
    row["state"] =
        json!(URL_SAFE_NO_PAD
            .encode(serde_json::to_vec(&state).expect("canonical reversed random key")));
    reordered["values"]
        .as_array_mut()
        .unwrap()
        .sort_by(|left, right| {
            URL_SAFE_NO_PAD
                .decode(left["state"].as_str().unwrap())
                .unwrap()
                .cmp(
                    &URL_SAFE_NO_PAD
                        .decode(right["state"].as_str().unwrap())
                        .unwrap(),
                )
        });
    fsl_replay::ProductKeyMembershipProbe::reset();
    let result = check(&world, "Q", &reordered);
    assert!(
        matches!(
            &result,
            Err(fsl_replay::ProbabilityDocumentError::MalformedMember(
                "values"
            )) | Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values"),
                }
            ))
        ),
        "reversing operation-parameter random values refuses at values: {result:?}"
    );
    assert_eq!(
        fsl_replay::ProductKeyMembershipProbe::checks(),
        0,
        "reordered random vector refuses before certificate membership"
    );
}

#[trace("TC-3152", "FR-1043-AC-5", "FR-196-AC-11")]
#[test]
fn a_completed_fraction_does_not_read_an_outside_window_deleted_object() {
    let model=prob_world::coin("probabilistic Mean using ev on M over (c:M::Coin) under Even on origin { mean of (fraction holds(c.v = 0) over [0,0]) >= rational(1,2) }");
    let world = World::new(&model);
    proof(&world, "Mean", ratio(1, 1));
}

#[trace("TC-3152", "FR-1043-AC-7", "FR-196-AC-13")]
#[test]
fn measure_and_fraction_undefined_reads_replay_the_unadvanced_control() {
    for form in [
        "probability >= 0.5 [steps from holds(c.v = 0) until holds(c.v = 1) within 2 <= 1]",
        "quantile 0.5 of (steps from holds(c.v = 0) until holds(c.v = 1) within 2) <= 1",
        "mean of (fraction holds(c.v = 0) over [0,2]) >= rational(1,2)",
    ] {
        let source = format!(
            "probabilistic Q using ev on M over (c:M::Coin) under Even on origin {{ {form} }}"
        );
        let world = World::new(&prob_world::coin(&source));
        let record = settle(&world, "Q", ModelCheckLimits::default());
        let terminal = record
            .terminal()
            .unwrap_or_else(|| panic!("{:?}", record.settlement));
        assert!(
            matches!(terminal.value().native_value(), TerminalValue::Refuted),
            "{form}: {:?}",
            terminal.value()
        );
        let reproduced = record
            .probabilistic_counterexample
            .as_ref()
            .expect("native undefined evidence");
        let undefined = reproduced
            .undefined()
            .expect("an independently reproduced undefined observation");
        assert_eq!(undefined.evaluation.site.position, 1);
        let decoded: Value = serde_json::from_slice(undefined.product_state.as_bytes()).unwrap();
        assert!(!decoded[5].is_null() && !decoded[6].is_null(), "{decoded}");
        let subject = world.checker();
        let replay = subject.replay_undefined(
            &undefined.path.item,
            undefined,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        );
        assert!(
            matches!(
                replay,
                Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
            ),
            "{replay:?}"
        );
    }
}

#[trace("TC-3152", "FR-1043-AC-7")]
#[test]
fn the_independent_measure_checker_preserves_caller_limits_and_cancellation() {
    let world = World::new(&retry(&claim(
        "Q",
        "every scheduler",
        &format!("quantile 0.4 of ({}) <= 2", steps()),
    )));
    let doc = proof(&world, "Q", ratio(3, 80));
    let bytes = serde_json::to_vec(&doc).unwrap();
    let subject = world.checker();
    let item = claim_identity(world.claim("Q")).unwrap();
    let limits = document_limits();
    let run = |limits, cancel: &Cancel| {
        subject.check_document(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &bytes,
            limits,
            cancel,
        )
    };
    let actual = run(limits, &Cancel::new());
    assert!(
        matches!(actual, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "valid baseline: {actual:?}"
    );
    for (offered, expected) in [
        (
            fsl_replay::ProbabilityDocumentLimits { bytes: 0, ..limits },
            fsl_replay::ProbabilityDocumentLimit::Bytes,
        ),
        (
            fsl_replay::ProbabilityDocumentLimits {
                storage_bytes: 0,
                ..limits
            },
            fsl_replay::ProbabilityDocumentLimit::StorageBytes,
        ),
        (
            fsl_replay::ProbabilityDocumentLimits {
                states: 0,
                ..limits
            },
            fsl_replay::ProbabilityDocumentLimit::States,
        ),
        (
            fsl_replay::ProbabilityDocumentLimits { edges: 0, ..limits },
            fsl_replay::ProbabilityDocumentLimit::Edges,
        ),
        (
            fsl_replay::ProbabilityDocumentLimits { edges: 1, ..limits },
            fsl_replay::ProbabilityDocumentLimit::Edges,
        ),
        (
            fsl_replay::ProbabilityDocumentLimits {
                scalar_bits: 4,
                ..limits
            },
            fsl_replay::ProbabilityDocumentLimit::RationalBits,
        ),
    ] {
        let actual = run(offered, &Cancel::new());
        let (cause, unit, bound, position) = match expected {
            fsl_replay::ProbabilityDocumentLimit::Bytes => (
                fsl_foundation::stop_record::StopCause::InputLimit,
                fsl_foundation::stop_record::StopUnit::Bytes,
                offered.bytes,
                None,
            ),
            fsl_replay::ProbabilityDocumentLimit::StorageBytes => (
                fsl_foundation::stop_record::StopCause::StorageLimit,
                fsl_foundation::stop_record::StopUnit::Bytes,
                offered.storage_bytes,
                None,
            ),
            fsl_replay::ProbabilityDocumentLimit::States => (
                fsl_foundation::stop_record::StopCause::SearchLimit,
                fsl_foundation::stop_record::StopUnit::Count,
                offered.states as u64,
                Some(fsl_foundation::stop_record::RoutePosition {
                    kind: "state",
                    index: offered.states as u64,
                }),
            ),
            fsl_replay::ProbabilityDocumentLimit::Edges => (
                fsl_foundation::stop_record::StopCause::SearchLimit,
                fsl_foundation::stop_record::StopUnit::Count,
                offered.edges as u64,
                Some(fsl_foundation::stop_record::RoutePosition {
                    kind: "edge",
                    index: offered.edges as u64,
                }),
            ),
            fsl_replay::ProbabilityDocumentLimit::RationalBits => (
                fsl_foundation::stop_record::StopCause::ValueLimit,
                fsl_foundation::stop_record::StopUnit::Bits,
                offered.scalar_bits,
                None,
            ),
            fsl_replay::ProbabilityDocumentLimit::Rank => unreachable!(),
        };
        assert!(
            matches!(
                actual,
                Err(fsl_replay::ProbabilityDocumentError::Stopped(ref stop))
                    if stop.cause == cause
                        && stop.setting == Some(expected.setting())
                        && stop.bound == Some(bound)
                        && stop.position == position
                        && stop.needed.as_ref().is_some_and(|needed|
                            needed.unit == unit
                                && matches!(
                                    needed.amount,
                                    filament_exact::Needed::Exact(n)
                                        | filament_exact::Needed::AtLeast(n) if n > bound
                                ))
            ),
            "{expected:?}: {actual:?}"
        );
    }
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let actual = run(limits, &cancel);
    assert!(
        matches!(
            actual,
            Err(fsl_replay::ProbabilityDocumentError::Cancelled(
                CancelCause::Deadline
            ))
        ),
        "{actual:?}"
    );
}

#[trace("TC-2066", "FR-1043-AC-4", "FR-203-AC-1")]
#[test]
fn p95_quantity_ratio_is_accepted_from_its_emitted_package_and_two_ms_refutes() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let claims="probabilistic P95 using ev on M over (s:M::Server) under Steady on origin { quantile 0.95 of (accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) within 10) <= 5 ms }\nprobabilistic TooFast using ev on M over (s:M::Server) under Steady on origin { quantile 0.95 of (accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) within 10) <= 2 ms }";
    let mut model = prob_world::quantity_service("1 ms:90,3 ms:7,12 ms:3", claims);
    model.body = model.body.replace(
        "random Server::attempt(ok) ~ { true: 1 };",
        "random Server::attempt(ok) ~ { true: 98, false: 2 };",
    );
    let world = World::new(&model);
    let document = proof(&world, "P95", ratio(24233, 25000));
    let numerator = &document["conditional"]["numerator"];
    assert_eq!(numerator["objective"]["measure"]["kind"], "accumulate");
    assert_eq!(numerator["objective"]["measure"]["reward"][1], "duration");
    assert!(!numerator["objective"]["measure"]["unit"].is_null());
    assert_eq!(
        numerator["objective"]["measure"]["threshold"],
        json!({"numerator":"5","denominator":"1"})
    );
    let reward = world
        .package
        .checked()
        .probabilistic_model()
        .rewards()
        .iter()
        .find(|reward| reward.name() == "duration")
        .unwrap();
    let filament_exact::ValueType::Quantity(unit) = reward.value_type() else {
        panic!("the duration reward must retain its actual unit");
    };
    let mut unit_bytes = Vec::new();
    let mut writer =
        filament_canonical::Writer::new(&mut unit_bytes, filament_canonical::Limits::new(4096));
    fsl_foundation::scalar_wire::unit(Some(unit), &mut writer, |integer, writer| {
        writer.string(&integer.fixture_to_string())
    })
    .unwrap();
    drop(writer);
    let actual_unit: Value = serde_json::from_slice(&unit_bytes).unwrap();
    assert_eq!(numerator["objective"]["measure"]["unit"], actual_unit);
    let denominator = &document["conditional"]["denominator"];
    let initial = denominator["ranking"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["rank"] == 10)
        .unwrap();
    let initial = denominator["values"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["state"] == initial["state"])
        .unwrap();
    assert_eq!(initial["value"], json!({"numerator":"1","denominator":"1"}));
    let emitted = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_replay::spine::SpineLimits::default().package.emit()),
    )
    .unwrap();
    let simulation = world.subject().simulation;
    let mut documents = vec![model.document(false)];
    documents.extend(simulation.snapshots.values().cloned());
    let provision = fsl_replay::ByteProvision::admit(
        world
            .extra
            .provision
            .entries()
            .map(|(authority, identity, bytes)| {
                (authority.to_owned(), identity.to_owned(), bytes.to_vec())
            })
            .collect(),
        documents,
        std::iter::empty(),
    )
    .unwrap();
    let item = claim_identity(world.claim("P95")).unwrap();
    let limits = fsl_replay::ProbabilitySourceLimits {
        spine: fsl_replay::spine::SpineLimits::default(),
        observation: simulation.limits.observation,
        expansion: simulation.limits.expansion,
        scalar: crate::route::value_limits(),
        document: document_limits(),
    };
    let check = |document: &Value| {
        let bytes = serde_json::to_vec(document).unwrap();
        fsl_replay::check_probability_certificate_package(
            &qsl3309_parser_context,
            fsl_replay::ProbabilityPackageRequest {
                package: emitted.package().bytes(),
                package_name: Some("package"),
                provision: &provision,
                packages: simulation.packages,
                item: &item,
                initial: simulation.initial.clone(),
                universes: simulation.universes.clone(),
                certificate: &bytes,
                role: fsl_replay::CertificateRole::Claim,
            },
            limits,
            &Cancel::new(),
        )
    };
    let checked = check(&document);
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{checked:?}"
    );
    let mut altered = document.clone();
    altered["conditional"]["numerator"]["values"][0]["value"] =
        json!({"numerator":"1","denominator":"7"});
    let checked = check(&altered);
    assert!(
        matches!(
            checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::InequalityFails,
                    at: ProbabilityCertificateLocus::ProductPart {
                        part: fsl_replay::ProbabilityCertificatePart::Numerator,
                        ..
                    }
                }
            ))
        ),
        "{checked:?}"
    );
    let mut altered_denominator = document.clone();
    altered_denominator["conditional"]["denominator"]["values"][0]["value"] =
        json!({"numerator":"1","denominator":"7"});
    let checked = check(&altered_denominator);
    assert!(
        matches!(
            checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::InequalityFails,
                    at: ProbabilityCertificateLocus::ProductPart {
                        part: fsl_replay::ProbabilityCertificatePart::Denominator,
                        ..
                    }
                }
            ))
        ),
        "independent denominator: {checked:?}"
    );
    let too_fast = settle(&world, "TooFast", ModelCheckLimits::default());
    assert!(
        matches!(
            too_fast.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ),
        "{:?}",
        too_fast.settlement
    );
    assert_eq!(
        too_fast
            .probabilistic_counterexample
            .as_ref()
            .unwrap()
            .evidence()
            .paths
            .len(),
        1
    );
}

#[trace("TC-3152", "FR-1043-AC-7", "FR-196-AC-13")]
#[test]
fn an_undefined_measure_after_merged_draws_replays_a_real_positive_draw() {
    let source="probabilistic Q using ev on M over (c:M::Coin) under Even on origin { probability >= 0.5 [steps from holds(c.v = 0) until holds(false) within 3 <= 2] }";
    let mut model = prob_world::coin("");
    model.operations.push(prob_world::Operation {
        name: "advance",
        parameters: vec![("bit", "ix://test/coin/Bit".into())],
        modifies: vec!["v"],
        deletes: false,
    });
    model.body = model
        .body
        .replace(
            "post Drop using v",
            "pre CanDrop using v on M::Coin::drop { self.v = 1 }\npost Drop using v",
        )
        .replace(
            "weight Coin::drop = 1;",
            "weight Coin::drop = 1; weight Coin::advance = 1;",
        );
    model.body.push_str("\npre CanAdvance using v on M::Coin::advance { self.v = 0 }\npost Advanced using v on M::Coin::advance { self.v = 1 }\nrandom Coin::advance(bit) ~ { 0:1,1:1 };\n");
    model.body.push_str(source);
    let world = World::new(&model);
    let record = settle(&world, "Q", ModelCheckLimits::default());
    assert!(
        matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ),
        "{:?}",
        record.settlement
    );
    let token = record
        .probabilistic_counterexample
        .as_ref()
        .expect("a native reproduced path");
    let undefined = token.undefined().unwrap();
    assert_eq!(undefined.evaluation.site.position, 2);
    assert_eq!(undefined.path.paths[0].steps.len(), 2);
    assert!(undefined.path.paths[0].steps[0].draw.is_some());
    assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 4));
}

fn assert_vacuity_result_carrier(world: &World, name: &str, certificate: &Value) {
    use fsl_analyze::analyze::document::{
        resolve_items, settle_run, AnalyzeRun, ItemSelection, SubjectSelection,
    };
    use fsl_analyze::analyze::AnalyzeLimits;
    use fsl_analyze::analyze::DeadlineSupply;
    let engines = Engines::fsl().unwrap();
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry.register(descriptor.clone()).unwrap();
    }
    let selections = vec![ItemSelection {
        claim: Some(name.to_owned()),
        probabilistic: Some(json!({"evidence": "exact"})),
        probabilistic_input: Some(
            fsl_analyze::analyze::document::ProbabilisticSelectionInput {
                selection: Ok(fsl_analyze::analyze::document::ProbabilisticSelection {
                    evidence: Some("exact".to_owned()),
                    ..Default::default()
                }),
                stated_limits: Vec::new(),
            },
        ),
        ..ItemSelection::default()
    }];
    let binding = world.binding();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let units = [world.package.checker_record().source().clone()];
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let items = resolve_items(
        &world.package,
        &SubjectSelection::default(),
        Some(&selections),
        &registry,
        &units,
        &binding,
        &limits,
        &mut exec,
    );
    let run = crate::analyze_cli_support::settle_run_for_test(
        AnalyzeRun {
            source_observation: None,
            selections: &[],
            package: &world.package,
            binding,
            provision: world.extra.provision.clone(),
            items,
            engines: &engines,
            limits,
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
        },
        &mut crate::analyze_cli_support::Fr290,
        &Cancel::new(),
    )
    .unwrap();
    let result_item = &run.items()[0];
    assert_eq!(result_item["record"]["result"], "proved", "{result_item}");
    let carrier = &result_item["certificate"];
    assert_eq!(
        carrier["identity"]["model"], "test/retry",
        "actual owning model: {carrier}"
    );
    assert_eq!(result_item["record"]["basis"]["type"], "exhaustive");
    assert!(carrier["identity"]["node_id"].is_object());
    assert!(carrier["identity"]["ordinal"].is_number());
    assert_eq!(carrier["accepted"], true);
    assert_eq!(carrier["kind"], "exact");
    assert_eq!(
        carrier["checker"],
        fsl_replay::CertificateChecker::ProbabilityCertificate.as_str()
    );
    // The result holds the certificate document in the document-held form
    // (FSpec FR-322) with the owning model; read back through the package
    // graph it is the engine's document, whose own identity names no model.
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the package emits");
    let graph = fsl_package::wire_id::WireGraph::read_package_bytes_bounded(
        emission.package().bytes(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the emitted package has a graph");
    let mut resolved = graph
        .structural_value_bounded(&carrier["document"], fixture_bounds(), fixture_storage())
        .expect("the held ids resolve");
    assert_eq!(resolved["identity"]["model"], "test/retry");
    resolved["identity"]["model"] = serde_json::Value::Null;
    assert_eq!(resolved, *certificate);
    assert_eq!(
        carrier["document"]["conditional"],
        json!({"mode":"vacuous"})
    );
    // The broader existing nested-identity export gap is architecture-deferred.
    // Qualify the exhaustive exception itself on FSpec's published positive carrier,
    // preserving a real admitted baseline for every schema-adverse mutation below.
    let published = crate::published_fspec::json("proposals/backend-provider-v1/schema.json");
    let package = crate::published_fspec::json("proposals/checked-package-v2/schema.json");
    let schema =
        json!({"$schema":published["$schema"],"$defs":published["$defs"],"$ref":"#/$defs/Result"});
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document("urn:filament:checked-package:v2".into(), package)
        .compile(&schema)
        .unwrap();
    let vectors = crate::published_fspec::json("proposals/backend-provider-v1/vectors.json");
    let result = vectors["positive"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["name"] == "exhaustive-vacuous-conditional-outcome")
        .unwrap()["document"]["results"][0]
        .clone();
    assert!(
        schema.is_valid(&result),
        "the published exhaustive carrier is admitted"
    );
    let mut ordinary = result.clone();
    ordinary["certificate"]["kind"] = json!("exact");
    ordinary["certificate"]
        .as_object_mut()
        .unwrap()
        .remove("conditional");
    let mut numeric = ordinary.clone();
    numeric["basis"] =
        json!({"type":"exact-value", "value":{"numerator":"0","denominator":"1"}, "reductions":[]});
    assert!(
        schema.is_valid(&numeric),
        "the exact certificate has a well-shaped numeric baseline"
    );
    assert!(
        !schema.is_valid(&ordinary),
        "exhaustive forbids every other certificate kind"
    );
    let mut evidence = result.clone();
    evidence["evidence"] = json!({});
    assert!(
        !schema.is_valid(&evidence),
        "generic evidence remains forbidden"
    );
    let mut scalar_free_exact = numeric;
    scalar_free_exact["basis"]
        .as_object_mut()
        .unwrap()
        .remove("value");
    assert!(
        !schema.is_valid(&scalar_free_exact),
        "exact-value still needs its actual rational"
    );
}

#[trace("FR-1043-AC-10", "FR-203-AC-10", "FR-203-AC-11")]
#[test]
fn unreachable_activation_has_a_certified_value_free_vacuity_basis_for_each_scheduler() {
    for scheduler in [
        "Steady",
        "every scheduler",
        "every scheduler fair weak Msg::fast",
    ] {
        let world = World::new(&retry(
            &(claim(
                "Le",
                scheduler,
                "quantile 0.9 of (steps from holds(false) until holds(m.delivered) within 4) <= 2",
            ) + &claim(
                "Ge",
                scheduler,
                "quantile 0.9 of (steps from holds(false) until holds(m.delivered) within 4) >= 2",
            ) + &claim(
                "Numeric",
                scheduler,
                "probability <= 0.5 [steps from holds(false) until holds(m.delivered) within 4 <= 2]",
            )),
        ));
        let system =
            ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
        let numeric = settle(&world, "Numeric", ModelCheckLimits::default());
        let numeric_document = fsl_replay::read_measure_probability_certificate(
            numeric
                .terminal()
                .unwrap()
                .exact_certificate_document()
                .expect("a complete numeric profile"),
            document_limits(),
            &Cancel::new(),
        )
        .unwrap();
        let seed = ExactProbabilityCertificate {
            values: numeric_document
                .values
                .iter()
                .map(|row| fsl_replay::ExactProbabilityValue {
                    state: row.state.clone(),
                    value: row.value.fixture_copy(),
                })
                .collect(),
        };
        for name in ["Le", "Ge"] {
            let record = settle(&world, name, ModelCheckLimits::default());
            let terminal = record
                .terminal()
                .unwrap_or_else(|| panic!("{:?}", record.settlement));
            assert!(
                matches!(
                    terminal.value(),
                    TerminalValue::Proved {
                        basis: ProofBasis::Exhaustive,
                        certification: Certification::Certified
                    }
                ),
                "{scheduler}/{name}: {:?}",
                terminal.value()
            );
            assert!(
                record.exact_probabilistic.is_none(),
                "vacuity has no invented exact value"
            );
            let document: Value =
                serde_json::from_slice(terminal.exact_certificate_document().unwrap()).unwrap();
            assert_eq!(document["kind"], "conditional");
            assert_eq!(document["conditional"], json!({"mode":"vacuous"}));
            assert_eq!(document["values"], json!([]));
            assert_vacuity_result_carrier(&world, name, &document);
            let checked = check(&world, name, &document);
            assert!(
                matches!(
                    checked,
                    Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(_))
                ),
                "{checked:?}"
            );
            let item = claim_identity(world.claim(name)).unwrap();
            // The numeric claim reads the same keys, so its accepted ranking
            // is this product's.
            let zero_document = |payoff| {
                fsl_replay::assemble_measure_probability_document(
                    item.clone(),
                    payoff,
                    seed.values
                        .iter()
                        .map(|row| fsl_replay::ExactProbabilityValue {
                            state: row.state.clone(),
                            value: ratio(0, 1),
                        })
                        .collect(),
                    numeric_document.ranking.clone(),
                    objective(&system, world.claim(name), payoff),
                    false,
                )
            };
            // These are complete, mathematically exact zero vectors. The
            // refusal must be the vacuity role, rather than invalid setup.
            let numeric = if scheduler == "Steady" {
                fsl_replay::conditional_measure_probability_certificate(
                    zero_document(fsl_replay::MeasurePayoffKind::Satisfied),
                    zero_document(fsl_replay::MeasurePayoffKind::Activated),
                    document_limits(),
                    &Cancel::new(),
                )
                .unwrap()
            } else {
                zero_document(fsl_replay::MeasurePayoffKind::Shifted)
            };
            let numeric: Value = serde_json::from_slice(
                &fsl_replay::write_measure_probability_certificate(
                    &numeric,
                    document_limits(),
                    &Cancel::new(),
                )
                .unwrap(),
            )
            .unwrap();
            let part = if scheduler == "Steady" {
                &numeric["conditional"]["numerator"]
            } else {
                &numeric
            };
            let initial = part["ranking"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["rank"] == 4)
                .unwrap();
            let expected = ProbabilityProductKey::from_canonical_bytes(
                URL_SAFE_NO_PAD
                    .decode(initial["state"].as_str().unwrap())
                    .unwrap(),
            );
            let checked = check(&world, name, &numeric);
            assert!(matches!(&checked, Ok(ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                at: ProbabilityCertificateLocus::ProductState(at)
            })) if at == &expected), "numeric no-activation {scheduler}/{name}: {checked:?}; expected initial {expected:?}");
        }
    }
    for scheduler in [
        "Steady",
        "every scheduler",
        "every scheduler fair weak Msg::fast",
    ] {
        let activated = World::new(&retry(&claim(
            "Q",
            scheduler,
            &format!("quantile 0.4 of ({}) <= 2", steps()),
        )));
        let expected = if scheduler == "Steady" {
            ratio(3, 4)
        } else {
            ratio(3, 80)
        };
        let numeric = proof(&activated, "Q", expected);
        assert_ne!(numeric["conditional"]["mode"], "vacuous");
        let system =
            ModelSystem::new(activated.subject().simulation, &mut TestRoot::new().exec()).unwrap();
        let item = claim_identity(activated.claim("Q")).unwrap();
        let forged = fsl_replay::assemble_measure_probability_document(
            item.clone(),
            fsl_replay::MeasurePayoffKind::Satisfied,
            Vec::new(),
            Vec::new(),
            objective(
                &system,
                activated.claim("Q"),
                fsl_replay::MeasurePayoffKind::Satisfied,
            ),
            true,
        );
        let forged: Value = serde_json::from_slice(
            &fsl_replay::write_measure_probability_certificate(
                &forged,
                document_limits(),
                &Cancel::new(),
            )
            .unwrap(),
        )
        .unwrap();
        let checked = check(&activated, "Q", &forged);
        assert!(
            matches!(
                checked,
                Ok(ExactProbabilityCertificateCheck::Rejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::InequalityFails,
                        ..
                    }
                ))
            ),
            "{scheduler}: {checked:?}"
        );
    }
}

fn document_limits() -> fsl_replay::ProbabilityDocumentLimits {
    fsl_replay::ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 128,
        edges: 1024,
        scalar_bits: 128,
        state_edge_visits: fsl_analyze::exact_probabilistic::ExactProbLimits::default()
            .max_state_edge_visits,
    }
}

#[trace(
    "TC-3152",
    "FR-1043-AC-5",
    "FR-202-AC-27",
    "FR-1043-AC-9",
    "FR-202-AC-29"
)]
#[test]
fn workload_mean_refutation_uses_a_checked_subsystem_and_equality_never_refutes() {
    let claims = claim(
        "No",
        "Steady",
        "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
    ) + &claim(
        "EqualGe",
        "Steady",
        "mean of (fraction holds(m.delivered) over [0,2]) >= rational(5,12)",
    ) + &claim(
        "EqualLe",
        "Steady",
        "mean of (fraction holds(m.delivered) over [0,2]) <= rational(5,12)",
    );
    let world = World::new(&retry(&claims));
    let record = settle(&world, "No", ModelCheckLimits::default());
    assert!(
        matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ),
        "{:?}",
        record.settlement
    );
    let token = record
        .probabilistic_counterexample
        .as_ref()
        .expect("a checked subsystem");
    assert!(token.evidence().paths.is_empty());
    let subsystem = token
        .evidence()
        .subsystem
        .as_ref()
        .expect("fraction expectation certificate");
    let document: Value = serde_json::from_slice(subsystem.as_bytes()).unwrap();
    assert_eq!(document["kind"], "exact");
    assert_eq!(document["objective"]["payoff"], "fraction");
    assert_eq!(
        token.wire.as_ref().unwrap()["evidence"]["type"],
        "subsystem"
    );
    assert_eq!(
        token.wire.as_ref().unwrap()["bound"]["type"],
        "mean-of-fraction"
    );
    assert_eq!(
        token.wire.as_ref().unwrap()["bound"]["comparison"],
        "greater-or-equal"
    );
    let subject = world.checker();
    let replay = subject.replay_witness(
        &token.evidence().item,
        token.evidence(),
        &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(
            replay,
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "{replay:?}"
    );
    for name in ["EqualGe", "EqualLe"] {
        proof(&world, name, ratio(5, 12));
        let mut offered = crate::state_probabilistic_replay::copy_witness(&world, token.evidence());
        offered.item = claim_identity(world.claim(name)).unwrap();
        let mut document = fsl_replay::read_measure_probability_certificate(
            subsystem.as_bytes(),
            document_limits(),
            &Cancel::new(),
        )
        .unwrap();
        document.identity = offered.item.clone();
        offered.subsystem = Some(Box::new(
            fsl_replay::subsystem_from_measure_document(
                &document,
                document_limits(),
                &Cancel::new(),
            )
            .unwrap(),
        ));
        let replay = subject.replay_witness(
            &offered.item,
            &offered,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        );
        assert!(
            matches!(
                replay,
                Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::ThresholdMissed,
                        ..
                    }
                ))
            ),
            "equality: {replay:?}"
        );
    }
    let mut document = fsl_replay::read_measure_probability_certificate(
        subsystem.as_bytes(),
        document_limits(),
        &Cancel::new(),
    )
    .unwrap();
    document.values[0].value = ratio(1, 7);
    let mut offered = crate::state_probabilistic_replay::copy_witness(&world, token.evidence());
    offered.subsystem = Some(Box::new(
        fsl_replay::subsystem_from_measure_document(&document, document_limits(), &Cancel::new())
            .unwrap(),
    ));
    let replay = subject.replay_witness(
        &offered.item,
        &offered,
        &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(
            replay,
            Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::InequalityFails,
                    ..
                }
            ))
        ),
        "altered exact value: {replay:?}"
    );
}

#[trace("TC-3152", "FR-1043-AC-8", "FR-1043-AC-9", "FR-202-AC-29")]
#[test]
fn every_scheduler_exact_mean_witness_attains_the_deciding_extremum() {
    let claims = claim(
        "MinNo",
        "every scheduler",
        "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
    ) + &claim(
        "MaxNo",
        "every scheduler",
        "mean of (fraction holds(m.delivered) over [0,2]) <= rational(1,3)",
    );
    let world = World::new(&retry(&claims));
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let actions = system
        .actions(&initial, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap();
    let [fast, slow] = actions.as_slice() else {
        panic!("expected exactly fast and slow: {actions:?}");
    };
    assert_ne!(fast.identity.operation, slow.identity.operation);
    for (name, expected, action) in [
        ("MinNo", ratio(11, 48), &slow.identity),
        ("MaxNo", ratio(5, 12), &fast.identity),
    ] {
        let record = settle(&world, name, ModelCheckLimits::default());
        assert!(matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ));
        let token = record.probabilistic_counterexample.as_ref().unwrap();
        let witness = token.evidence();
        let document: Value =
            serde_json::from_slice(witness.subsystem.as_ref().unwrap().as_bytes()).unwrap();
        let root = URL_SAFE_NO_PAD.encode(witness.initial_key.as_bytes());
        let value = document["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["state"] == root)
            .unwrap();
        assert_eq!(
            value["value"],
            json!({"numerator":expected.numerator().fixture_to_string(),"denominator":expected.denominator().fixture_to_string()})
        );
        let selected = witness
            .scheduler
            .iter()
            .find(|(key, _)| key == &witness.initial_key)
            .unwrap();
        assert_eq!(
            selected.1,
            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                fsl_replay::ProductAction::Identity(
                    fsl_replay::Schedule::of(&system, action).unwrap()
                )
            )
        );
    }
    let baseline = settle(&world, "MinNo", ModelCheckLimits::default());
    let token = baseline.probabilistic_counterexample.as_ref().unwrap();
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let subject = world.checker();
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let fast = system
        .actions(&initial, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .remove(0)
        .identity;
    let fast =
        fsl_replay::ProductAction::Identity(fsl_replay::Schedule::of(&system, &fast).unwrap());
    let mut changed = crate::state_probabilistic_replay::copy_witness(&world, token.evidence());
    let row = changed
        .scheduler
        .iter_mut()
        .find(|(key, _)| key == &changed.initial_key)
        .unwrap();
    assert_ne!(
        row.1,
        fsl_replay::ProbabilisticSchedulerChoice::Deterministic(fast.clone()),
        "the adverse action must differ from the actual minimizing policy"
    );
    row.1 = fsl_replay::ProbabilisticSchedulerChoice::Deterministic(fast);
    let replay = subject.replay_witness(
        &changed.item,
        &changed,
        &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(replay, Ok(fsl_replay::ProbabilityWitnessReplay::Parity)),
        "{replay:?}"
    );
}

fn mean_bound(
    witness: &fsl_replay::ProbabilisticCounterexample,
    lower: bool,
    every: bool,
) -> Value {
    let mut document: Value =
        serde_json::from_slice(witness.subsystem.as_ref().unwrap().as_bytes()).unwrap();
    let base = document["objective"].take();
    document["objective"] =
        json!({"profile":"filament.probability-objective/value-bounds/v1","base":base});
    document["kind"] = json!(if lower { "lower" } else { "upper" });
    if lower {
        // The least unnamed value is zero. Retain all positive rows, including
        // their actual horizon ranks, without offering an upper counterpart.
        document["values"]
            .as_array_mut()
            .unwrap()
            .retain(|row| row["value"]["numerator"] != "0");
        let states = document["values"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["state"].clone())
            .collect::<Vec<_>>();
        document["ranking"]
            .as_array_mut()
            .unwrap()
            .retain(|row| states.contains(&row["state"]));
    } else {
        document.as_object_mut().unwrap().remove("ranking");
    }
    if every {
        let states = document["values"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["state"].clone())
            .collect::<Vec<_>>();
        document["policy"] = Value::Array(
            witness
                .scheduler
                .iter()
                .filter_map(|(key, action)| {
                    let state = json!(URL_SAFE_NO_PAD.encode(key.as_bytes()));
                    if !states.contains(&state) {
                        return None;
                    }
                    let fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                        fsl_replay::ProductAction::Identity(schedule),
                    ) = action
                    else {
                        return None;
                    };
                    let transition = schedule
                        .transition_identity(filament_canonical::Limits::new(
                            document_limits().bytes,
                        ))
                        .unwrap();
                    let choice: Value = serde_json::from_slice(
                        &transition
                            .canonical_bytes(filament_canonical::Limits::new(
                                document_limits().bytes,
                            ))
                            .unwrap(),
                    )
                    .unwrap();
                    Some(json!({"state":state,"choice":choice}))
                })
                .collect(),
        );
    }
    document
}

fn replay_mean_document(
    world: &World,
    baseline: &fsl_replay::ProbabilisticCounterexample,
    document: &Value,
) -> Result<fsl_replay::ProbabilityWitnessReplay, fsl_replay::ProbabilityWitnessError> {
    let mut offered = crate::state_probabilistic_replay::copy_witness(world, baseline);
    offered.subsystem = Some(Box::new(
        fsl_replay::subsystem_from_bytes(
            &serde_json::to_vec(document).unwrap(),
            document_limits(),
            &Cancel::new(),
        )
        .unwrap(),
    ));
    let subject = world.checker();
    subject.replay_witness(
        &offered.item,
        &offered,
        &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        &Cancel::new(),
    )
}

fn settle_mean_document(
    world: &World,
    name: &str,
    document: &Value,
) -> fsl_analyze::analyze::AnalyzeRecord {
    let bytes = serde_json::to_vec(document).unwrap();
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
        RequestIndex::new(0),
        world.request(name, ModelCheckLimits::default()),
        move |witness| {
            witness.subsystem = Some(Box::new(
                fsl_replay::subsystem_from_bytes(&bytes, document_limits(), &Cancel::new())
                    .unwrap(),
            ));
        },
        crate::route::value_limits(),
    );
    {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0)
}

#[trace("FR-1043-AC-8", "FR-1043-AC-9", "FR-202-AC-28", "FR-202-AC-29")]
#[test]
fn bounded_mean_refutation_roles_accept_upper_minimum_and_partial_lower_maximum() {
    for scheduler in ["Steady", "every scheduler"] {
        let world = World::new(&retry(
            &(claim(
                "Min",
                scheduler,
                "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
            ) + &claim(
                "Max",
                scheduler,
                "mean of (fraction holds(m.delivered) over [0,2]) <= rational(1,3)",
            )),
        ));
        for (name, lower) in [("Min", false), ("Max", true)] {
            let baseline = settle(&world, name, ModelCheckLimits::default());
            assert!(
                matches!(
                    baseline.terminal().unwrap().value().native_value(),
                    TerminalValue::Refuted
                ),
                "{:?}",
                baseline.settlement
            );
            let token = baseline.probabilistic_counterexample.as_ref().unwrap();
            let mut document = mean_bound(token.evidence(), lower, scheduler == "every scheduler");
            if scheduler == "every scheduler" {
                let root = URL_SAFE_NO_PAD.encode(token.evidence().initial_key.as_bytes());
                document["values"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .find(|row| row["state"] == root)
                    .unwrap()["value"] = if lower {
                    json!({"numerator":"2","denominator":"5"})
                } else {
                    json!({"numerator":"1","denominator":"4"})
                };
            }
            let mut offered =
                crate::state_probabilistic_replay::copy_witness(&world, token.evidence());
            if lower && scheduler == "every scheduler" {
                let named = document["values"].as_array().unwrap();
                offered.scheduler.retain(|(key, _)| {
                    named
                        .iter()
                        .any(|row| row["state"] == URL_SAFE_NO_PAD.encode(key.as_bytes()))
                });
            }
            let replay = replay_mean_document(&world, &offered, &document);
            let Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(checked)) = &replay else {
                panic!("{name}/{scheduler}: {replay:?}");
            };
            if lower {
                assert!(
                    !fixture_less(
                        token.mass().expect("producer path-set mass"),
                        checked.mass().expect("checked path-set mass"),
                    ),
                    "a partial lower is bounded by the independently checked full optimum"
                );
            }
            let root = URL_SAFE_NO_PAD.encode(token.evidence().initial_key.as_bytes());
            let mut equality = document.clone();
            let row = equality["values"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|row| row["state"] == root)
                .expect("the initial bound");
            row["value"] = if lower {
                json!({"numerator":"1","denominator":"3"})
            } else {
                json!({"numerator":"1","denominator":"2"})
            };
            let replay = replay_mean_document(&world, &offered, &equality);
            assert!(
                matches!(
                    replay,
                    Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                        ProbabilityCertificateRejection {
                            rule: ProbabilityCertificateRule::ThresholdMissed,
                            ..
                        }
                    ))
                ),
                "valid non-refuting equality: {replay:?}"
            );
            let mut invalid = document.clone();
            let row = invalid["values"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|row| row["state"] == root)
                .unwrap();
            row["value"] = json!({"numerator":if lower { "1" } else { "0" },"denominator":"1"});
            let replay = replay_mean_document(&world, token.evidence(), &invalid);
            assert!(
                matches!(
                    replay,
                    Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                        ProbabilityCertificateRejection {
                            rule: ProbabilityCertificateRule::InequalityFails,
                            ..
                        }
                    ))
                ),
                "invalid bound: {replay:?}"
            );
            if lower {
                let original: Value =
                    serde_json::from_slice(token.evidence().subsystem.as_ref().unwrap().as_bytes())
                        .unwrap();
                assert!(
                    document["values"].as_array().unwrap().len()
                        < original["values"].as_array().unwrap().len(),
                    "the lower must really omit states"
                );
                let mut changed = document.clone();
                changed["ranking"][0]["rank"] = json!(99);
                let replay = replay_mean_document(&world, token.evidence(), &changed);
                assert!(
                    matches!(
                        replay,
                        Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                            ProbabilityCertificateRejection {
                                rule: ProbabilityCertificateRule::RankBroken,
                                ..
                            }
                        ))
                    ),
                    "{replay:?}"
                );
            } else {
                let mut changed = document.clone();
                changed["values"].as_array_mut().unwrap().pop();
                let replay = replay_mean_document(&world, token.evidence(), &changed);
                assert!(
                    matches!(
                        replay,
                        Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                            ProbabilityCertificateRejection {
                                rule: ProbabilityCertificateRule::Malformed,
                                at: fsl_replay::ProbabilityCertificateLocus::Member("values")
                            }
                        ))
                    ),
                    "{replay:?}"
                );
            }
            let mut changed = document.clone();
            changed["objective"]["base"]["measure"]["window"] = json!(3);
            let replay = replay_mean_document(&world, token.evidence(), &changed);
            assert!(
                matches!(replay, Err(fsl_replay::ProbabilityWitnessError::Refused)),
                "{replay:?}"
            );
        }
    }
}

#[trace("FR-1043-AC-2", "FR-1043-AC-5", "FR-1043-AC-8")]
#[test]
fn bounded_fair_measure_proofs_and_native_refutations_keep_the_same_optimum() {
    let claims = claim(
        "Q",
        "every scheduler fair weak Msg::fast",
        &format!("quantile 0.4 of ({}) <= 3", steps()),
    ) + &claim(
        "No",
        "every scheduler fair weak Msg::fast",
        &format!("quantile 0.5 of ({}) <= 2", steps()),
    ) + &claim(
        "MeanNo",
        "every scheduler fair strong Msg::fast",
        "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
    );
    let world = World::new(&retry(&claims));
    let document = proof(&world, "Q", ratio(57, 320));
    assert_eq!(
        document["objective"]["fairness"].as_array().unwrap().len(),
        1
    );
    let accepted = check(&world, "Q", &document);
    assert!(
        matches!(accepted, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{accepted:?}"
    );
    refuted(&world, "No");
    refuted(&world, "MeanNo");
}

#[trace("FR-1043-AC-4", "FR-1043-AC-5", "FR-1043-AC-8")]
#[test]
fn weighted_fraction_keeps_exact_sums_and_checks_its_mean_independently() {
    let mut model = retry(
        &(claim(
            "Yes",
            "Steady",
            "mean of (fraction holds(m.delivered) over [0,2] weighted by effort) >= rational(29,100)",
        ) + &claim(
            "No",
            "Steady",
            "mean of (fraction holds(m.delivered) over [0,2] weighted by effort) >= rational(3,10)",
        )),
    );
    model.body = model
        .body
        .replace("{ not self.delivered }", "{ true }")
        .replace("terminal Done using v on M when { self.delivered };", "")
        + "\nreward effort on Msg::fast = lost + 1;\nreward effort on Msg::slow = lost + 1;\n";
    let world = World::new(&model);
    // Eight equally likely triples of positive weights, independently summed
    // as (a*(b+1)+b*(c+1))/(a+b+c+3), have this exact average.
    let document = proof(&world, "Yes", ratio(71, 240));
    assert_eq!(
        document["objective"]["measure"]["kind"],
        "weighted-fraction"
    );
    let accepted = check(&world, "Yes", &document);
    assert!(
        matches!(accepted, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "{accepted:?}"
    );
    let accumulators = document["values"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| key(row)[6].clone())
        .collect::<Vec<_>>();
    assert!(
        accumulators
            .iter()
            .any(|sum| sum.to_string().contains("weighted-fraction")),
        "{accumulators:?}"
    );
    refuted(&world, "No");
}

/// FR-196-AC-9: the independent measure reader/checker refuses malformed
/// accumulator rationals, phase/count combinations, and foreign payoff
/// alternatives at the values member before accepting certificate membership.
#[trace("TC-3152", "FR-196-AC-9")]
#[test]
fn malformed_measure_key_rationals_phases_and_accumulators_refuse_at_values() {
    let mut model = retry(&claim(
        "Yes",
        "Steady",
        "mean of (fraction holds(m.delivered) over [0,2] weighted by effort) >= rational(29,100)",
    ));
    model.body = model
        .body
        .replace("{ not self.delivered }", "{ true }")
        .replace("terminal Done using v on M when { self.delivered };", "")
        + "\nreward effort on Msg::fast = lost + 1;\nreward effort on Msg::slow = lost + 1;\n";
    let world = World::new(&model);
    let original = proof(&world, "Yes", ratio(71, 240));
    assert!(matches!(
        check(&world, "Yes", &original),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));

    let reject_values = |name: &str, document: Value| {
        fsl_replay::ProductKeyMembershipProbe::reset();
        let result = check(&world, "Yes", &document);
        assert!(
            matches!(
                &result,
                Err(fsl_replay::ProbabilityDocumentError::MalformedMember(
                    "values"
                )) | Ok(ExactProbabilityCertificateCheck::Rejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::Malformed,
                        at: ProbabilityCertificateLocus::Member("values"),
                    }
                ))
            ),
            "{name} must refuse at the key values member: {result:?}"
        );
        assert_eq!(
            fsl_replay::ProductKeyMembershipProbe::checks(),
            0,
            "{name} refuses before certificate membership"
        );
        // Re-checking the unchanged baseline guards each independent mutation.
        assert!(matches!(
            check(&world, "Yes", &original),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ));
    };
    let mut noncanonical_rational = original.clone();
    let mut state = key(&noncanonical_rational["values"][0]);
    assert_eq!(state[6][0], "weighted-fraction");
    state[6][3] = json!(["0", "2"]);
    noncanonical_rational["values"][0]["state"] =
        json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&state).expect("canonical key bytes")));
    reject_values("noncanonical rational 0/2", noncanonical_rational);

    let mut invalid_rational = original.clone();
    let mut state = key(&invalid_rational["values"][0]);
    state[6][4] = json!(["1", "0"]);
    invalid_rational["values"][0]["state"] =
        json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&state).expect("canonical key bytes")));
    reject_values("zero rational denominator", invalid_rational);

    let mut wrong_accumulator = original.clone();
    let mut state = key(&wrong_accumulator["values"][0]);
    state[6] = json!(["steps", true, "0"]);
    wrong_accumulator["values"][0]["state"] =
        json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&state).expect("canonical key bytes")));
    reject_values("wrong accumulator alternative", wrong_accumulator);

    let mut wrong_phase_count = original.clone();
    let mut state = key(&wrong_phase_count["values"][0]);
    state[5][1] = json!("999");
    wrong_phase_count["values"][0]["state"] =
        json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&state).expect("canonical key bytes")));
    reject_values(
        "remaining count outside the checked window",
        wrong_phase_count,
    );

    let mut phase_mismatch = original.clone();
    let row = phase_mismatch["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| key(row)[5][2] == "collecting")
        .expect("a collecting fraction position");
    let mut state = key(row);
    assert!(state[5][1].as_str().unwrap().parse::<u64>().unwrap() > 0);
    state[5][2] = json!("complete");
    row["state"] =
        json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&state).expect("canonical key bytes")));
    reject_values("complete phase with remaining positions", phase_mismatch);
}

/// FR-196-AC-9: saturation has one canonical above-bound sentinel and cannot
/// retain a forged magnitude as a distinct accumulator state.
#[trace("TC-3152", "FR-196-AC-9")]
#[test]
fn arbitrary_saturation_magnitude_is_not_a_product_key() {
    let world = World::new(&retry(&claim(
        "Q",
        "Steady",
        &format!("quantile 0.5 of ({}) <= 2", steps()),
    )));
    let original = proof(&world, "Q", ratio(3, 4));
    let mut forged = original.clone();
    let row = forged["conditional"]["numerator"]["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| key(row)[6][2] == json!(["above-bound"]))
        .expect("the exact measure includes its saturation sentinel");
    let mut state = key(row);
    state[6][2] = json!(["above-bound", "7"]);
    row["state"] =
        json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&state).expect("canonical key bytes")));
    forged["conditional"]["numerator"]["values"]
        .as_array_mut()
        .unwrap()
        .sort_by(|left, right| {
            URL_SAFE_NO_PAD
                .decode(left["state"].as_str().unwrap())
                .unwrap()
                .cmp(
                    &URL_SAFE_NO_PAD
                        .decode(right["state"].as_str().unwrap())
                        .unwrap(),
                )
        });
    fsl_replay::ProductKeyMembershipProbe::reset();
    let result = check(&world, "Q", &forged);
    assert!(
        matches!(
            &result,
            Err(fsl_replay::ProbabilityDocumentError::MalformedMember(
                "values"
            )) | Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values"),
                }
            ))
        ),
        "the above-bound amount has no authored numeric magnitude: {result:?}"
    );
    assert_eq!(
        fsl_replay::ProductKeyMembershipProbe::checks(),
        0,
        "arbitrary saturation magnitude refuses before certificate membership"
    );
}

#[trace(
    "FR-1043-AC-8",
    "FR-1043-AC-9",
    "FR-202-AC-28",
    "FR-1042-AC-13",
    "FR-1042-AC-14"
)]
#[test]
fn mean_bound_policy_hints_constrain_search_and_absence_reconstructs_internal_choices() {
    let claims = claim(
        "Min",
        "every scheduler",
        "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
    ) + &claim(
        "Max",
        "every scheduler",
        "mean of (fraction holds(m.delivered) over [0,2]) <= rational(1,3)",
    );
    let world = World::new(&retry(&claims));
    let minimum = settle(&world, "Min", ModelCheckLimits::default());
    let maximum = settle(&world, "Max", ModelCheckLimits::default());
    let minimum = minimum
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let maximum = maximum
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let document = mean_bound(minimum, false, true);
    let mut bad_hint = document.clone();
    let opposite = mean_bound(maximum, true, true);
    let root = URL_SAFE_NO_PAD.encode(minimum.initial_key.as_bytes());
    let opposite = opposite["policy"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["state"] == root)
        .unwrap();
    let row = bad_hint["policy"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == root)
        .unwrap();
    assert_ne!(
        row["choice"], opposite["choice"],
        "a genuinely different enabled action"
    );
    row["choice"] = opposite["choice"].clone();
    let rejected = replay_mean_document(&world, minimum, &bad_hint);
    assert!(
        matches!(
            rejected,
            Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::InequalityFails,
                    ..
                }
            ))
        ),
        "a bad supplied hint must not fall back: {rejected:?}"
    );
    let mut nonexistent = document.clone();
    let hint = nonexistent["policy"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == root)
        .unwrap();
    let original = hint["choice"]["operation"].as_str().unwrap();
    let missing = original.replace("slow", "missing");
    assert_ne!(original, missing, "the hint must name an absent operation");
    hint["choice"]["operation"] = json!(missing);
    let rejected = replay_mean_document(&world, minimum, &nonexistent);
    assert!(
        matches!(
            rejected,
            Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::InequalityFails,
                    ..
                }
            ))
        ),
        "nonexistent hint: {rejected:?}"
    );
    let mut no_hint = document;
    no_hint.as_object_mut().unwrap().remove("policy");
    let mut offered = crate::state_probabilistic_replay::copy_witness(&world, minimum);
    offered.scheduler.clear();
    let accepted = replay_mean_document(&world, &offered, &no_hint);
    let Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(token)) = accepted else {
        panic!("{accepted:?}");
    };
    assert!(
        token
            .evidence()
            .scheduler
            .iter()
            .any(|(_, action)| matches!(
                action,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::TerminalStutter
                )
            )),
        "terminal-only choices must be inferred"
    );

    let mut model = retry(&claims);
    // Keep both post states enabled at later positions so a pending row can
    // retain a positive contribution from an earlier delivered state.
    model.body = model
        .body
        .replace("self.delivered = (lost = 1)", "true")
        .replace("not self.delivered", "true")
        .replace("terminal Done using v on M when { self.delivered };", "");
    let world = World::new(&model);
    let record = settle(&world, "Min", ModelCheckLimits::default());
    assert!(
        matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ),
        "{:?}",
        record.settlement
    );
    let evidence = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let mut offered = crate::state_probabilistic_replay::copy_witness(&world, evidence);
    let mut document = mean_bound(&offered, false, true);
    document.as_object_mut().unwrap().remove("policy");
    offered.scheduler.clear();
    let accepted = replay_mean_document(&world, &offered, &document);
    let Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(token)) = accepted else {
        panic!("{accepted:?}");
    };
    assert!(
        token
            .evidence()
            .scheduler
            .iter()
            .any(|(_, action)| matches!(
                action,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::PostState(_)
                )
            )),
        "genuine residual post-state choices must be inferred"
    );
    // Both residual outcomes contribute zero when the final departing source
    // is false. Their target keys define the canonical action tie break.
    let mut checked_tie = false;
    for (source, action) in &token.evidence().scheduler {
        let source: Value = serde_json::from_slice(source.as_bytes()).unwrap();
        if source[7].is_null() || source[5][1] != "1" || source[6][1] != "0" {
            continue;
        }
        let fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
            fsl_replay::ProductAction::PostState(target),
        ) = action
        else {
            continue;
        };
        let target_json: Value = serde_json::from_slice(target.as_bytes()).unwrap();
        let expected = document["values"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|row| {
                let other = key(row);
                other[7].is_null() && other[5] == target_json[5] && other[6] == target_json[6]
            })
            .map(|row| {
                URL_SAFE_NO_PAD
                    .decode(row["state"].as_str().unwrap())
                    .unwrap()
            })
            .min()
            .unwrap();
        assert_eq!(target.as_bytes(), expected);
        checked_tie = true;
    }
    assert!(
        checked_tie,
        "the fixture must exercise a real satisfying-action tie"
    );
    // This pending state's accumulated true contribution makes every
    // residual action strictly positive. Zero has no satisfying action.
    let pending = document["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| {
            let state = key(row);
            !state[7].is_null() && row["value"]["numerator"] != "0"
        })
        .expect("a genuine positive residual choice");
    pending["value"] = json!({"numerator":"0","denominator":"1"});
    let rejected = replay_mean_document(&world, &offered, &document);
    assert!(
        matches!(
            rejected,
            Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::InequalityFails,
                    ..
                }
            ))
        ),
        "{rejected:?}"
    );
}

#[trace("FR-1043-AC-9", "FR-202-AC-29")]
#[test]
fn valid_mean_bounds_on_the_threshold_and_wrong_bound_roles_are_rejected() {
    let world = World::new(&retry(
        &(claim(
            "Ge",
            "Steady",
            "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
        ) + &claim(
            "Le",
            "Steady",
            "mean of (fraction holds(m.delivered) over [0,2]) <= rational(2,5)",
        )),
    ));
    for (name, lower, value) in [
        ("Ge", false, json!({"numerator":"1","denominator":"2"})),
        ("Le", true, json!({"numerator":"2","denominator":"5"})),
    ] {
        let record = settle(&world, name, ModelCheckLimits::default());
        assert!(
            matches!(
                record.terminal().unwrap().value().native_value(),
                TerminalValue::Refuted
            ),
            "{:?}",
            record.settlement
        );
        let witness = record
            .probabilistic_counterexample
            .as_ref()
            .unwrap()
            .evidence();
        let mut document = mean_bound(witness, lower, false);
        let root = URL_SAFE_NO_PAD.encode(witness.initial_key.as_bytes());
        document["values"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["state"] == root)
            .unwrap()["value"] = value;
        let replay = replay_mean_document(&world, witness, &document);
        assert!(
            matches!(
                replay,
                Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::ThresholdMissed,
                        ..
                    }
                ))
            ),
            "a valid nonrefuting bound: {replay:?}"
        );
        let record = settle_mean_document(&world, name, &document);
        assert!(
            matches!(
                record.terminal().unwrap().value(),
                TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                    rule: CertificateRule::ThresholdMissed,
                    ..
                })
            ),
            "{:?}",
            record.settlement
        );
        assert!(
            record.probabilistic_counterexample.is_none() && record.exact_probabilistic.is_none()
        );
    }
    let world = World::new(&retry(
        &(claim(
            "Min",
            "every scheduler",
            "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
        ) + &claim(
            "Max",
            "every scheduler",
            "mean of (fraction holds(m.delivered) over [0,2]) <= rational(1,3)",
        )),
    ));
    for (name, correct_lower) in [("Min", false), ("Max", true)] {
        let record = settle(&world, name, ModelCheckLimits::default());
        let witness = record
            .probabilistic_counterexample
            .as_ref()
            .unwrap()
            .evidence();
        // Construct a valid bound for the opposite role, retaining complete
        // coverage and the ranks required by that role. Only its direction
        // is inappropriate for refuting this checked claim.
        let mut document: Value =
            serde_json::from_slice(witness.subsystem.as_ref().unwrap().as_bytes()).unwrap();
        let base = document["objective"].take();
        document["objective"] =
            json!({"profile":"filament.probability-objective/value-bounds/v1","base":base});
        document["kind"] = json!(if correct_lower { "upper" } else { "lower" });
        if correct_lower {
            document.as_object_mut().unwrap().remove("ranking");
        }
        let root = URL_SAFE_NO_PAD.encode(witness.initial_key.as_bytes());
        document["values"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["state"] == root)
            .unwrap()["value"] = if correct_lower {
            json!({"numerator":"1","denominator":"2"})
        } else {
            json!({"numerator":"1","denominator":"5"})
        };
        let replay = replay_mean_document(&world, witness, &document);
        assert!(
            matches!(
                replay,
                Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::Malformed,
                        at: fsl_replay::ProbabilityCertificateLocus::Member("kind")
                    }
                ))
            ),
            "wrong deciding bound role: {replay:?}"
        );
        let record = settle_mean_document(&world, name, &document);
        assert!(
            matches!(
                record.terminal().unwrap().value(),
                TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                    rule: CertificateRule::Malformed,
                    at,
                }) if matches!(at.as_locus(), CertificateLocus::CertificateMember(fsl_replay::CertificateMember::Kind))
            ),
            "{:?}",
            record.settlement
        );
        assert!(
            record.probabilistic_counterexample.is_none() && record.exact_probabilistic.is_none()
        );
    }
}

#[trace("FR-1043-AC-2", "FR-1043-AC-7", "FR-202-AC-10", "FR-202-AC-50")]
#[test]
fn residual_measure_paths_replay_one_positive_physical_draw_and_reject_wrong_posts() {
    let claims = claim(
        "Event",
        "every scheduler",
        "probability >= 0.5 [steps from holds(true) until holds(m.delivered) within 1 <= 1]",
    ) + &claim(
        "Quantile",
        "every scheduler",
        "quantile 0.5 of (steps from holds(true) until holds(m.delivered) within 1) <= 1",
    );
    let mut model = retry(&claims);
    model.body = model.body.replace("self.delivered = (lost = 1)", "true");
    let world = World::new(&model);
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let subject = world.checker();
    for name in ["Event", "Quantile"] {
        let record = settle(&world, name, ModelCheckLimits::default());
        assert!(
            matches!(
                record.terminal().unwrap().value().native_value(),
                TerminalValue::Refuted
            ),
            "{:?}",
            record.settlement
        );
        let token = record.probabilistic_counterexample.as_ref().unwrap();
        let witness = token.evidence();
        assert!(fixture_less(
            &ratio(1, 2),
            token.mass().expect("replayed path-set mass")
        ));
        assert!(witness.paths.iter().all(|path| path.steps.len() == 1
            && path.steps[0].draw.is_some()
            && path.steps[0].transition.is_some()));
        assert!(witness.scheduler.iter().any(|(key, action)| {
            let state: Value = serde_json::from_slice(key.as_bytes()).unwrap();
            !state[7].is_null()
                && matches!(
                    action,
                    fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                        fsl_replay::ProductAction::PostState(_)
                    )
                )
        }));
        let replay = |offered: &fsl_replay::ProbabilisticCounterexample| {
            subject.replay_witness(
                &offered.item,
                offered,
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                &Cancel::new(),
            )
        };
        let baseline = replay(witness);
        assert!(
            matches!(
                baseline,
                Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
            ),
            "{baseline:?}"
        );
        let mut forged = crate::state_probabilistic_replay::copy_witness(&world, witness);
        forged
            .scheduler
            .iter_mut()
            .find(|(_, action)| {
                matches!(
                    action,
                    fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                        fsl_replay::ProductAction::PostState(_)
                    )
                )
            })
            .unwrap()
            .1 = fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
            fsl_replay::ProductAction::PostState(witness.initial_key.clone()),
        );
        let rejected = replay(&forged);
        assert!(
            !matches!(
                rejected,
                Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
            ),
            "{rejected:?}"
        );
        let first = &witness.paths[0].steps[0];
        let original = system
            .state_key(
                &first.post,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .unwrap()
            .0;
        let alternate = system
            .actions(&witness.initial, &mut TestRoot::new().exec())
            .unwrap()
            .unwrap()
            .into_iter()
            .filter(|action| Some(&action.identity) == first.action.as_ref())
            .flat_map(|action| action.draws)
            .filter(|draw| {
                fsl_eval::simulation::model::same_values(&draw.random, first.draw.as_ref().unwrap())
            })
            .flat_map(|draw| draw.successors)
            .map(|(_, post)| post)
            .find(|post| {
                system
                    .state_key(
                        post,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec(),
                    )
                    .unwrap()
                    .0
                    != original
            })
            .expect("an actual alternative post-state");
        let mut forged = crate::state_probabilistic_replay::copy_witness(&world, witness);
        forged.paths[0].steps[0].post = alternate;
        let rejected = replay(&forged);
        assert!(
            !matches!(
                rejected,
                Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
            ),
            "{rejected:?}"
        );
    }
}

#[trace("FR-1043-AC-7", "FR-202-AC-26")]
#[test]
fn a_residual_undefined_measure_keeps_its_pending_policy_and_unadvanced_control() {
    let model = prob_world::tossed_coin("probabilistic Q using ev on M over (c:M::Coin) under every scheduler on origin { quantile 0.5 of (steps from holds(c.v = 0) until holds(c.v = 1) within 2) <= 1 }");
    let world = World::new(&model);
    let record = settle(&world, "Q", ModelCheckLimits::default());
    assert!(
        matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ),
        "{:?}",
        record.settlement
    );
    let token = record.probabilistic_counterexample.as_ref().unwrap();
    let undefined = token.undefined().unwrap();
    assert_eq!(undefined.evaluation.site.position, 1);
    assert_eq!(undefined.path.paths[0].steps.len(), 1);
    assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 2));
    assert!(undefined.path.scheduler.iter().any(|(_, action)| matches!(
        action,
        fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
            fsl_replay::ProductAction::PostState(_)
        )
    )));
    let subject = world.checker();
    let replay = |offered: &fsl_replay::ProbabilityUndefinedWitness| {
        subject.replay_undefined(
            &offered.path.item,
            offered,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        )
    };
    let baseline = replay(undefined);
    assert!(
        matches!(
            baseline,
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "{baseline:?}"
    );
    let mut wrong = super::copy_undefined_witness(&world, undefined);
    wrong
        .path
        .scheduler
        .iter_mut()
        .find(|(_, action)| {
            matches!(
                action,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::PostState(_)
                )
            )
        })
        .unwrap()
        .1 = fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
        fsl_replay::ProductAction::PostState(wrong.path.initial_key.clone()),
    );
    let rejected = replay(&wrong);
    assert!(
        !matches!(
            rejected,
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "{rejected:?}"
    );
}

#[trace("FR-202-AC-30", "FR-1043-AC-9")]
#[test]
fn a_slack_mean_bound_emits_the_checked_policy_and_refuses_the_old_optimizer_policy() {
    let world = World::new(&retry(&claim(
        "Q",
        "every scheduler",
        "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
    )));
    let record = settle(&world, "Q", ModelCheckLimits::default());
    let old = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let mut document = mean_bound(old, false, true);
    let root = URL_SAFE_NO_PAD.encode(old.initial_key.as_bytes());
    document["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == root)
        .unwrap()["value"] = json!({"numerator":"49","denominator":"100"});
    let hinted = document.clone();
    document["policy"]
        .as_array_mut()
        .unwrap()
        .retain(|row| row["state"] != root);
    let mismatch = replay_mean_document(&world, old, &document);
    assert!(
        matches!(mismatch, Ok(fsl_replay::ProbabilityWitnessReplay::Parity)),
        "{mismatch:?}"
    );
    let mut empty = crate::state_probabilistic_replay::copy_witness(&world, old);
    empty.scheduler.clear();
    let selected = replay_mean_document(&world, &empty, &document);
    let Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(selected)) = selected else {
        panic!("{selected:?}");
    };
    let selected_root = selected
        .evidence()
        .scheduler
        .iter()
        .find(|(key, _)| key == &old.initial_key)
        .unwrap();
    let old_root = old
        .scheduler
        .iter()
        .find(|(key, _)| key == &old.initial_key)
        .unwrap();
    assert_ne!(
        selected_root.1, old_root.1,
        "both actions must really satisfy the slack bound"
    );
    let accepted = replay_mean_document(&world, selected.evidence(), &document);
    assert!(
        matches!(
            accepted,
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "{accepted:?}"
    );
    let hint_accepted = replay_mean_document(&world, old, &hinted);
    assert!(
        matches!(
            hint_accepted,
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "{hint_accepted:?}"
    );
    let policy_witness = selected.evidence();
    let policy_world = &world;
    let bytes = serde_json::to_vec(&document).unwrap();
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
        RequestIndex::new(0),
        world.request("Q", ModelCheckLimits::default()),
        move |witness| {
            witness.scheduler =
                crate::state_probabilistic_replay::copy_witness(policy_world, policy_witness)
                    .scheduler;
            witness.subsystem = Some(Box::new(
                fsl_replay::subsystem_from_bytes(&bytes, document_limits(), &Cancel::new())
                    .unwrap(),
            ));
        },
        crate::route::value_limits(),
    );
    let result = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        matches!(
            result.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ),
        "{:?}",
        result.settlement
    );
    let evidence = result.probabilistic_counterexample.as_ref().unwrap();
    assert_eq!(evidence.evidence().scheduler, selected.evidence().scheduler);
    let wire = evidence.wire.as_ref().unwrap();
    let row = wire["scheduler"]["entries"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["state"]["key"] == root)
        .unwrap();
    assert!(
        row["choice"]["operation"].to_string().contains("fast"),
        "the wire must use the checked selection: {row}"
    );
    let mismatch = settle_mean_document(&world, "Q", &document);
    assert!(
        matches!(
            mismatch.terminal().unwrap().value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
        ),
        "{:?}",
        mismatch.settlement
    );
    assert!(mismatch.probabilistic_counterexample.is_none());
}

#[trace("FR-1043-AC-9", "FR-202-AC-29")]
#[test]
fn a_live_mean_bound_checker_limit_or_cancellation_cannot_produce_a_token() {
    let world = World::new(&retry(&claim(
        "Q",
        "Steady",
        "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
    )));
    let record = settle(&world, "Q", ModelCheckLimits::default());
    let evidence = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let mut offered = crate::state_probabilistic_replay::copy_witness(&world, evidence);
    let document = mean_bound(&offered, false, false);
    offered.subsystem = Some(Box::new(
        fsl_replay::subsystem_from_bytes(
            &serde_json::to_vec(&document).unwrap(),
            document_limits(),
            &Cancel::new(),
        )
        .unwrap(),
    ));
    let subject = world.checker();
    let replay = |limits: &fsl_analyze::exact_probabilistic::ExactProbLimits, cancel: &Cancel| {
        subject.replay_witness(&offered.item, &offered, limits, cancel)
    };
    let limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    let accepted = replay(&limits, &Cancel::new());
    assert!(
        matches!(
            accepted,
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "valid control: {accepted:?}"
    );
    let mut exhausted = limits;
    exhausted.model.limits.max_states = 1;
    let stopped = replay(&exhausted, &Cancel::new());
    assert!(
        matches!(
            stopped,
            Err(fsl_replay::ProbabilityWitnessError::Limit {
                limit: fsl_replay::ModelCheckLimit::ExactProbMaxStates,
                value: 1
            })
        ),
        "live checking limit: {stopped:?}"
    );
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let stopped = replay(&limits, &cancel);
    assert!(
        matches!(
            stopped,
            Err(fsl_replay::ProbabilityWitnessError::Graph(
                fsl_replay::ExactProbabilityGraphError::Cancelled(CancelCause::Deadline)
            ))
        ),
        "{stopped:?}"
    );
}

#[trace("TC-3152", "FR-1043-AC-11", "FSpec-FR-411-AC-12", "FSpec-FR-413-AC-7")]
#[test]
fn a_zero_reward_fraction_replays_the_undefined_fraction_value() {
    let source = "probabilistic Q using ev on M over (c:M::Coin) under Even on origin { mean of (fraction holds(c.v = 0) over [0,0] weighted by R) >= rational(1,2) }";
    let mut model = prob_world::coin(source);
    model.body += "\nreward R on Coin::drop = 0;\n";
    let world = World::new(&model);
    let record = settle(&world, "Q", ModelCheckLimits::default());
    assert!(matches!(
        record.terminal().unwrap().value().native_value(),
        TerminalValue::Refuted
    ));

    let token = record.probabilistic_counterexample.as_ref().unwrap();
    let undefined = token.undefined().expect("replayed FractionValue");
    assert_eq!(undefined.evaluation.site.position, 1);
    assert_eq!(
        undefined.evaluation.site.locus,
        fsl_replay::UndefinedLocus::FractionValue
    );
    assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 2));
    assert_eq!(undefined.path.paths[0].steps.len(), 1);
    let context: Value = serde_json::from_slice(undefined.product_state.as_bytes()).unwrap();
    assert_eq!(context[5], json!(["fraction", "1", "collecting"]));
    assert_eq!(context[6][0], "weighted-fraction");
    assert_eq!(context[6][3], json!(["0", "1"]));
    assert_eq!(context[6][4], json!(["0", "1"]));
    assert_eq!(
        token.wire.as_ref().unwrap()["evidence"]["undefined"]["cause"],
        "division-by-zero"
    );

    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let subject = world.checker();
    let post = &undefined.path.paths[0].steps[0].post;
    let readings = system
        .state_predicates(
            post,
            &[(
                match &world.claim("Q").form() {
                    filament_checked::model::probabilistic::ProbForm::MeanOfFraction {
                        fraction,
                        ..
                    } => fraction.predicate(),
                    _ => unreachable!(),
                },
                undefined.path.binding.as_ref(),
            )],
            &mut TestRoot::new().exec(),
        )
        .unwrap();
    assert!(matches!(
        readings.as_slice(),
        [fsl_eval::simulation::model::PredicateReading::Undefined { .. }]
    ));
    let replay = subject.replay_undefined(
        &undefined.path.item,
        undefined,
        &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(matches!(
        replay,
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
    ));
}

#[trace(
    "FR-1043-AC-11",
    "FR-202-AC-26",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7"
)]
#[test]
fn zero_weight_fraction_replays_its_tentative_value_before_an_outside_window_predicate() {
    for scheduler in ["Even", "every scheduler"] {
        let source = format!("probabilistic Q using ev on M over (c:M::Coin) under {scheduler} on origin {{ mean of (fraction holds(c.v = 0) over [0,0] weighted by duration) >= rational(1,2) }}");
        let mut model = prob_world::coin(&source);
        model.body += "\nreward duration on Coin::drop = 0;\n";
        let world = World::new(&model);
        let record = settle(&world, "Q", ModelCheckLimits::default());
        assert!(
            matches!(
                record.terminal().unwrap().value().native_value(),
                TerminalValue::Refuted
            ),
            "{:?}",
            record.settlement
        );
        let token = record.probabilistic_counterexample.as_ref().unwrap();
        let undefined = token
            .undefined()
            .expect("the value's own undefined evidence");
        assert_eq!(undefined.evaluation.site.position, 1);
        assert_eq!(
            undefined.evaluation.site.locus,
            fsl_replay::UndefinedLocus::FractionValue
        );
        assert_eq!(undefined.path.paths[0].steps.len(), 1);
        assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 2));
        let context: Value = serde_json::from_slice(undefined.product_state.as_bytes()).unwrap();
        assert_eq!(context[5], json!(["fraction", "1", "collecting"]));
        assert_eq!(context[6][0], "weighted-fraction");
        assert_eq!(context[6][3], json!(["0", "1"]));
        assert_eq!(context[6][4], json!(["0", "1"]));
        let wire = token.wire.as_ref().unwrap();
        assert_eq!(wire["evidence"]["undefined"]["cause"], "division-by-zero");
        let system =
            ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
        let subject = world.checker();
        let post = &undefined.path.paths[0].steps[0].post;
        let readings = system
            .state_predicates(
                post,
                &[(
                    match &world.claim("Q").form() {
                        filament_checked::model::probabilistic::ProbForm::MeanOfFraction {
                            fraction,
                            ..
                        } => fraction.predicate(),
                        _ => unreachable!(),
                    },
                    undefined.path.binding.as_ref(),
                )],
                &mut TestRoot::new().exec(),
            )
            .unwrap();
        assert!(
            matches!(
                readings.as_slice(),
                [fsl_eval::simulation::model::PredicateReading::Undefined { .. }]
            ),
            "the actual outside-window object must really be absent: {readings:?}"
        );
        let replay = |offered: &fsl_replay::ProbabilityUndefinedWitness| {
            subject.replay_undefined(
                &offered.path.item,
                offered,
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                &Cancel::new(),
            )
        };
        let baseline = replay(undefined);
        assert!(
            matches!(
                baseline,
                Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
            ),
            "{baseline:?}"
        );
        let mut wrong = super::copy_undefined_witness(&world, undefined);
        wrong.evaluation.site.locus =
            fsl_replay::UndefinedLocus::ClaimPredicate(fsl_replay::ClaimPredicate::Target);
        let rejected = replay(&wrong);
        assert!(
            matches!(rejected, Ok(fsl_replay::ProbabilityWitnessReplay::Parity)),
            "{rejected:?}"
        );
        let mut wrong = super::copy_undefined_witness(&world, undefined);
        wrong.evaluation.site.position = 0;
        let rejected = replay(&wrong);
        assert!(
            matches!(rejected, Ok(fsl_replay::ProbabilityWitnessReplay::Parity)),
            "{rejected:?}"
        );
        for forged in [
            {
                let mut key = context.clone();
                key[5] = json!(["fraction", "0", "complete"]);
                key
            },
            {
                let mut key = context.clone();
                key[6][3] = json!({"numerator":"1","denominator":"1"});
                key
            },
        ] {
            let mut wrong = super::copy_undefined_witness(&world, undefined);
            wrong.product_state =
                ProbabilityProductKey::from_canonical_bytes(serde_json::to_vec(&forged).unwrap());
            let rejected = replay(&wrong);
            assert!(
                matches!(rejected, Ok(fsl_replay::ProbabilityWitnessReplay::Parity)),
                "{rejected:?}"
            );
        }
        let mut wrong = super::copy_undefined_witness(&world, undefined);
        wrong.evaluation.cause = fsl_eval::temporal::UndefinedCause::Family(
            filament_semantic_value::catalog::UndefinedRecord {
                reason: filament_semantic_value::catalog::UndefinedReason::AbsentKey,
                fields: std::collections::BTreeMap::new(),
            },
        );
        let rejected = replay(&wrong);
        assert!(
            matches!(rejected, Ok(fsl_replay::ProbabilityWitnessReplay::Parity)),
            "{rejected:?}"
        );
        let mut positive = model;
        positive.body = positive.body.replace(
            "reward duration on Coin::drop = 0",
            "reward duration on Coin::drop = 1",
        );
        let positive = World::new(&positive);
        proof(&positive, "Q", ratio(1, 1));
    }
}

/// A skipped finite object domain does not skip the reward's mandatory
/// typing/definedness and parameter-only-context contracts.
#[trace("FR-185-AC-4")]
#[test]
fn object_parameter_reward_candidates_are_checked_before_runtime() {
    use filament_exact::IllTypedCause;
    use fsl_semantics::check::{CheckCause, Obligation};
    let source = |expression: &str| {
        let mut model = retry(&claim("Q", "Steady", "probability >= 0.5 [accumulate duration from holds(true) until holds(m.delivered) within 2 <= 1]"));
        model
            .operations
            .iter_mut()
            .find(|operation| operation.name == "fast")
            .unwrap()
            .parameters
            .push(("peer", "ix://test/retry/Msg".into()));
        model.body += &format!("\nreward duration on Msg::fast = {expression};\n");
        model
    };
    for (expression, expected) in [
        ("if peer = peer then 1 mod 0 else 0", 0),
        ("if peer.delivered then 1 else 0", 1),
        ("if deref(peer).delivered then 1 else 0", 2),
    ] {
        let Err(refusals) = World::try_new(&source(expression)) else {
            panic!("must refuse before runtime: {expression}");
        };
        assert!(
            refusals.iter().any(|refusal| match expected {
                0 => matches!(
                    refusal.cause.as_ref(),
                    CheckCause::Unproved(Obligation::Nonzero)
                ),
                1 => matches!(
                    refusal.cause.as_ref(),
                    CheckCause::IllTyped(IllTypedCause::TypeMismatch)
                ),
                _ => refusal.cause.cause() == Some("state-read-in-reward"),
            }),
            "{expression}: {refusals:?}"
        );
    }
    let admitted = World::new(&source("if peer = peer then 1 else 0"));
    let system =
        ModelSystem::new(admitted.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let actions = system
        .actions(&initial, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap();
    assert!(!actions.is_empty());
    assert!(actions.iter().flat_map(|action| &action.draws).any(|draw| draw.rewards.iter().any(|(reward, value)| reward.as_str() == "duration" && matches!(value, filament_exact::Value::Integer(value) if value == &fixture_integer_value(1)))));
}

#[trace("TC-3152", "FR-1043-AC-1", "FR-203-AC-12")]
#[test]
fn mixed_initial_quantile_settles_only_activating_initial_one() {
    let model = retry(&claim("Mixed", "Steady", "quantile 0.5 of (steps from holds(not m.delivered) until holds(m.delivered) within 4) <= 2"));
    let world = World::with_initials(
        &model,
        &[
            json!({"delivered":{"boolean":true}}),
            json!({"delivered":{"boolean":false}}),
        ],
    );
    let record = settle(&world, "Mixed", ModelCheckLimits::default());
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("{:?}", record.settlement));
    let TerminalValue::Proved {
        basis: fsl_replay::ProofBasis::ExactValue { value, entries, .. },
        ..
    } = terminal.value()
    else {
        panic!("expected checked numeric proof, got {:?}", terminal.value());
    };
    assert_eq!(value.value(), &ratio(3, 4));
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].initial, 1);
    let document: Value =
        serde_json::from_slice(terminal.exact_certificate_document().unwrap()).unwrap();
    let accepted = check(&world, "Mixed", &document).unwrap();
    let ExactProbabilityCertificateCheck::Accepted(accepted) = accepted else {
        panic!("{accepted:?}");
    };
    assert_eq!(accepted.value(), &ratio(3, 4));
    // Settle the real acceptance, including the inactive initial. A supplied
    // extremum must agree with the independent coverage.
    let checked = ExactProbabilityCertificateCheck::Accepted(accepted);
    let fixture = FixtureContext::new();
    let settle_checked = |extremum| {
        fsl_replay::TerminalRecord::proved_by_exact_certificate(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-5"),
            &checked,
            extremum,
            None,
            &fixture.exec(),
        )
        .expect("bounded settlement")
    };
    assert!(settle_checked(None).is_some());
    assert!(settle_checked(Some(fsl_replay::Extremum::Min)).is_none());
    // Total certificate coverage still includes the nonactivating initial.
    let mut forged = document;
    for part in ["numerator", "denominator"] {
        let rows = forged["conditional"][part]["values"]
            .as_array_mut()
            .unwrap();
        let old = rows.len();
        rows.retain(|row| key(row)[5][2] != "inactive");
        assert!(
            rows.len() < old,
            "fixture must contain nonactivating control keys"
        );
    }
    let rejected = check(&world, "Mixed", &forged);
    assert!(
        matches!(rejected, Ok(ExactProbabilityCertificateCheck::Rejected(_))),
        "{rejected:?}"
    );
}

#[trace("TC-3152", "FR-1043-AC-8", "FR-1043-AC-9", "FR-202-AC-28")]
#[test]
fn terminal_initial_undecided_fraction_synthesizes_stutter_without_a_hint() {
    let claims = claim(
        "Min",
        "every scheduler",
        "mean of (fraction holds(false) over [0,2]) >= rational(1,2)",
    ) + &claim(
        "Max",
        "every scheduler",
        "mean of (fraction holds(false) over [0,2]) <= rational(1,4)",
    );
    let mut model = retry(&claims);
    model.initial = json!({"delivered":{"boolean":true}});
    let world = World::new(&model);
    let record = settle(&world, "Min", ModelCheckLimits::default());
    assert!(matches!(
        record.terminal().unwrap().value().native_value(),
        TerminalValue::Refuted
    ));
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let root: Value = serde_json::from_slice(witness.initial_key.as_bytes()).unwrap();
    assert_eq!(root[5], json!(["fraction", "3", "collecting"]));
    let mut upper = mean_bound(witness, false, true);
    upper.as_object_mut().unwrap().remove("policy");
    assert!(upper["values"]
        .as_array()
        .unwrap()
        .iter()
        .all(|row| row["value"] == json!({"numerator":"0","denominator":"1"})));
    let mut no_policy = crate::state_probabilistic_replay::copy_witness(&world, witness);
    no_policy.scheduler.clear();
    let replay = replay_mean_document(&world, &no_policy, &upper);
    let Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(token)) = replay else {
        panic!("{replay:?}");
    };
    assert!(token
        .evidence()
        .scheduler
        .iter()
        .any(|(key, action)| key == &witness.initial_key
            && matches!(
                action,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::TerminalStutter
                )
            )));

    // Lower(Maximum)=0 satisfies every local inequality/rank condition. At
    // an admitted positive threshold it cannot strictly refute the claim.
    let mut lower = proof(&world, "Max", ratio(0, 1));
    let base = lower["objective"].take();
    lower["objective"] =
        json!({"profile":"filament.probability-objective/value-bounds/v1", "base":base});
    lower["kind"] = json!("lower");
    lower.as_object_mut().unwrap().remove("policy");
    no_policy.item = claim_identity(world.claim("Max")).unwrap();
    let rejected = replay_mean_document(&world, &no_policy, &lower);
    assert!(
        matches!(
            rejected,
            Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::ThresholdMissed,
                    ..
                }
            ))
        ),
        "valid local Lowermax0 below the positive threshold: {rejected:?}"
    );
}

#[trace("TC-3152", "FR-1043-AC-9", "FR-202-AC-28")]
#[test]
fn a_partial_lower_expands_only_named_states_and_their_immediate_successors() {
    let world = World::new(&retry(&claim(
        "Q",
        "every scheduler",
        "mean of (fraction holds(m.delivered) over [0,2]) <= rational(1,4)",
    )));
    let baseline = settle(&world, "Q", ModelCheckLimits::default());
    assert!(matches!(
        baseline.terminal().unwrap().value().native_value(),
        TerminalValue::Refuted
    ));
    let evidence = baseline
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let mut offered = crate::state_probabilistic_replay::copy_witness(&world, evidence);
    let full: Value =
        serde_json::from_slice(offered.subsystem.as_ref().unwrap().as_bytes()).unwrap();
    let mut document = mean_bound(&offered, true, true);
    let root = URL_SAFE_NO_PAD.encode(offered.initial_key.as_bytes());
    document["values"].as_array_mut().unwrap().retain(|row| {
        row["state"] == root || row["value"] == json!({"numerator":"2","denominator":"3"})
    });
    document["values"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == root)
        .unwrap()["value"] = json!({"numerator":"1","denominator":"3"});
    let named = document["values"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row["state"].clone())
        .collect::<Vec<_>>();
    document["ranking"]
        .as_array_mut()
        .unwrap()
        .retain(|row| named.contains(&row["state"]));
    document.as_object_mut().unwrap().remove("policy");
    let cap = named.len() + 1;
    assert!(
        full["values"].as_array().unwrap().len() > cap,
        "the complete graph must exceed the partial frontier"
    );
    offered.scheduler.clear();
    offered.subsystem = Some(Box::new(
        fsl_replay::subsystem_from_bytes(
            &serde_json::to_vec(&document).unwrap(),
            document_limits(),
            &Cancel::new(),
        )
        .unwrap(),
    ));
    let mut limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    limits.model.limits.max_states = cap;
    let subject = world.checker();
    let accepted = subject.replay_witness(&offered.item, &offered, &limits, &Cancel::new());
    assert!(
        matches!(
            accepted,
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "named plus immediate frontier fits cap{cap}: {accepted:?}"
    );
}

#[trace("TC-3152", "FR-1043-AC-7", "FR-203-AC-11")]
#[test]
fn measure_and_vacuity_limits_settle_incomplete_without_certification() {
    let world = World::new(&retry(
        &(claim(
            "Mean",
            "every scheduler",
            "mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)",
        ) + &claim(
            "Vacuous",
            "Steady",
            "quantile 0.9 of (steps from holds(false) until holds(m.delivered) within 4) <= 2",
        )),
    ));
    let engines = Engines::fsl().unwrap();
    for (name, rational) in [("Mean", true), ("Mean", false), ("Vacuous", false)] {
        let mut request = world.request(name, ModelCheckLimits::default());
        let (limit, value) = if rational {
            request.limits.max_rational_bits = 3;
            (ModelCheckLimit::ExactProbMaxRationalBits, 3)
        } else {
            request.limits.model.limits.max_states = 1;
            (ModelCheckLimit::ExactProbMaxStates, 1)
        };
        let record = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &engines,
                vec![exact_probabilistic_item(
                    RequestIndex::new(0),
                    request,
                    crate::route::value_limits(),
                )],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        let terminal = record
            .terminal()
            .unwrap_or_else(|| panic!("{name}: {:?}", record.settlement));
        assert!(
            matches!(
                terminal.value().native_value(),
                TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                    if stop.setting == Some(limit.setting()) && stop.bound == Some(value)
            ),
            "{name}: {:?}",
            record.settlement
        );
        assert!(terminal.exact_certificate_document().is_none());
        assert!(
            record.exact_probabilistic.is_none() && record.probabilistic_counterexample.is_none()
        );
    }
}

#[trace("FR-1043-AC-10", "FR-203-AC-11")]
#[test]
fn vacuity_cancellation_retains_its_typed_cause() {
    let world = World::new(&retry(&claim(
        "Q",
        "Steady",
        "quantile 0.9 of (steps from holds(false) until holds(m.delivered) within 4) <= 2",
    )));
    let engines = Engines::fsl().unwrap();
    let run = |cancel: &Cancel| {
        {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![exact_probabilistic_item(
                    RequestIndex::new(0),
                    world.request("Q", ModelCheckLimits::default()),
                    crate::route::value_limits(),
                )],
                cancel,
                &crate::route::TestRoot::with_cancel(cancel).exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0)
    };
    let control = run(&Cancel::new());
    assert!(matches!(
        control.terminal().unwrap().value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified
        }
    ));
    let fixture = FixtureContext::new().with_deadline();
    let stopped = run(fixture.bounds().cancel());
    let terminal = stopped
        .terminal()
        .unwrap_or_else(|| panic!("{:?}", stopped.settlement));
    assert!(
        matches!(
            terminal.value().native_value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
        ),
        "{:?}",
        stopped.settlement
    );
    assert!(terminal.exact_certificate_document().is_none());
    assert!(
        stopped.exact_probabilistic.is_none() && stopped.probabilistic_counterexample.is_none()
    );
}

#[trace("TC-3152", "FR-1043-AC-9", "FR-202-AC-28")]
#[test]
fn partial_lower_restores_detached_terminal_undecided_and_pending_rows() {
    fn sort_rows(document: &mut Value) {
        for member in ["values", "ranking"] {
            document[member]
                .as_array_mut()
                .unwrap()
                .sort_by_cached_key(|row| {
                    URL_SAFE_NO_PAD
                        .decode(row["state"].as_str().unwrap())
                        .unwrap()
                });
        }
    }
    fn rekey(document: &mut Value, old: &Value, changed: &Value) {
        let state =
            json!(URL_SAFE_NO_PAD.encode(fsl_foundation::canonical_json::encode(changed).unwrap()));
        for member in ["values", "ranking"] {
            document[member]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|row| &row["state"] == old)
                .unwrap()["state"] = state.clone();
        }
        sort_rows(document);
    }
    for residual in [false, true] {
        let mut model = retry(&claim(
            "Q",
            "every scheduler",
            "mean of (fraction holds(m.delivered) over [0,2]) <= rational(1,4)",
        ));
        if residual {
            model.body = model.body.replace("self.delivered = (lost = 1)", "true");
        }
        let world = World::new(&model);
        let baseline = settle(&world, "Q", ModelCheckLimits::default());
        assert!(matches!(
            baseline.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ));
        let evidence = baseline
            .probabilistic_counterexample
            .as_ref()
            .unwrap()
            .evidence();
        let mut offered = crate::state_probabilistic_replay::copy_witness(&world, evidence);
        let full: Value =
            serde_json::from_slice(offered.subsystem.as_ref().unwrap().as_bytes()).unwrap();
        let root = json!(URL_SAFE_NO_PAD.encode(offered.initial_key.as_bytes()));
        let initial: Value = serde_json::from_slice(offered.initial_key.as_bytes()).unwrap();
        let mut partial = mean_bound(&offered, true, true);
        if !residual {
            partial["values"].as_array_mut().unwrap().retain(|row| {
                row["state"] == root || row["value"] == json!({"numerator":"2","denominator":"3"})
            });
            partial["values"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|row| row["state"] == root)
                .unwrap()["value"] = json!({"numerator":"1","denominator":"3"});
        }
        let named = partial["values"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["state"].clone())
            .collect::<Vec<_>>();
        partial["ranking"]
            .as_array_mut()
            .unwrap()
            .retain(|row| named.contains(&row["state"]));
        partial.as_object_mut().unwrap().remove("policy");
        offered.scheduler.clear();
        for remaining in if residual { vec![1] } else { vec![0, 1] } {
            let detached = full["values"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| {
                    let state = key(row);
                    state[4] == initial[4]
                        && state[5][1] == json!(remaining.to_string())
                        && state[6]
                            == json!([
                                "count-fraction",
                                "0",
                                if remaining == 0 { "3" } else { "2" }
                            ])
                        && state[7].is_null() != residual
                })
                .expect("a genuine all-fail row behind an omitted intermediate");
            assert!(!named.contains(&detached["state"]));
            assert_eq!(
                detached["value"],
                json!({"numerator":"0","denominator":"1"})
            );
            let rank = full["ranking"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["state"] == detached["state"])
                .unwrap();
            let mut document = partial.clone();
            document["values"]
                .as_array_mut()
                .unwrap()
                .push(detached.clone());
            document["ranking"]
                .as_array_mut()
                .unwrap()
                .push(rank.clone());
            sort_rows(&mut document);
            let replay = replay_mean_document(&world, &offered, &document);
            let Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(token)) = replay else {
                panic!("detached remaining{remaining}/residual{residual}: {replay:?}");
            };
            if remaining > 0 {
                let detached_key = URL_SAFE_NO_PAD
                    .decode(detached["state"].as_str().unwrap())
                    .unwrap();
                let (_, action) = token
                    .evidence()
                    .scheduler
                    .iter()
                    .find(|(key, _)| key.as_bytes() == detached_key)
                    .expect("the independently checked detached state's selection is retained");
                if residual {
                    assert!(matches!(
                        action,
                        fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                            fsl_replay::ProductAction::PostState(_)
                        )
                    ));
                }
            }
            for mutation in 0..if residual { 3 } else { 2 } {
                let mut forged = document.clone();
                let mut changed = key(detached);
                match mutation {
                    0 => {
                        changed[4][1]["semantic"]["entries"][0]["value"]["entries"][0]["key"]
                            ["identity"] = json!("outside-universe")
                    }
                    1 => changed[5][1] = json!("4"),
                    _ => changed[7][2][0] = json!({"type":"integer","value":"99"}),
                }
                rekey(&mut forged, &detached["state"], &changed);
                let rejected = replay_mean_document(&world, &offered, &forged);
                assert!(
                    matches!(
                        rejected,
                        Err(fsl_replay::ProbabilityWitnessError::CertificateRejected(
                            ProbabilityCertificateRejection {
                                rule: ProbabilityCertificateRule::Malformed,
                                at: ProbabilityCertificateLocus::Member("values")
                            }
                        ))
                    ),
                    "forged detached key/control/draw{mutation}: {rejected:?}"
                );
            }
        }
    }
}

/// A restored state (named by a partial lower) and an anchored state with the
/// same canonical bytes expand independently: restoring supplies no anchor, so
/// a violated invariant at those bytes refuses the restored expansion even
/// after the anchored one has been expanded.
#[trace("TC-3152", "FR-1043-AC-9")]
#[test]
fn a_restored_named_state_is_not_expanded_from_an_anchored_state_with_equal_bytes() {
    let mut model = retry(&claim(
        "Q",
        "every scheduler",
        "mean of (fraction holds(m.delivered) over [0,2]) <= rational(1,4)",
    ));
    model
        .body
        .push_str("invariant Seen using v on M::Msg at current { self.delivered }\n");
    let world = World::new(&model);
    let baseline = settle(&world, "Q", ModelCheckLimits::default());
    assert!(matches!(
        baseline.terminal().unwrap().value().native_value(),
        TerminalValue::Refuted
    ));
    let evidence = baseline
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    let mut offered = crate::state_probabilistic_replay::copy_witness(&world, evidence);
    let full: Value =
        serde_json::from_slice(offered.subsystem.as_ref().unwrap().as_bytes()).unwrap();
    let initial: Value = serde_json::from_slice(offered.initial_key.as_bytes()).unwrap();
    let mut document = mean_bound(&offered, true, true);
    let root = URL_SAFE_NO_PAD.encode(offered.initial_key.as_bytes());
    // The restored state: the initial bytes again, one step later.
    document["values"].as_array_mut().unwrap().retain(|row| {
        let state = key(row);
        row["state"] == root || (state[4] == initial[4] && state[5][1] == "2")
    });
    let named = document["values"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row["state"].clone())
        .collect::<Vec<_>>();
    assert_eq!(
        named.len(),
        2,
        "the root and one restored equal-bytes state"
    );
    document["ranking"]
        .as_array_mut()
        .unwrap()
        .retain(|row| named.contains(&row["state"]));
    document.as_object_mut().unwrap().remove("policy");
    assert!(full["values"].as_array().unwrap().len() > named.len());
    offered.scheduler.clear();
    offered.subsystem = Some(Box::new(
        fsl_replay::subsystem_from_bytes(
            &serde_json::to_vec(&document).unwrap(),
            document_limits(),
            &Cancel::new(),
        )
        .unwrap(),
    ));
    let subject = world.checker();
    let replayed = subject.replay_witness(
        &offered.item,
        &offered,
        &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        &Cancel::new(),
    );
    let Err(fsl_replay::ProbabilityWitnessError::Build(issue)) = replayed else {
        panic!("the restored equal-bytes state must refuse its expansion: {replayed:?}");
    };
    let fsl_replay::ExactProbBuildIssue::Expansion(stop) = *issue else {
        panic!("expected an expansion refusal: {issue:?}");
    };
    assert!(matches!(
        stop,
        fsl_eval::simulation::ExpansionFailure::Fault(cause)
            if cause == filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                "missing-required-artifact"
            )
    ));
}

/// FR-1043 "Objective", read by hand for AC-3's `quantile 0.6 of (…) >= 2`
/// under every scheduler: a `steps` measure over window 4, no reward, the
/// `>= c` quantile's comparison `"lt"` at threshold 2, level `3/5` for the
/// `shifted` payoff, the maximum, and no fairness record. The producer's
/// objective is that one; the checker, deriving its own, accepts the
/// settled proof carrying it and refuses objective mismatch when the
/// comparison is flipped or the threshold moved.
#[trace("TC-3152", "FR-1043-AC-3", "FR-1043-AC-7")]
#[test]
fn the_producer_objective_is_the_hand_read_objective_the_checker_derives() {
    use fsl_eval::probabilistic::MeasureComparison;
    let world = World::new(&retry(&claim(
        "Q",
        "every scheduler",
        &format!("quantile 0.6 of ({}) >= 2", steps()),
    )));
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let produced = objective(
        &system,
        world.claim("Q"),
        fsl_replay::MeasurePayoffKind::Shifted,
    );
    let expected = || fsl_replay::MeasureObjective {
        kind: "steps",
        window: 4,
        reward: None,
        comparison: Some(MeasureComparison::Lt),
        threshold: Some(ratio(2, 1)),
        level: Some(ratio(3, 5)),
        optimization: fsl_replay::ProbabilityObjective::Maximum,
        fairness: Vec::new(),
        timed: None,
    };
    assert_eq!(produced, expected());
    // The satisfied and activated parts write no level; activated no
    // comparison either.
    let satisfied = objective(
        &system,
        world.claim("Q"),
        fsl_replay::MeasurePayoffKind::Satisfied,
    );
    assert_eq!(
        (satisfied.comparison, satisfied.level),
        (Some(MeasureComparison::Lt), None)
    );
    let activated = objective(
        &system,
        world.claim("Q"),
        fsl_replay::MeasurePayoffKind::Activated,
    );
    assert_eq!((activated.comparison, activated.threshold), (None, None));

    let record = settle(&world, "Q", ModelCheckLimits::default());
    let terminal = record.terminal().unwrap();
    assert!(
        matches!(terminal.value(), TerminalValue::Proved { .. }),
        "{:?}",
        terminal.value()
    );
    let bytes = terminal.exact_certificate_document().unwrap();
    let accepted: Value = serde_json::from_slice(bytes).unwrap();
    assert_eq!(accepted["objective"]["payoff"], "shifted");
    assert_eq!(accepted["objective"]["optimization"], "maximum");
    assert_eq!(accepted["objective"]["measure"]["kind"], "steps");
    assert_eq!(accepted["objective"]["measure"]["comparison"], "lt");
    assert_eq!(accepted["objective"]["measure"]["window"], 4);
    let document =
        fsl_replay::read_measure_probability_certificate(bytes, document_limits(), &Cancel::new())
            .unwrap();
    let item = claim_identity(world.claim("Q")).unwrap();
    for changed in [
        fsl_replay::MeasureObjective {
            comparison: Some(MeasureComparison::Ge),
            ..expected()
        },
        fsl_replay::MeasureObjective {
            threshold: Some(ratio(3, 1)),
            ..expected()
        },
    ] {
        let forged = fsl_replay::assemble_measure_probability_document(
            item.clone(),
            fsl_replay::MeasurePayoffKind::Shifted,
            document
                .values
                .iter()
                .map(|row| fsl_replay::ExactProbabilityValue {
                    state: row.state.clone(),
                    value: row.value.fixture_copy(),
                })
                .collect(),
            document.ranking.clone(),
            changed,
            false,
        );
        let forged: Value = serde_json::from_slice(
            &fsl_replay::write_measure_probability_certificate(
                &forged,
                document_limits(),
                &Cancel::new(),
            )
            .unwrap(),
        )
        .unwrap();
        let checked = check(&world, "Q", &forged);
        assert!(
            matches!(
                checked,
                Err(fsl_replay::ProbabilityDocumentError::ObjectiveMismatch)
            ),
            "{checked:?}"
        );
    }
}

/// FR-1043 "Product and payoff": every rank of AC-1's accepted workload
/// numerator is its key's `remaining` count while the measure is
/// `inactive` or `active`, and 0 once decided; the producer's rank of each
/// key's control is that count too.
#[trace("TC-3152", "FR-1043-AC-1")]
#[test]
fn every_accepted_rank_is_the_remaining_count_of_an_undecided_key() {
    let world = World::new(&retry(&claim(
        "Q",
        "Steady",
        &format!("quantile 0.5 of ({}) <= 2", steps()),
    )));
    let doc = proof(&world, "Q", ratio(3, 4));
    let numerator = &doc["conditional"]["numerator"];
    let rows = numerator["ranking"].as_array().unwrap();
    assert!(!rows.is_empty());
    for row in rows {
        let control = &key(row)[5];
        let remaining: u64 = control[1].as_str().unwrap().parse().unwrap();
        let hand = match control[2].as_str().unwrap() {
            "inactive" | "active" => remaining,
            _ => 0,
        };
        assert_eq!(row["rank"], hand, "{row}");
        let phase = match control[2].as_str().unwrap() {
            "inactive" => fsl_eval::probabilistic::MeasurePhase::Inactive,
            "active" => fsl_eval::probabilistic::MeasurePhase::Active,
            "complete" => fsl_eval::probabilistic::MeasurePhase::Complete,
            "censored" => fsl_eval::probabilistic::MeasurePhase::Censored,
            _ => fsl_eval::probabilistic::MeasurePhase::Unactivated,
        };
        assert_eq!(
            fsl_analyze::analyze::measure_rank(fsl_eval::probabilistic::MonitorState::Measure {
                remaining,
                phase
            })
            .unwrap(),
            hand
        );
    }
}
