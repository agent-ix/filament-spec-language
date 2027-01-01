// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3683 F3: hand-derived D1 and D2 measures over a timed subject.

use super::*;
use fsl_replay::DigitalProductKeyRead as _;

fn send(claim: &str) -> crate::timed_world::World {
    window_world(2, Some(10), COSTS, claim)
}

#[trace("TC-709", "FR-204-AC-55")]
#[test]
fn d1a_step_horizon_includes_the_endpoint_position() {
    let (word, value) = exact_settled(&send(
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]",
    ));
    assert_eq!((word.as_str(), value), ("proved", Some(ratio(1, 1))));
}

#[trace("TC-709", "FR-204-AC-55")]
#[test]
fn d1b_step_horizon_censors_before_the_until_predicate() {
    let (word, value) = exact_settled(&send(
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 1 ms <= 2]",
    ));
    assert_eq!((word.as_str(), value), ("refuted", Some(ratio(0, 1))));
}

#[trace("TC-709", "FR-204-AC-55")]
#[test]
fn d1c_step_horizon_fraction_uses_the_position_weights() {
    let (word, value) = exact_settled(&send(
        "mean of (fraction holds(c.phase = 1) over [0, 12 ms] weighted by cost) <= 0.25",
    ));
    assert_eq!((word.as_str(), value), ("refuted", Some(ratio(3, 4))));
}

#[trace("TC-709", "FR-204-AC-56")]
#[test]
fn d2a_timed_quantile_conditions_on_activation() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms) <= 2",
    ));
    assert_eq!((word.as_str(), value), ("proved", Some(ratio(1, 1))));
}

#[trace(
    "TC-709",
    "FR-203-AC-42",
    "FR-204-AC-56",
    "FR-1043-AC-1",
    "FR-1043-AC-4"
)]
#[test]
fn ordinary_given_timed_quantiles_settle_exact_conditioned_values() {
    use fsl_replay::{Certification, ProofBasis};

    let mut package: Json = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[
            ("send", &["phase"]),
            ("reply", &["phase"]),
            ("tick", &["phase"]),
        ],
    ))
    .expect("a timed package");
    package["types"][1]["operations"][0]["params"] =
        json!([crate::timed_world::boolean_parameter("send", "won")]);
    let package = serde_json::to_vec(&package).expect("the package writes");
    // Only the branch through phase 1 activates. It completes at the endpoint
    // with one step and reward 3. The other branch has a given race past the
    // endpoint, where the window closes without activation.
    for (measure, bound, expected) in [
        ("steps", "<= 1", ratio(1, 1)),
        ("accumulate cost", ">= 3", ratio(0, 1)),
    ] {
        let claim = window_claim(&format!(
            "quantile 0.75 of ({measure} from holds(c.phase = 1) until holds(c.phase = 2) within 12 ms) {bound}"
        ));
        let world = crate::timed_world::world(
            &package,
            "profile ev = \"filament.temporal.timed/v1\";\n",
            &format!(
                "{}pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
                 post Sent using v on M::Call::send {{ (won and self.phase = 1) or (not won and self.phase = 3) }}\n\
                 random M::Call::send(won) ~ {{ true: 1, false: 1 }};\n\
                 delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
                 pre Reply using v on M::Call::reply {{ self.phase = 1 or self.phase = 3 }}\n\
                 post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
                 delay M::Call::reply ~ discrete {{ 10 ms: 1 }};\n\
                 pre Tick using v on M::Call::tick {{ self.phase = 2 }}\n\
                 post Ticked using v on M::Call::tick {{ self.phase = 2 }}\n\
                 delay M::Call::tick ~ discrete {{ 1 ms: 1 }};\n\
                 {COSTS}workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; \
                 weight Call::tick = 1; }}\n\
                 {claim}",
                crate::timed_world::DENSE
            ),
        );
        let mut ordinary_request = request(&world);
        ordinary_request.limits.document.bytes = 1;
        let (ordinary, _ordinary_owner) = analyze(
            fsl_analyze::analyze::exact_probabilistic_item_with_evidence(
                fsl_foundation::RequestIndex::new(0),
                ordinary_request,
                crate::route::value_limits(),
                fsl_foundation::evidence::EvidenceMode::Off,
            ),
        );
        let ordinary_terminal = ordinary.terminal().expect("an ordinary terminal");
        let TerminalValue::Proved {
            basis: basis @ ProofBasis::ExactValue { value, entries, .. },
            certification: Certification::Uncertified,
        } = ordinary_terminal.value().native_value()
        else {
            panic!("{measure}: {ordinary:#?}");
        };
        assert_eq!(value.value(), &expected);
        assert!(matches!(
            entries.as_slice(),
            [entry] if entry.initial == 0 && entry.binding.is_some() && entry.extremum.is_none()
        ));
        assert!(ordinary.exact_probabilistic.is_none());
        assert!(ordinary_terminal.exact_certificate_document().is_none());

        let (checked, _checked_owner) = settle(&world);
        let checked_terminal = checked.terminal().expect("a checked terminal");
        let TerminalValue::Proved {
            basis: checked_basis,
            certification: Certification::Certified,
        } = checked_terminal.value().native_value()
        else {
            panic!("{measure}: {checked:#?}");
        };
        assert_eq!(basis, checked_basis);
        let document: Json = serde_json::from_slice(
            checked_terminal
                .exact_certificate_document()
                .expect("the checked ratio document"),
        )
        .expect("the ratio document JSON");
        assert!(document["conditional"]["denominator"]["values"]
            .as_array()
            .expect("activation values")
            .iter()
            .any(|row| row["value"] == json!({"numerator": "1", "denominator": "2"})));
    }
}

#[trace("TC-709", "FR-204-AC-56")]
#[test]
fn d2b_timed_quantile_treats_censoring_as_infinite() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) <= 5",
    ));
    assert_eq!((word.as_str(), value), ("refuted", Some(ratio(0, 1))));
}

/// Activation at 2 ms precedes the origin-based horizon at 11 ms, but
/// completion at 12 ms does not. The censored value is infinite, so the
/// conditional probability of a value strictly below 5 is 0, below 1/2.
#[trace("TC-709", "FR-204-AC-56")]
#[test]
fn d2e_timed_quantile_lower_bound_includes_censored_runs() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) >= 5",
    ));
    assert_eq!((word.as_str(), value), ("proved", Some(ratio(0, 1))));
}

#[trace("TC-709", "FR-204-AC-56")]
#[test]
fn d2f_timed_lower_quantiles_exclude_completed_threshold_equality() {
    for (measure, threshold) in [("steps", 1), ("accumulate cost", 3)] {
        let claim = format!(
            "quantile 0.5 of ({measure} from holds(c.phase = 1) until holds(c.phase = 2) within 12 ms) >= {threshold}"
        );
        assert_eq!(
            exact_settled(&send(&claim)),
            ("proved".to_owned(), Some(ratio(0, 1))),
            "{claim}"
        );
    }
}

#[trace("TC-709", "FR-204-AC-56")]
#[test]
fn d2g_timed_accumulate_lower_quantile_includes_censored_runs() {
    let claim = "quantile 0.5 of (accumulate cost from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) >= 5";
    assert_eq!(
        exact_settled(&send(claim)),
        ("proved".to_owned(), Some(ratio(0, 1)))
    );
}

#[trace("TC-709", "FR-204-AC-27")]
#[test]
fn d2h_timed_lower_measure_events_include_censored_runs() {
    for measure in ["steps", "accumulate cost"] {
        let claim = format!(
            "probability >= 0.5 [{measure} from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms >= 5]"
        );
        assert_eq!(
            exact_settled(&send(&claim)),
            ("proved".to_owned(), Some(ratio(1, 1))),
            "{claim}"
        );
    }
}

#[trace("TC-709", "FR-204-AC-56", "FR-1043-AC-7")]
#[test]
fn d2i_timed_lower_quantile_checker_rejects_censored_positive_mass() {
    let claim = "quantile 0.5 of (steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) >= 5";
    let world = send(claim);
    let mut document = proof_document(&world);
    let numerator = document["conditional"]["numerator"]["values"]
        .as_array_mut()
        .expect("the conditional numerator values");
    assert!(!numerator.is_empty());
    // Every run is censored, so assigning 1/4 to Pr(M < 5) keeps the claimed
    // strict bound but contradicts the independently rebuilt terminal payoff.
    for row in numerator {
        row["value"] = json!({"numerator": "1", "denominator": "4"});
    }
    let verdict = check_document(&world, &document);
    assert!(
        verdict.contains("Rejected") && verdict.contains("InequalityFails"),
        "{verdict}"
    );
}

#[trace(
    "TC-709",
    "FR-203-AC-10",
    "FR-203-AC-42",
    "FR-204-AC-56",
    "FR-1043-AC-10"
)]
#[test]
fn ordinary_given_timed_quantiles_prove_unreachable_activation() {
    use fsl_replay::{Certification, ProofBasis};

    // Neither operation reaches phase 3. At 11 ms the window closes on a
    // given race. At 12 ms reply lands while the window is still open,
    // leaving the source quiescent before the first cell beyond the endpoint.
    for (horizon, measure, bound) in [
        (11, "steps", "<= 2"),
        (11, "accumulate cost", ">= 3"),
        (12, "steps", "<= 2"),
        (12, "accumulate cost", ">= 3"),
    ] {
        let world = send(&format!(
            "quantile 0.5 of ({measure} from holds(c.phase = 3) until holds(c.phase = 2) within {horizon} ms) {bound}"
        ));
        let mut ordinary_request = request(&world);
        ordinary_request.limits.document.bytes = 1;
        let (ordinary, _ordinary_owner) =
            analyze(fsl_analyze::analyze::exact_probabilistic_item_with_evidence(
                fsl_foundation::RequestIndex::new(0),
                ordinary_request,
                crate::route::value_limits(),
                fsl_foundation::evidence::EvidenceMode::Off,
            ));
        let ordinary_terminal = ordinary.terminal().expect("an ordinary terminal");
        assert!(
            matches!(
                ordinary_terminal.value().native_value(),
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Uncertified,
                }
            ),
            "{measure}, {horizon} ms: {ordinary:#?}"
        );
        assert!(ordinary.exact_probabilistic.is_none());
        assert!(ordinary_terminal.exact_certificate_document().is_none());

        let (checked, _checked_owner) = settle(&world);
        let checked_terminal = checked.terminal().expect("a checked terminal");
        assert!(
            matches!(
                checked_terminal.value().native_value(),
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Certified,
                }
            ),
            "{measure}, {horizon} ms: {checked:#?}"
        );
        let document: Json = serde_json::from_slice(
            checked_terminal
                .exact_certificate_document()
                .expect("the checked vacuity document"),
        )
        .expect("the vacuity document JSON");
        assert_eq!(document["conditional"], json!({"mode": "vacuous"}));
    }
}

#[trace("TC-709", "FR-204-AC-56")]
#[test]
fn d2c_timed_quantile_is_vacuous_without_activation() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (steps from holds(c.phase = 3) until holds(c.phase = 2) within 12 ms) <= 2",
    ));
    assert_eq!((word.as_str(), value), ("proved", None));
}

#[trace("TC-709", "FR-204-AC-56")]
#[test]
fn d2d_timed_accumulate_quantile_uses_the_weighted_amount() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms) <= 4",
    ));
    assert_eq!((word.as_str(), value), ("proved", Some(ratio(1, 1))));
}

/// Every product key a certificate document names, decoded from its
/// `state` members wherever the document (or a ratio part) holds them.
fn document_keys(document: &Json) -> Vec<fsl_replay::ProbabilityProductKey> {
    let mut keys = Vec::new();
    let mut pending = vec![document];
    while let Some(node) = pending.pop() {
        match node {
            Json::Object(members) => {
                for (name, member) in members {
                    match (name.as_str(), member) {
                        ("state", Json::String(text)) => {
                            keys.push(fsl_replay::ProbabilityProductKey::from_canonical_bytes(
                                URL_SAFE_NO_PAD.decode(text).expect("a base64url key"),
                            ));
                        }
                        _ => pending.push(member),
                    }
                }
            }
            Json::Array(items) => pending.extend(items),
            _ => {}
        }
    }
    keys
}

/// The accepted certificate document of `world`'s proof.
fn proof_document(world: &crate::timed_world::World) -> Json {
    let (record, _output_owner) = settle(world);
    let bytes = record
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .unwrap_or_else(|| panic!("a retained certificate document: {record:#?}"));
    serde_json::from_slice(bytes).expect("canonical document JSON")
}

/// The separate checker's verdict on `document` as `world`'s claim `Probe`, as text.
fn check_document(world: &crate::timed_world::World, document: &Json) -> String {
    let identity = fsl_analyze::analyze::claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        "Probe",
    ))
    .expect("identity");
    let bytes = fsl_foundation::canonical_json::encode(document).expect("canonical document");
    let verdict = world.checker().check_document(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        &bytes,
        fsl_replay::ProbabilityDocumentLimits {
            bytes: 1 << 20,
            storage_bytes: 1 << 22,
            states: 4096,
            edges: 65_536,
            scalar_bits: 1 << 20,
            state_edge_visits: fsl_replay::ExactProbLimits::default().max_state_edge_visits,
        },
        &Cancel::new(),
    );
    format!("{verdict:?}")
}

/// `document` with one key its `values` rows name replaced, wherever any row
/// names it, by `rewrite` of it.
fn rewrite_first_key(document: &Json, rewrite: impl Fn(Json) -> Json) -> Json {
    fn value_key(node: &Json) -> Option<&str> {
        match node {
            Json::Object(members) => members
                .get("values")
                .and_then(|values| values.get(0)?.get("state")?.as_str())
                .or_else(|| members.values().find_map(value_key)),
            Json::Array(items) => items.iter().find_map(value_key),
            _ => None,
        }
    }
    fn replace(node: &mut Json, from: &str, to: &str) {
        match node {
            Json::Object(members) => {
                for (name, member) in members.iter_mut() {
                    if name == "state" && member.as_str() == Some(from) {
                        *member = Json::String(to.to_owned());
                    } else {
                        replace(member, from, to);
                    }
                }
            }
            Json::Array(items) => items.iter_mut().for_each(|item| replace(item, from, to)),
            _ => {}
        }
    }
    let from = value_key(document).expect("a keyed value row").to_owned();
    let key: Json =
        serde_json::from_slice(&URL_SAFE_NO_PAD.decode(&from).expect("a base64url key"))
            .expect("key JSON");
    let bytes = fsl_foundation::canonical_json::encode(&rewrite(key)).expect("canonical key");
    let mut document = document.clone();
    replace(&mut document, &from, &URL_SAFE_NO_PAD.encode(bytes));
    document
}

/// Assert `key` is the key the one digital key type writes from the members
/// it reads back, byte for byte.
fn assert_digital_key(claim: &str, key: &fsl_replay::ProbabilityProductKey) {
    let input = fsl_replay::DigitalProductKeyInput::read(key).unwrap_or_else(|| {
        panic!(
            "{claim}: not a digital key: {}",
            String::from_utf8_lossy(key.as_bytes())
        )
    });
    assert_eq!(
        fsl_replay::digital_probability_product_key(input).as_ref(),
        Ok(key),
        "{claim}"
    );
    // FR-920-AC-13's member forms: the window clock in the claim-clock slot,
    // the monitor's `remaining` null, and an amount that is a decimal or
    // `["above-bound"]`, never `["censored"]`.
    let member: Json = serde_json::from_slice(key.as_bytes()).expect("key JSON");
    assert_eq!(member[4][1][5][0], "window", "{claim}: {member}");
    assert_eq!(member[5][0], "measure", "{claim}: {member}");
    assert!(member[5][1].is_null(), "{claim}: {member}");
    let amount = &member[6][2];
    assert!(
        amount.is_string() || *amount == json!(["above-bound"]),
        "{claim}: {member}"
    );
}

/// FR-920-AC-13: every key of FR-204-AC-56's `<= 2` quantile certificate and
/// of its censoring `within 11 ms` refutation's witness is the
/// time-window-measure key the one digital key type writes from its own
/// members, byte for byte; a certificate key with FR-196's untimed measure
/// key written around it, or with a `"0"` remaining rank, is one the rebuilt
/// product does not reach.
#[trace("TC-709", "FR-920-AC-13", "FR-204-AC-56")]
#[test]
fn d2_timed_quantile_keys_are_the_checker_digital_key() {
    let proved = "quantile 0.5 of (steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms) <= 2";
    let world = send(proved);
    let document = proof_document(&world);
    let keys = document_keys(&document);
    assert!(!keys.is_empty(), "the document names keys");
    for key in &keys {
        assert_digital_key(proved, key);
    }
    let wrapped = rewrite_first_key(&document, |key| {
        json!([
            "filament.probability-product-key/v1",
            key[1],
            null,
            null,
            ["filament.simulation.state-key/v1", key],
            ["measure", "0", key[5][2]],
            key[6],
            null
        ])
    });
    let ranked = rewrite_first_key(&document, |mut key| {
        key[5][1] = json!("0");
        key
    });
    for forged in [wrapped, ranked] {
        let text = check_document(&world, &forged);
        assert!(
            text.contains("Malformed") && text.contains("\"values\""),
            "{text}"
        );
    }

    let censored = "quantile 0.5 of (steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) <= 5";
    let (record, _output_owner) = settle(&send(censored));
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap_or_else(|| panic!("a replayed refutation: {record:#?}"));
    let evidence = witness.evidence();
    let mut keys = vec![&evidence.initial_key];
    keys.extend(evidence.scheduler.iter().map(|(key, _)| key));
    keys.extend(
        evidence
            .paths
            .iter()
            .flat_map(|path| path.steps.iter().map(|step| &step.post_key)),
    );
    let mut phases = Vec::new();
    for key in keys {
        assert_digital_key(censored, key);
        let member: Json = serde_json::from_slice(key.as_bytes()).expect("key JSON");
        phases.push(member[5].clone());
    }
    assert!(
        phases.contains(&json!(["measure", null, "censored"])),
        "the witness reaches the censored phase: {phases:?}"
    );
}
