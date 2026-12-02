// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3683 F3: hand-derived D1 and D2 measures over a timed subject.

use super::*;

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

#[trace("TC-709", "FR-204-AC-56")]
#[test]
fn d2b_timed_quantile_treats_censoring_as_infinite() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) <= 5",
    ));
    assert_eq!((word.as_str(), value), ("refuted", Some(ratio(0, 1))));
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
    let record = settle(world);
    let bytes = record
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .unwrap_or_else(|| panic!("a retained certificate document: {record:#?}"));
    serde_json::from_slice(bytes).expect("canonical document JSON")
}

/// The separate checker's verdict on `document` as `world`'s claim `Probe`, as text.
fn check_document(world: &crate::timed_world::World, document: &Json) -> String {
    let model = world.package.graph().probabilistic_model();
    let identity =
        fsl_analyze::analyze::claim_identity(model.claim("Probe").expect("the claim checks"))
            .expect("identity");
    let bytes = fsl_foundation::canonical_json::encode(document).expect("canonical document");
    let verdict = world.checker().check_document(
        model.claims(),
        &identity,
        &bytes,
        fsl_replay::ProbabilityDocumentLimits {
            bytes: 1 << 20,
            storage_bytes: 1 << 22,
            states: 4096,
            edges: 65_536,
            scalar_bits: 1 << 20,
            accounting: crate::timed_world::METER,
        },
        &Cancel::new(),
    );
    format!("{verdict:?}")
}

/// `document` with its first `state` key replaced by `rewrite` of it.
fn rewrite_first_key(document: &Json, rewrite: impl Fn(Json) -> Json) -> Json {
    fn first<'a>(node: &'a mut Json) -> Option<&'a mut Json> {
        match node {
            Json::Object(members) => {
                if members.get("state").is_some_and(Json::is_string) {
                    return members.get_mut("state");
                }
                members.values_mut().find_map(first)
            }
            Json::Array(items) => items.iter_mut().find_map(first),
            _ => None,
        }
    }
    let mut document = document.clone();
    let state = first(&mut document).expect("a keyed row");
    let key: Json = serde_json::from_slice(
        &URL_SAFE_NO_PAD
            .decode(state.as_str().expect("a key"))
            .expect("a base64url key"),
    )
    .expect("key JSON");
    let bytes = fsl_foundation::canonical_json::encode(&rewrite(key)).expect("canonical key");
    *state = Json::String(URL_SAFE_NO_PAD.encode(bytes));
    document
}

/// FR-920-AC-13: every key of the FR-204-AC-56 quantile certificates is the
/// time-window-measure key the one digital key type writes from its own
/// members, byte for byte (the `within 11 ms` claim censors); a key with
/// FR-196's untimed measure key written around it, or with a `"0"`
/// remaining rank, is one the rebuilt product does not reach.
#[trace("TC-709", "FR-920-AC-13", "FR-204-AC-56")]
#[test]
fn d2_timed_quantile_keys_are_the_checker_digital_key() {
    for claim in [
        "quantile 0.5 of (steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms) <= 2",
        "quantile 0.5 of (steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) >= 5",
    ] {
        let world = send(claim);
        let document = proof_document(&world);
        let keys = document_keys(&document);
        assert!(!keys.is_empty(), "{claim}: the document names keys");
        for key in &keys {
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
                "{claim}: {text}"
            );
        }
    }
}
