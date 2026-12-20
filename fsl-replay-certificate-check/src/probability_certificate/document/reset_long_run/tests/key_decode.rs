// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private complete-key controls for the reset-position family.
//! Source strings grow geometrically; this is not generic Serde qualification.

use super::*;

/// Decode the same complete-key transport while keeping the new control
/// grammar local to this joint family. Older families use their original admission.
fn prior_decode_key(
    text: &str,
    limits: ProbabilityDocumentLimits,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    super::super::super::decode_key_admitting(text, limits, |parts| {
        use filament_canonical::Node;
        if !matches!(parts[2].node(), Node::Null)
            || !matches!(parts[3].node(), Node::Null)
            || !matches!(parts[6].node(), Node::Null)
        {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        let Node::Array(model) = parts[4].node() else {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        };
        let model = model.collect::<Vec<_>>();
        if model.len() != 2
            || !matches!(
                model[0].node(),
                Node::String("filament.simulation.state-key/v1")
            )
            || !super::super::super::key::model_form(model[1])
        {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        let raw =
            filament_canonical::to_vec(&parts[5], filament_canonical::Limits::new(limits.bytes))
                .map_err(|_| ProbabilityDocumentError::MalformedMember("values"))?;
        let control: WireControl<Value> = serde_json::from_slice(&raw)
            .map_err(|_| ProbabilityDocumentError::MalformedMember("values"))?;
        let endpoint = match control {
            WireControl::Reset((tag, kind, _)) if tag == "delay-long-run" && kind == "reset" => {
                false
            }
            WireControl::Stop((tag, kind, _, source, terminal))
                if tag == "delay-long-run" && kind == "stop" && terminal == "lock" =>
            {
                prior_decode_key(&source, limits)?;
                false
            }
            WireControl::Endpoint((tag, kind, held, source, identity, interval, side))
                if tag == "delay-long-run" && kind == "endpoint" =>
            {
                let source = prior_decode_key(&source, limits)?;
                let fixture = fsl_replay_base::test_support::FixtureContext::new();
                let ProductAction::Identity(identity) = ProductAction::parse(
                    &canonical(&identity, limits.bytes)?,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .map_err(|_| ProbabilityDocumentError::MalformedMember("values"))?
                .map_err(|_| ProbabilityDocumentError::MalformedMember("values"))?
                else {
                    return Err(ProbabilityDocumentError::MalformedMember("values"));
                };
                let natural = |value: String| {
                    value
                        .parse::<u64>()
                        .ok()
                        .filter(|number| number.to_string() == value)
                        .ok_or_else(|| ProbabilityDocumentError::MalformedMember("values"))
                };
                let interval = ResetLongRunInterval {
                    lower: natural(interval.lower)?,
                    lower_closed: interval.lower_closed,
                    upper: natural(interval.upper)?,
                    upper_closed: interval.upper_closed,
                };
                let side = match side.as_str() {
                    "lower" => ResetLongRunSide::Lower,
                    "upper" => ResetLongRunSide::Upper,
                    "point" => ResetLongRunSide::Point,
                    _ => return Err(ProbabilityDocumentError::MalformedMember("values")),
                };
                ResetLongRunControl::Endpoint {
                    held,
                    source,
                    identity: Box::new(identity),
                    interval,
                    side,
                }
                .to_json()?;
                true
            }
            _ => return Err(ProbabilityDocumentError::MalformedMember("values")),
        };
        if !matches!(parts[7].node(), Node::Null) {
            if !endpoint {
                return Err(ProbabilityDocumentError::MalformedMember("values"));
            }
            // The pending payload is compared byte-for-byte with the existing
            // evaluator's drawn owner during independent reconstruction.
            let Node::Array(pending) = parts[7].node() else {
                return Err(ProbabilityDocumentError::MalformedMember("values"));
            };
            let pending = pending.collect::<Vec<_>>();
            if pending.len() != 3
                || !matches!(pending[0].node(), Node::String("drawn"))
                || !matches!(pending[1].node(), Node::Array(schedule) if schedule.len() == 3)
                || !matches!(pending[2].node(), Node::Array(_))
            {
                return Err(ProbabilityDocumentError::MalformedMember("values"));
            }
        }
        Ok(())
    })
}

fn raw(key: &ProbabilityProductKey) -> Value {
    serde_json::from_slice(key.as_bytes()).expect("the fixture key is JSON")
}

fn from_raw(value: &Value) -> ProbabilityProductKey {
    ProbabilityProductKey::from_canonical_bytes(
        canonical(value, limits().bytes).expect("the finite fixture key fits"),
    )
}

fn wrap(source: ProbabilityProductKey, endpoint: bool) -> ProbabilityProductKey {
    let control = if endpoint {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let ProductAction::Identity(identity) = ProductAction::parse(
            br#"["identity",[{"op":"A"},{"o":"1"},[]]]"#,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("bounded action parsing completes")
        .expect("the existing schedule body parses") else {
            panic!("the fixture action is an identity");
        };
        ResetLongRunControl::Endpoint {
            held: false,
            source,
            identity: Box::new(identity),
            interval: ResetLongRunInterval {
                lower: 1,
                lower_closed: false,
                upper: 3,
                upper_closed: true,
            },
            side: ResetLongRunSide::Lower,
        }
    } else {
        ResetLongRunControl::StopLock {
            held: false,
            source,
        }
    };
    let mut value = raw(&state(1));
    value[5] = control
        .to_json()
        .expect("the existing control owner writes");
    from_raw(&value)
}

fn compare(
    text: &str,
    selected_limits: ProbabilityDocumentLimits,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let expected = prior_decode_key(text, selected_limits);
    match (
        decode_key(
            text,
            selected_limits,
            crate::probability_certificate::document::timed::unbounded_probability_check(),
        ),
        &expected,
    ) {
        (Ok(actual), Ok(expected)) => assert_eq!(&actual, expected),
        (Err(ProbabilityDocumentError::Malformed), Err(ProbabilityDocumentError::Malformed))
        | (
            Err(ProbabilityDocumentError::Unsupported),
            Err(ProbabilityDocumentError::Unsupported),
        )
        | (
            Err(ProbabilityDocumentError::Noncanonical),
            Err(ProbabilityDocumentError::Noncanonical),
        ) => {}
        (
            Err(ProbabilityDocumentError::MalformedMember(actual)),
            Err(ProbabilityDocumentError::MalformedMember(expected)),
        ) => assert_eq!(&actual, expected),
        (
            Err(ProbabilityDocumentError::Limit {
                limit,
                bound,
                actual,
            }),
            Err(ProbabilityDocumentError::Limit {
                limit: expected_limit,
                bound: expected_bound,
                actual: expected_actual,
            }),
        ) => {
            assert_eq!(
                (limit, bound, actual),
                (*expected_limit, *expected_bound, *expected_actual)
            );
        }
        (actual, expected) => {
            panic!("complete-key transport differs: actual={actual:?}, expected={expected:?}")
        }
    }
    expected
}

fn offered(key: &ProbabilityProductKey, mutate: impl FnOnce(&mut Value)) -> String {
    let mut value = raw(key);
    mutate(&mut value);
    key_text(&from_raw(&value))
}

#[trace("FR-196-AC-9", "FR-196-AC-18", "FR-920-AC-7")]
#[test]
fn key_transport_reset_controls_admit_the_complete_optional_root() {
    for endpoint in [false, true] {
        let key = wrap(state(0), endpoint);
        assert_eq!(
            decode_key(
                &key_text(&key),
                limits(),
                crate::probability_certificate::document::timed::unbounded_probability_check(),
            )
            .unwrap(),
            key
        );
        let rooted = offered(&key, |value| value.as_array_mut().unwrap().push(json!(7)));
        let decoded = decode_key(
            &rooted,
            limits(),
            crate::probability_certificate::document::timed::unbounded_probability_check(),
        )
        .unwrap();
        assert_eq!(raw(&decoded).as_array().unwrap().len(), 9);
        assert_eq!(raw(&decoded)[8], json!(7));
        assert_eq!(key_text(&decoded), rooted);
        for invalid in [
            json!("not-an-integer-root"),
            json!(null),
            json!(-1),
            json!(0.5),
        ] {
            let malformed = offered(&key, |value| value.as_array_mut().unwrap().push(invalid));
            assert!(matches!(
                decode_key(
                    &malformed,
                    limits(),
                    crate::probability_certificate::document::timed::unbounded_probability_check(),
                ),
                Err(ProbabilityDocumentError::Malformed)
            ));
        }
    }
}

#[trace("FR-920-AC-7")]
#[test]
fn reset_key_controls_and_transport_limits_match_the_prior_body() {
    let mut key = state(0);
    assert_eq!(compare(&key_text(&key), limits()).unwrap(), key);
    for endpoint in [false, true, false, true, true, false] {
        key = wrap(key, endpoint);
        assert_eq!(compare(&key_text(&key), limits()).unwrap(), key);
    }
    let endpoint = wrap(state(0), true);
    let with_pending = offered(&endpoint, |value| {
        let schedule = value[5][4][1].clone();
        value[7] = json!(["drawn", schedule, []]);
    });
    assert!(compare(&with_pending, limits()).is_ok());

    let singleton = offered(&endpoint, |value| {
        value[5][5]["lower"] = json!("2");
        value[5][5]["upper"] = json!("2");
        value[5][5]["lower_closed"] = json!(true);
        value[5][5]["upper_closed"] = json!(true);
        value[5][6] = json!("point");
        value[5][2] = json!(true);
    });
    assert!(compare(&singleton, limits()).is_ok());

    let bytes = endpoint.as_bytes().len() as u64;
    let exact = ProbabilityDocumentLimits { bytes, ..limits() };
    assert_eq!(compare(&key_text(&endpoint), exact).unwrap(), endpoint);
    let below = ProbabilityDocumentLimits {
        bytes: bytes - 1,
        ..limits()
    };
    assert!(
        matches!(compare(&key_text(&endpoint), below), Err(ProbabilityDocumentError::Limit { limit, bound, actual }) if (limit, bound, actual) == (ProbabilityDocumentLimit::Bytes, bytes - 1, bytes))
    );
    let no_storage = ProbabilityDocumentLimits {
        storage_bytes: 0,
        ..limits()
    };
    assert!(matches!(
        compare(&key_text(&endpoint), no_storage),
        Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound: 0,
            actual,
        }) if actual > 0
    ));
}

#[trace("FR-920-AC-7", "FR-920-AC-9")]
#[test]
fn reset_key_prechild_and_postchild_refusals_keep_their_order() {
    let endpoint = wrap(state(0), true);
    let noncanonical_child = URL_SAFE_NO_PAD.encode(b" []");
    for slot in [2, 3, 6] {
        let text = offered(&endpoint, |value| {
            value[slot] = json!("foreign");
            value[5][3] = json!(noncanonical_child);
        });
        assert!(matches!(
            compare(&text, limits()),
            Err(ProbabilityDocumentError::MalformedMember("values"))
        ));
    }
    for malformed_control in [json!(1), json!(["delay-long-run", "endpoint", false])] {
        let text = offered(&endpoint, |value| value[5] = malformed_control);
        assert!(matches!(
            compare(&text, limits()),
            Err(ProbabilityDocumentError::MalformedMember("values"))
        ));
    }
    let invalid_interval_type = offered(&endpoint, |value| {
        value[5][3] = json!(noncanonical_child);
        value[5][5]["lower"] = json!(1);
    });
    assert!(matches!(
        compare(&invalid_interval_type, limits()),
        Err(ProbabilityDocumentError::MalformedMember("values"))
    ));

    for corrupt in 0..5 {
        let mutate = |value: &mut Value| match corrupt {
            0 => value[5][4] = json!(["reset"]),
            1 => value[5][5]["lower"] = json!("01"),
            2 => value[5][6] = json!("unknown"),
            3 => value[5][5]["lower"] = json!("0"),
            4 => value[7] = json!("bad-pending"),
            _ => unreachable!(),
        };
        let parent_only = offered(&endpoint, mutate);
        assert!(compare(&parent_only, limits()).is_err());
        let child_first = offered(&endpoint, |value| {
            mutate(value);
            value[5][3] = json!(noncanonical_child);
        });
        assert!(matches!(
            compare(&child_first, limits()),
            Err(ProbabilityDocumentError::Noncanonical)
        ));
    }
    let bad_child_then_timed = offered(&endpoint, |value| {
        value[5][3] = json!("not-base64!");
        value[5][5]["lower"] = json!("0");
    });
    assert!(matches!(
        compare(&bad_child_then_timed, limits()),
        Err(ProbabilityDocumentError::Malformed)
    ));
    let invalid_timed_interval = offered(&endpoint, |value| {
        value[5][5]["lower"] = json!("0");
    });
    assert!(matches!(
        compare(&invalid_timed_interval, limits()),
        Err(ProbabilityDocumentError::MalformedMember("timed"))
    ));
    for key in [state(0), wrap(state(0), false)] {
        let text = offered(&key, |value| value[7] = json!(["drawn", [], []]));
        assert!(matches!(
            compare(&text, limits()),
            Err(ProbabilityDocumentError::MalformedMember("values"))
        ));
    }

    assert!(matches!(
        compare("not-base64!", limits()),
        Err(ProbabilityDocumentError::Malformed)
    ));
    assert!(matches!(
        compare(&URL_SAFE_NO_PAD.encode(b" []"), limits()),
        Err(ProbabilityDocumentError::Noncanonical)
    ));
    assert!(matches!(
        compare(&URL_SAFE_NO_PAD.encode(b"[]"), limits()),
        Err(ProbabilityDocumentError::Unsupported)
    ));
    let wrong_version = offered(&endpoint, |value| value[0] = json!("wrong"));
    assert!(matches!(
        compare(&wrong_version, limits()),
        Err(ProbabilityDocumentError::Unsupported)
    ));
}

fn encoded_len(bytes: usize) -> usize {
    4 * (bytes / 3)
        + match bytes % 3 {
            0 => 0,
            1 => 2,
            2 => 3,
            _ => unreachable!(),
        }
}

fn encoded_source_chain() -> (ProbabilityProductKey, usize, [usize; 2]) {
    let mut key = state(0);
    let initial_text_len = encoded_len(key.as_bytes().len());
    assert_eq!(key_text(&key).len(), initial_text_len);
    let overheads = [false, true]
        .map(|endpoint| wrap(key.clone(), endpoint).as_bytes().len() - initial_text_len);
    let mut depth = 0;
    loop {
        let endpoint = depth % 2 != 0;
        let next_len = overheads[usize::from(endpoint)] + encoded_len(key.as_bytes().len());
        if next_len as u64 > limits().bytes {
            break;
        }
        let next = wrap(key, endpoint);
        assert_eq!(next.as_bytes().len(), next_len);
        key = next;
        depth += 1;
    }
    (key, depth, overheads)
}

/// Every wrapper re-encodes its source as URL-safe base64:
/// L_next=C+4*floor(L/3)+{0,2,3}. The real finite 1 MB ceiling bounds
/// this fixture's depth logarithmically, so a 100k source-chain claim is false.
/// Parent 512 KiB failure, if feasible at this real depth, is separate evidence.
#[trace("FR-920-AC-7")]
#[test]
fn reset_key_finite_encoded_source_chain_returns_its_complete_key_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let (key, depth, overheads) = encoded_source_chain();
            assert!(depth > 1);
            assert!(depth <= 48, "base64 amplification alone bounds depth");
            assert!(key.as_bytes().len() as u64 <= limits().bytes);
            let found = decode_key(
                &key_text(&key),
                limits(),
                crate::probability_certificate::document::timed::unbounded_probability_check(),
            )
                .expect("the finite complete source chain decodes, not a limit outcome");
            assert_eq!(found, key);
            eprintln!(
                "reset-key source depth={depth}, bytes={}, limits.bytes={}, storage={}, overheads={overheads:?}",
                key.as_bytes().len(),
                limits().bytes,
                limits().storage_bytes
            );
        })
        .expect("the small-stack fixture thread starts")
        .join()
        .expect("the complete key and retained documents drop normally");
}
