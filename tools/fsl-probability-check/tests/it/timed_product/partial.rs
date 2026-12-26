// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite MeanTime lower evidence, its native replay and a fresh checker.

use super::super::bounded::{
    document, key, mutate, refutation_offering, refutation_request, requests_with_mode, run,
};
use super::{domain, snapshot};
use filament_exact::Stop;
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn no_operation_domain() -> Vec<u8> {
    let mut domain: Value = serde_json::from_slice(&domain()).unwrap();
    domain["types"][1]["operations"] = json!([]);
    serde_json::to_vec(&domain).unwrap()
}

/// No operations, clock initially zero, the only target `x >= 1 ms`, and
/// hence a clock cap of 2. No invariant forces an observation or a delay.
fn no_operation_source() -> &'static str {
    "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.temporal.complete/v1\";\n\
     profile inf = \"filament.temporal.infinite-trace/v1\";\n\
     model M = \"test/link\";\n\
     dimension Time;\n\
     unit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\n\
     time M dense unit ms;\n\
     probabilistic Likely using inf on M over (c: M::Msg) under every scheduler on origin {\n\
         expected elapsed until holds(c.x >= 1 ms) <= 3 ms\n\
     }\n"
}

/// The same oracle's minimum is 1 ms. Empty invariant and urgency sets prove
/// route admission; the one-row prefix retains the unavoidable first delay.
#[trace("TC-639", "FR-1042-AC-11")]
#[test]
fn a_partial_mean_time_lower_has_an_infinite_upper_without_a_counterpart() -> Result<(), Stop> {
    let source = no_operation_source().replace("<= 3 ms", ">= 1 ms");
    assert_partial_mean_time_lower(&source, 1, 1)?;
    Ok(())
}

/// An ordinary data target on the same no-operation model never holds, so
/// its expectation is infinite. The stopped prefix still proves the finite
/// lower 1 without claiming a finite exact value or complete exploration.
#[trace("TC-639", "FR-1042-AC-11")]
#[test]
fn an_ordinary_data_target_also_retains_its_partial_mean_time_lower() -> Result<(), Stop> {
    let source = no_operation_source()
        .replace("c.x >= 1 ms", "c.delivered")
        .replace("<= 3 ms", ">= 1 ms");
    assert_partial_mean_time_lower(&source, 1, 1)?;
    Ok(())
}

fn assert_partial_mean_time_lower(
    source: &str,
    expected: i64,
    states: usize,
) -> Result<Value, Stop> {
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = states;
    let (requests, settlement) =
        requests_with_mode(source, &snapshot(), limits, &no_operation_domain(), false);
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(mut record) = settlement else {
        panic!("the MeanTime lower settles terminal: {settlement:?}");
    };
    let expected = super::super::fixture_rational(expected, 1)?;
    let comparison = match record.value() {
        fsl_replay::TerminalValue::Proved {
            basis:
                fsl_replay::ProofBasis::ValueBounds {
                    lower,
                    upper: fsl_replay::ExactBound::Infinity,
                    exploration: fsl_replay::BoundsExploration::Partial,
                    ..
                },
            certification: fsl_replay::Certification::Certified,
        } => Some(super::super::fixture_compare_rationals(
            lower.value(),
            &expected,
        )),
        _ => None,
    };
    assert!(
        matches!(
            &comparison,
            Some(filament_exact::Outcome::Completed(order)) if order.is_eq()
        ),
        "the partial minimum lower has expected value; comparison: {comparison:?}; record: {record:?}"
    );
    let [request] = requests.as_slice() else {
        panic!("one finite lower without a counterpart: {requests:?}");
    };
    let doc = document(request);
    assert_eq!(doc["kind"], "lower");
    assert_eq!(doc["objective"]["optimization"], "minimum");
    let value = serde_json::to_value(fsl_replay::OutcomeItem::from_terminal(&mut record)).unwrap();
    // FR-741 adds native per-initial entries to FR-331's provider-core basis.
    // Preserve and check the real entry separately; only that native extension
    // is absent from the provider component, as in the untimed AC-11 controls.
    let mut basis = value["basis"].as_object().unwrap().clone();
    let entries = basis.remove("entries").expect("the native initial entry");
    let [entry] = entries.as_array().unwrap().as_slice() else {
        panic!("one native value entry for the actual bound clock object: {entries}");
    };
    assert_eq!(entry["initial"], 0);
    assert_eq!(entry["extremum"], "min");
    assert_eq!(entry["binding"]["identity"], "6d");
    assert!(entry["instance"].is_null());
    assert_eq!(
        entry["value"],
        json!({
            "type":"bounds",
            "lower":{
                "numerator":super::super::fixture_integer_text(expected.numerator())?,
                "denominator":super::super::fixture_integer_text(expected.denominator())?
            },
            "upper":"infinity"
        })
    );
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("TypedValue"),
        &entry["binding"],
        "the actual native entry's bound clock object",
    );
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("ProofBasis"),
        &Value::Object(basis),
        "the partial MeanTime provider-core basis",
    );
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("ProbabilityCertificate"),
        &doc,
        "partial MeanTime lower document",
    );
    for states in [states, 100] {
        let mut request = request.clone();
        request["limits"]["states"] = json!(states);
        let (code, output) = run(&request);
        assert_eq!(
            code, 0,
            "the finite partial minimum lower at {states}: {output}"
        );
        assert_eq!(
            output["value"],
            json!({
                "numerator":super::super::fixture_integer_text(expected.numerator())?,
                "denominator":super::super::fixture_integer_text(expected.denominator())?
            })
        );
    }
    Ok(request.clone())
}

#[trace("FR-1042-AC-11", "FR-201-AC-88")]
#[test]
fn an_initially_holding_clock_goal_has_zero_elapsed_lower() -> Result<(), Stop> {
    let source = no_operation_source()
        .replace("c.x >= 1 ms", "c.x >= 0 ms")
        .replace("<= 3 ms", ">= 0 ms");
    let request = assert_partial_mean_time_lower(&source, 0, 1)?;
    let inflated = mutate(&request, |doc| {
        doc["values"][0]["value"] = json!({"numerator":"1", "denominator":"1"});
    });
    let (code, output) = run(&inflated);
    assert_eq!(
        code, 1,
        "a goal holding initially has elapsed zero: {output}"
    );
    assert_eq!(output["rule"], "inequality-fails");
    Ok(())
}

#[trace("FR-201-AC-89")]
#[test]
fn clock_reading_exact_and_upper_documents_stay_outside_the_lower_profile() -> Result<(), Stop> {
    let source = no_operation_source().replace("<= 3 ms", ">= 1 ms");
    let request = assert_partial_mean_time_lower(&source, 1, 1)?;
    let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    let cancel = filament_exact::Cancel::new();
    let base = fsl_replay::read_value_bounds_probability_certificate(
        request["certificate"].as_str().unwrap().as_bytes(),
        limits,
        &cancel,
    )
    .unwrap()
    .document;
    let exact = fsl_replay::write_probability_certificate(&base, limits, &cancel).unwrap();
    let upper = fsl_replay::write_value_bounds_certificate(
        &base,
        fsl_replay::SubsystemBoundKind::Upper,
        fsl_replay::BoundMembers {
            ranking: true,
            policy: false,
        },
        limits,
        &cancel,
    )
    .unwrap();
    for (bytes, claim_side) in [(exact, true), (upper, false)] {
        let mut request = request.clone();
        request["certificate"] = json!(String::from_utf8(bytes).unwrap());
        request["claim_side"] = json!(claim_side);
        let (code, output) = run(&request);
        assert_eq!(
            code, 2,
            "the observation-aware lower admission is explicit: {output}"
        );
        assert_eq!(output["status"], "unsupported");
        assert!(output.get("value").is_none());
    }
    Ok(())
}

#[trace("FR-1042-AC-11", "FR-201-AC-88")]
#[test]
fn a_no_op_observation_hits_the_goal_without_changing_its_physical_key() {
    let mut domain: Value = serde_json::from_slice(&domain()).unwrap();
    domain["types"][1]["operations"]
        .as_array_mut()
        .unwrap()
        .truncate(1);
    domain["types"][1]["operations"][0]["frame"]["modifies"] =
        json!(["ix://test/link/Msg/delivered"]);
    let domain = serde_json::to_vec(&domain).unwrap();
    let source = no_operation_source()
        .replace(
            "time M dense unit ms;",
            concat!(
                "time M dense unit ms;\n",
                "pre Observe using v on M::Msg::send_a { self.x >= 1 ms }\n",
                "post Keep using v on M::Msg::send_a { self.delivered = pre(self.delivered) }\n",
                "random M::Msg::send_a(lost) ~ { true: 1, false: 1 };\n"
            ),
        )
        .replace("<= 3 ms", ">= 1 ms");
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 3;
    let (requests, settlement) = requests_with_mode(&source, &snapshot(), limits, &domain, false);
    let [request] = requests.as_slice() else {
        panic!("the observed no-op has a finite partial lower: {settlement:?}");
    };
    let doc = document(request);
    let row = doc["values"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| {
            let state = key(&row["state"]);
            state[4][1][6] == "running" && state[4][1][4][0][1] == "1"
        })
        .expect("the running key first reached by an unobserved delay");
    assert_eq!(row["value"], json!({"numerator":"0", "denominator":"1"}));
    for states in [3, 100] {
        let mut request = request.clone();
        request["limits"]["states"] = json!(states);
        let (code, output) = run(&request);
        assert_eq!(code, 0, "the no-op lower at {states}: {output}");
        assert_eq!(output["value"], json!({"numerator":"1", "denominator":"1"}));
        let inflated = mutate(&request, |doc| {
            doc["values"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|candidate| candidate["state"] == row["state"])
                .unwrap()["value"] = json!({"numerator":"1", "denominator":"1"});
        });
        let (code, output) = run(&inflated);
        assert_eq!(
            code, 1,
            "a no-op observation has zero continuation: {output}"
        );
        assert_eq!(output["rule"], "inequality-fails");
        assert_eq!(output["at"]["product_key"], row["state"]);
    }
}

/// The finite lower on the maximum is the geometric observation policy's
/// value, never a finite exact maximum or an attaining infinite delay.
#[trace(
    "TC-639",
    "FR-1042-AC-11",
    "FR-201-AC-81",
    "FR-201-AC-82",
    "FR-201-AC-83",
    "FR-201-AC-84",
    "FR-204-AC-2",
    "FR-204-AC-22",
    "FR-204-AC-23",
    "FR-202-AC-3",
    "FSpec-FR-412-AC-43",
    "FSpec-FR-412-AC-44",
    "FSpec-FR-413-AC-20",
    "FSpec-FR-413-AC-21"
)]
#[test]
fn the_cap_two_mean_time_lower_replays_and_passes_a_fresh_checker() {
    // The helper also replays the producer's retained witness natively and
    // compares the reproduced mass before exposing its subsystem document.
    let (request, settlement) = refutation_request(
        no_operation_source(),
        &snapshot(),
        ExactProbLimits::default(),
        &no_operation_domain(),
    );
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(record) = &settlement else {
        panic!("the finite lower must settle a refutation: {settlement:?}");
    };
    assert!(matches!(record.value(), fsl_replay::TerminalValue::Refuted));
    let request = request.expect("a replayed finite lower subsystem, with no infinite ExactValue");
    let doc = document(&request);
    assert_eq!(doc["kind"], "lower");
    assert_eq!(doc["objective"]["optimization"], "maximum");
    assert_eq!(
        doc["objective"]["profile"],
        "filament.probability-objective/timed-product/v1"
    );
    assert_eq!(doc["objective"]["timed"]["route"], "digital");
    assert_eq!(doc["objective"]["timed"]["form"], "expected-elapsed");
    assert_eq!(doc["values"].as_array().unwrap().len(), 3, "{doc}");
    let mut initial = None;
    for (clock, tail, value, rank) in [
        ("0", "running", "5", 3),
        ("1", "idle-delayed", "4", 2),
        ("2", "idle-delayed", "3", 1),
    ] {
        let row = doc["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| {
                let decoded = key(&row["state"]);
                decoded[4][1][4][0][1] == clock && decoded[4][1][6] == tail
            })
            .unwrap_or_else(|| panic!("the complete cap-two {clock}/{tail} key: {doc}"));
        let decoded = key(&row["state"]);
        assert_eq!(decoded[4][1][4][0][2], "2");
        assert!(
            !decoded[1].is_null(),
            "the oracle retains its checked bound clock object"
        );
        assert!(decoded[2].is_null() && decoded[3].is_null());
        assert_eq!(
            decoded[4][1][4][0][0][2], decoded[1],
            "the clock receiver is the actual bound object"
        );
        assert_eq!(
            decoded[4][1][2], doc["objective"]["timed"]["unit"],
            "the key and objective retain the same actual unit"
        );
        assert_eq!(row["value"], json!({"numerator":value, "denominator":"1"}));
        let ranking = doc["ranking"]
            .as_array()
            .unwrap()
            .iter()
            .find(|rank| rank["state"] == row["state"])
            .expect("each finite lower row has an observation-progress rank");
        assert_eq!(ranking["rank"], rank);
        let policy = doc["policy"]
            .as_array()
            .unwrap()
            .iter()
            .find(|policy| policy["state"] == row["state"])
            .expect("each pretarget key retains the actual offered choice");
        let expected_choice = match clock {
            "0" => json!(["enter-idle-delay"]),
            "1" => json!(["idle-delay"]),
            "2" => json!({"type":"randomized", "choices":[
                {"choice":["idle-delay"], "probability":{"numerator":"3", "denominator":"4"}},
                {"choice":["idle-observe"], "probability":{"numerator":"1", "denominator":"4"}}
            ]}),
            _ => unreachable!(),
        };
        assert_eq!(policy["choice"], expected_choice);
        if clock == "0" {
            initial = Some(row["state"].clone());
        }
    }
    assert_eq!(doc["policy"].as_array().unwrap().len(), 4);
    let continuation = doc["policy"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| key(&row["state"])[4][1][6] == "idle-ready")
        .expect("the original continuation after the first observation is present");
    assert_eq!(key(&continuation["state"])[4][1][4][0][1], "2");
    assert_eq!(continuation["choice"], json!(["idle-delay"]));
    let initial = initial.unwrap();
    let states = 100;
    let mut request = request.clone();
    request["limits"]["states"] = json!(states);
    let (code, output) = run(&request);
    assert_eq!(
        code, 0,
        "finite lower accepted with {states} rows: {output}"
    );
    assert_eq!(output["value"], json!({"numerator":"5", "denominator":"1"}));
    let mut wrong_role = request.clone();
    wrong_role["claim_side"] = json!(true);
    assert_ne!(
        run(&wrong_role).0,
        0,
        "a maximum lower is counterexample evidence for this AtMost item"
    );
    let wrong_objective = mutate(&request, |doc| {
        doc["objective"]["optimization"] = json!("minimum")
    });
    assert_ne!(
        run(&wrong_objective).0,
        0,
        "the checked AtMost claim retains its maximum objective"
    );
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("ProbabilityCertificate"),
        &doc,
        "finite maximum-side MeanTime lower document",
    );
    let missing_ranking = mutate(&request, |doc| {
        doc.as_object_mut().unwrap().remove("ranking");
    });
    let (code, output) = run(&missing_ranking);
    assert_eq!(code, 1, "no observation ranking: {output}");
    assert_eq!(output["rule"], "malformed", "{output}");
    assert_eq!(output["at"]["member"], "ranking", "{output}");
    let inflated = mutate(&request, |doc| {
        let row = doc["values"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["state"] == initial)
            .unwrap();
        row["value"] = json!({"numerator":"6", "denominator":"1"});
    });
    let (code, output) = run(&inflated);
    assert_eq!(
        code, 1,
        "the fixed policy cannot certify initial 6: {output}"
    );
    assert_eq!(output["rule"], "inequality-fails", "{output}");
    let broken_rank = mutate(&request, |doc| {
        doc["ranking"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["state"] == initial)
            .unwrap()["rank"] = json!(2);
    });
    let (code, output) = run(&broken_rank);
    assert_eq!(
        code, 1,
        "the initial row needs positive smaller-rank progress: {output}"
    );
    assert_eq!(output["rule"], "rank-broken", "{output}");
    let no_observations = mutate(&request, |doc| {
        for row in doc["policy"].as_array_mut().unwrap() {
            if row["choice"]["type"] == "randomized" {
                row["choice"] = json!(["idle-delay"]);
            }
        }
        doc["policy"]
            .as_array_mut()
            .unwrap()
            .retain(|row| key(&row["state"])[4][1][6] != "idle-ready");
    });
    let (code, output) = run(&no_observations);
    assert_eq!(
        code, 2,
        "a delay-only recurrent continuation is inadmissible: {output}"
    );
    assert_eq!(output["status"], "refused");
    assert!(output.get("value").is_none());
    let no_continuation = mutate(&request, |doc| {
        doc["policy"]
            .as_array_mut()
            .unwrap()
            .retain(|row| key(&row["state"])[4][1][6] != "idle-ready");
    });
    let (code, output) = run(&no_continuation);
    assert_eq!(
        code, 2,
        "pretarget equations cannot replace the original continuation: {output}"
    );
    assert_eq!(output["status"], "refused");
    assert!(output.get("value").is_none());
}

#[trace("FR-1042-AC-11", "FR-201-AC-82", "FR-202-AC-3")]
#[test]
fn native_mean_time_replay_requires_the_offered_original_continuation() {
    let tampered = std::cell::Cell::new(false);
    let (requests, settlement) = refutation_offering(
        no_operation_source(),
        &snapshot(),
        ExactProbLimits::default(),
        &no_operation_domain(),
        &|witness| {
            tampered.set(true);
            witness.scheduler.retain(|(state, _)| {
                let decoded: Value = serde_json::from_slice(state.as_bytes()).unwrap();
                decoded[4][1][6] != "idle-ready"
            });
        },
    );
    assert!(
        tampered.get(),
        "the producer must reach the native replay seam"
    );
    assert!(requests.is_empty());
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(record) = settlement else {
        panic!("the changed continuation reaches a replay verdict: {settlement:?}");
    };
    assert!(
        matches!(
            record.value(),
            fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayRefused(
                _
            ))
        ),
        "a mismatched original policy has no replay token: {record:?}"
    );
}

#[trace("FR-1042-AC-11", "FR-202-AC-3")]
#[test]
fn a_finite_lower_equal_to_the_claim_threshold_acquires_no_replay_token() {
    let tampered = std::cell::Cell::new(false);
    let (requests, settlement) = refutation_offering(
        no_operation_source(),
        &snapshot(),
        ExactProbLimits::default(),
        &no_operation_domain(),
        &|witness| {
            tampered.set(true);
            let mut document: Value =
                serde_json::from_slice(witness.subsystem.as_ref().unwrap().as_bytes()).unwrap();
            for row in document["values"].as_array_mut().unwrap() {
                let value = row["value"]["numerator"]
                    .as_str()
                    .unwrap()
                    .parse::<u64>()
                    .unwrap();
                row["value"]["numerator"] = json!((value - 2).to_string());
            }
            let bytes =
                filament_canonical::to_vec(&document, filament_canonical::Limits::new(1_000_000))
                    .unwrap();
            witness.subsystem = Some(Box::new(
                fsl_replay::subsystem_from_bytes(
                    &bytes,
                    fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
                    &filament_exact::Cancel::new(),
                )
                .unwrap(),
            ));
        },
    );
    assert!(
        tampered.get(),
        "the producer must reach the native replay seam"
    );
    assert!(requests.is_empty());
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(record) = settlement else {
        panic!("the changed lower reaches a replay verdict: {settlement:?}");
    };
    assert!(
        matches!(
            record.value(),
            fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayParity(_))
        ),
        "an equal lower has no strict refutation token: {record:?}"
    );
}

#[trace("FR-201-AC-82", "FR-202-AC-3")]
#[test]
fn a_delay_only_original_policy_is_rejected_without_a_replay_token() {
    let tampered = std::cell::Cell::new(false);
    let (requests, settlement) = refutation_offering(
        no_operation_source(),
        &snapshot(),
        ExactProbLimits::default(),
        &no_operation_domain(),
        &|witness| {
            tampered.set(true);
            witness.scheduler.retain(|(state, _)| {
                let state: Value = serde_json::from_slice(state.as_bytes()).unwrap();
                state[4][1][6] != "idle-ready"
            });
            for (_, choice) in &mut witness.scheduler {
                if matches!(
                    choice,
                    fsl_replay::ProbabilisticSchedulerChoice::Randomized(_)
                ) {
                    *choice = fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                        fsl_replay::ProductAction::IdleDelay,
                    );
                }
            }
            let mut document: Value =
                serde_json::from_slice(witness.subsystem.as_ref().unwrap().as_bytes()).unwrap();
            let policy = document["policy"].as_array_mut().unwrap();
            policy.retain(|row| key(&row["state"])[4][1][6] != "idle-ready");
            for row in policy {
                if row["choice"]["type"] == "randomized" {
                    row["choice"] = json!(["idle-delay"]);
                }
            }
            let bytes =
                filament_canonical::to_vec(&document, filament_canonical::Limits::new(1_000_000))
                    .unwrap();
            witness.subsystem = Some(Box::new(
                fsl_replay::subsystem_from_bytes(
                    &bytes,
                    fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
                    &filament_exact::Cancel::new(),
                )
                .unwrap(),
            ));
        },
    );
    assert!(tampered.get(), "the producer reaches native policy replay");
    assert!(requests.is_empty());
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(record) = settlement else {
        panic!("the original policy has an explicit replay rejection: {settlement:?}");
    };
    assert!(
        matches!(record.value(), fsl_replay::TerminalValue::Inconclusive(
            fsl_replay::InconclusiveCause::CertificateRejected { rule, at }
        ) if *rule == fsl_replay::CertificateRule::Malformed
            && matches!(
                at.as_locus(),
                fsl_replay::CertificateLocus::CertificateMember(member)
                    if member.as_str() == "policy"
            )),
        "an inadmissible delay-only policy has no replay token: {record:?}"
    );
}

#[trace("FR-1042-AC-11", "FR-201-AC-81")]
#[test]
fn a_strict_clock_target_cannot_use_the_closed_digital_lower_route() {
    let source = no_operation_source()
        .replace("c.x >= 1 ms", "c.x > 1 ms")
        .replace("<= 3 ms", ">= 2 ms");
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 1;
    let (requests, settlement) =
        requests_with_mode(&source, &snapshot(), limits, &no_operation_domain(), false);
    assert!(
        requests.is_empty(),
        "a strict dense target has no closed digital proof"
    );
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(record) = settlement else {
        panic!("the strict dense target has an explicit bounded verdict: {settlement:?}");
    };
    assert!(
        matches!(
            record.value(),
            fsl_replay::TerminalValue::Incomplete(_) | fsl_replay::TerminalValue::Unsupported(_)
        ),
        "the strict dense target retains its actual route refusal or budget: {record:?}"
    );
}

#[trace("FR-1042-AC-11", "FR-921-AC-5")]
#[test]
fn an_invariant_keeps_the_independent_time_lock_admission_search() {
    let source = no_operation_source()
        .replace(
            "time M dense unit ms;",
            "time M dense unit ms;\ntime invariant Bounded when { not self.delivered } { self.x <= 2 ms }\n",
        )
        .replace("<= 3 ms", ">= 1 ms");
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 1;
    let (requests, settlement) =
        requests_with_mode(&source, &snapshot(), limits, &no_operation_domain(), false);
    assert!(
        requests.is_empty(),
        "the global empty-declaration fact does not apply to an invariant"
    );
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(record) = settlement else {
        panic!("admission retains its explicit state limit: {settlement:?}");
    };
    assert!(
        matches!(
            record.value(),
            fsl_replay::TerminalValue::Incomplete(_) | fsl_replay::TerminalValue::Unsupported(_)
        ),
        "the independent search retains its lock refusal or actual budget: {record:?}"
    );
}

#[trace("FR-1042-AC-11", "FR-921-AC-5")]
#[test]
fn an_urgency_keeps_the_time_lock_route_ineligible_for_the_finite_lower() {
    let source = no_operation_source()
        .replace(
            "time M dense unit ms;",
            "time M dense unit ms;\nurgent Eager when { not self.delivered };\n",
        )
        .replace("<= 3 ms", ">= 1 ms");
    let (requests, settlement) = requests_with_mode(
        &source,
        &snapshot(),
        ExactProbLimits::default(),
        &no_operation_domain(),
        false,
    );
    assert!(
        requests.is_empty(),
        "urgency is not an empty declaration set"
    );
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(record) = settlement else {
        panic!("the lock route has an explicit refusal: {settlement:?}");
    };
    assert!(
        matches!(
            record.value(),
            fsl_replay::TerminalValue::Incomplete(_) | fsl_replay::TerminalValue::Unsupported(_)
        ),
        "the independently found time lock retains its route refusal: {record:?}"
    );
}
