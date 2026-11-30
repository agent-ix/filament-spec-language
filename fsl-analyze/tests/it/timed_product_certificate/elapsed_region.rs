// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand values and independent replay for later-activation elapsed quantiles.

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine as _;
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::AnalyzeRecord;
use fsl_replay::{
    ExactProbabilityCertificateCheck, IncompleteCause, InconclusiveCause, ModelCheckLimit,
    ProbabilisticCounterexample, ProbabilisticSchedulerChoice, ProbabilityCertificateRule,
    ProbabilityDocumentLimits, ProbabilitySubsystemCertificate, ProductAction, TerminalValue,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{
    accepted, check, document, is_refuted, proved_value, ratio, rejected_rule, settle,
    settle_limited, settle_witness_tampered, PROFILES,
};
use crate::timed_world::{self, World};

const MEASURE: &str = "elapsed from holds(c.inflight) until holds(c.late) within 4 ms";

fn quantile(name: &str, q: &str, comparison: &str) -> String {
    measured_quantile(name, q, comparison, MEASURE)
}

fn measured_quantile(name: &str, q: &str, comparison: &str, measure: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under every scheduler \
         on origin {{ quantile {q} of ({measure}) {comparison} }}\n"
    )
}

/// Add the declared random argument to an existing fixture operation.
fn parameter(document: &mut Value, operation: &str, name: &str, type_ref: &str) {
    let operation_node = document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
        .iter_mut()
        .find(|node| node["name"] == operation)
        .expect("the operation exists");
    operation_node["params"] = json!([{
        "identity": timed_world::ident(&format!("Call/{operation}/{name}")),
        "name": name, "typeRef": type_ref, "presence": "required", "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
}

fn model(document: &[u8], body: &str, claims: &str) -> World {
    timed_world::world(
        document,
        PROFILES,
        &format!("{}{body}{claims}", timed_world::DENSE),
    )
}

/// The established oracle's skew fixture: first at t, fair M=2-t or M=1+t.
fn skew(claims: &str) -> World {
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        &["x", "y"],
        &[
            ("first", &["phase", "inflight", "x"]),
            ("start", &["phase", "inflight"]),
            ("left", &["phase", "late"]),
            ("right", &["phase", "late"]),
        ],
    ))
    .expect("JSON");
    parameter(
        &mut package,
        "first",
        "lost",
        "ix://filament/native/Boolean",
    );
    model(
        &serde_json::to_vec(&package).expect("package"),
        "pre First using v on M::Call::first { self.phase = 0 }\n\
         post FirstDone using v on M::Call::first { self.phase = 1 and self.inflight = lost and self.x = 0 ms }\n\
         random M::Call::first(lost) ~ { true: 1, false: 1 };\n\
         pre Start using v on M::Call::start { self.phase = 1 and not self.inflight and self.y >= 1 ms }\n\
         post Started using v on M::Call::start { self.phase = 2 and self.inflight = true }\n\
         pre Left using v on M::Call::left { self.phase = 1 and self.inflight and self.y >= 2 ms }\n\
         post LeftDone using v on M::Call::left { self.phase = 3 and self.late = true }\n\
         pre Right using v on M::Call::right { self.phase = 2 and self.x >= 2 ms }\n\
         post RightDone using v on M::Call::right { self.phase = 3 and self.late = true }\n\
         time invariant Initial when { self.phase = 0 } { self.y <= 1 ms }\n\
         time invariant Lost when { self.phase = 1 and self.inflight } { self.y <= 2 ms }\n\
         time invariant Kept when { self.phase = 1 and not self.inflight } { self.y <= 1 ms }\n\
         time invariant Started when { self.phase = 2 } { self.x <= 2 ms }\n",
        claims,
    )
}

fn proof(world: &World, claim: &str, value: Rational, kind: &str) -> Value {
    let record = settle(world, claim);
    assert_eq!(proved_value(&record), value, "{claim}: {record:#?}");
    let doc = document(&record);
    assert_eq!(doc["objective"]["timed"]["route"], "region", "{claim}");
    assert_eq!(doc["objective"]["timed"]["form"], "elapsed-quantile");
    if kind == "lower" {
        assert!(doc["kind"] == "exact" || doc["kind"] == "lower", "{doc}");
    } else {
        assert_eq!(doc["kind"], kind, "{claim}");
    }
    assert!(accepted(world, claim, &doc), "independent checker: {claim}");
    doc
}

fn refutation(world: &World, claim: &str, mass: Rational) -> ProbabilisticCounterexample {
    let record = settle(world, claim);
    assert!(is_refuted(&record), "{claim}: {record:#?}");
    let reproduced = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the checker retained a reproduced refutation");
    assert_eq!(*reproduced.mass(), mass, "{claim}");
    reproduced.evidence().clone()
}

fn parity(record: &AnalyzeRecord) {
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Inconclusive(
                InconclusiveCause::ReplayParity(_)
            ))
        ),
        "tampered evidence must settle replay-parity: {record:#?}"
    );
    assert!(record.probabilistic_counterexample.is_none());
}

fn key(row: &Value) -> Value {
    let bytes = URL_SAFE_NO_PAD
        .decode(row["state"].as_str().expect("encoded key"))
        .expect("base64 key");
    serde_json::from_slice(&bytes).expect("product key")
}

fn set_key(row: &mut Value, key: &Value) {
    row["state"] = json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(key).expect("key")));
}

#[trace("FR-877-AC-7", "FR-877-AC-8")]
#[test]
fn elapsed_region_skew_dense_interior_and_both_quantile_forms() {
    let claims = [
        quantile("Interior", "0.4", "<= 1 ms"),
        quantile("Lower", "0.4", "<= 1.5 ms"),
        quantile("Upper", "0.6", ">= 1.5 ms"),
        quantile("PositiveMax", "0.4", ">= 1.5 ms"),
        quantile("LowerEquality", "0.5", "<= 1.5 ms"),
        quantile("UpperEquality", "0.5", ">= 1.5 ms"),
    ]
    .concat();
    let world = skew(&claims);
    // An interior t makes both M>1, whereas either endpoint gives CDF=1/2.
    let interior = refutation(&world, "Interior", ratio(1, 1));
    assert!(
        interior.subsystem.is_none(),
        "the acyclic policy has finite support"
    );
    assert_eq!(interior.paths.len(), 2, "both fair outcomes are replayed");
    proof(&world, "Lower", ratio(1, 10), "lower");
    proof(&world, "Upper", ratio(-1, 10), "upper");
    refutation(&world, "PositiveMax", ratio(1, 2));
    proof(&world, "LowerEquality", ratio(0, 1), "lower");
    refutation(&world, "UpperEquality", ratio(1, 2));
}

#[trace("FR-877-AC-9")]
#[test]
fn elapsed_region_skew_documents_bind_route_values_and_complete_keys() {
    for (claim, q, comparison, value, kind) in [
        ("Lower", "0.4", "<= 1.5 ms", ratio(1, 10), "lower"),
        ("Upper", "0.6", ">= 1.5 ms", ratio(-1, 10), "upper"),
    ] {
        let world = skew(&quantile(claim, q, comparison));
        let honest = proof(&world, claim, value, kind);
        let mut digital = honest.clone();
        digital["objective"]["timed"]["route"] = json!("digital");
        assert_eq!(
            rejected_rule(&world, claim, &digital),
            ProbabilityCertificateRule::ObjectiveMismatch
        );
        let mut value = honest.clone();
        let rows = value["values"].as_array_mut().expect("values");
        let row = rows
            .iter_mut()
            .find(|row| {
                let product = key(row);
                product[5][2] == "inactive"
                    && product[4][1][6] == "running"
                    && product[4][1][4]
                        .as_array()
                        .expect("clocks")
                        .iter()
                        .all(|clock| clock[1] == "0" && clock[3] == "0")
            })
            .expect("initial value at both model clocks zero");
        row["value"] = if kind == "upper" {
            json!({"numerator": "-1", "denominator": "1"})
        } else {
            json!({"numerator": "1", "denominator": "1"})
        };
        assert_eq!(
            rejected_rule(&world, claim, &value),
            ProbabilityCertificateRule::InequalityFails
        );
        let mut missing = honest.clone();
        missing["values"]
            .as_array_mut()
            .expect("values")
            .pop()
            .expect("reachable row");
        assert_eq!(
            rejected_rule(&world, claim, &missing),
            ProbabilityCertificateRule::Malformed
        );
        for change_phase in [false, true] {
            let mut changed = honest.clone();
            let row = changed["values"]
                .as_array_mut()
                .expect("values")
                .iter_mut()
                .find(|row| key(row)[5][2] == "active")
                .expect("active row");
            let mut product = key(row);
            if change_phase {
                product[5][2] = json!("complete");
            } else {
                product[4][1][5][3] = json!("999");
            }
            set_key(row, &product);
            assert_eq!(
                rejected_rule(&world, claim, &changed),
                ProbabilityCertificateRule::Malformed
            );
        }
    }
}

#[trace("FR-877-AC-9")]
#[test]
fn elapsed_region_finite_refutation_replays_action_delay_draw_and_full_support() {
    let world = skew(&quantile("Interior", "0.4", "<= 1 ms"));
    for mutation in 0..5 {
        let changed = settle_witness_tampered(&world, "Interior", move |witness| {
            assert_eq!(witness.paths.len(), 2, "complete fair policy tree");
            match mutation {
                0 => witness.paths[0].steps[0].choice = ProductAction::TerminalStutter,
                1 => {
                    let step = witness.paths[0]
                        .steps
                        .iter_mut()
                        .find(|step| !step.elapsed.is_zero())
                        .expect("the interior policy delays");
                    step.elapsed = step.elapsed.add(&ratio(1, 1));
                }
                2 => {
                    let step = witness.paths[0]
                        .steps
                        .iter_mut()
                        .find(|step| step.draw.is_some())
                        .expect("the fair branch has a draw");
                    step.draw = None;
                }
                3 => {
                    witness.paths[0]
                        .steps
                        .last_mut()
                        .expect("terminal step")
                        .post_key = witness.initial_key.clone()
                }
                4 => {
                    witness.paths.pop().expect("positive fair outcome");
                }
                _ => unreachable!("five mutations"),
            }
        });
        parity(&changed);
    }
}

/// A mandatory later start and a mandatory completion exactly `after` later.
fn pair(after: &str, claims: &str) -> World {
    pair_with_guard(after, "", claims)
}

fn pair_with_guard(after: &str, guard: &str, claims: &str) -> World {
    model(
        &timed_world::document(&["x"], &[("go", &["phase", "inflight", "x"]), ("done", &["phase", "late"])]),
        &format!(
            "pre Go using v on M::Call::go {{ self.phase = 0 and self.x >= 1 ms{guard} }}\n\
             post Went using v on M::Call::go {{ self.phase = 1 and self.inflight = true and self.x = 0 ms }}\n\
             pre Done using v on M::Call::done {{ self.phase = 1 and self.x >= {after} }}\n\
             post Finished using v on M::Call::done {{ self.phase = 2 and self.late = true }}\n\
             time invariant Before when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
             time invariant During when {{ self.phase = 1 }} {{ self.x <= {after} }}\n"
        ),
        claims,
    )
}

#[trace("FR-922-AC-1", "FR-877-AC-10", "FR-877-AC-12")]
#[test]
fn elapsed_region_negative_model_clock_guard_keeps_the_dense_value_and_lcd_keys() {
    let world = pair_with_guard(
        "1 ms",
        " and self.x >= -0.5 ms",
        &quantile("One", "0.5", "<= 1 ms"),
    );
    // Clocks are nonnegative, so this extra lower guard changes no run:
    // activation is at 1 ms and completion is exactly 1 ms later.
    let doc = proof(&world, "One", ratio(1, 2), "lower");
    assert_eq!(
        doc["objective"]["timed"]["scale"], "2",
        "the negative comparison still contributes its denominator to the LCD"
    );
    for row in doc["values"].as_array().expect("values") {
        let product = key(row);
        let clocks = product[4][1][4].as_array().expect("model clocks");
        assert_eq!(clocks.len(), 1);
        assert_eq!(clocks[0][0][1], "x");
        assert_eq!(
            clocks[0][2], "3",
            "the largest nonnegative comparison is 1 ms, scaled to 2, with cap 3"
        );
    }
}

#[trace("FR-877-AC-10", "FR-877-AC-12")]
#[test]
fn elapsed_region_source_continues_after_absorbing_measure_completion() {
    let world = pair("1 ms", &quantile("One", "0.5", "<= 1 ms"));
    let doc = proof(&world, "One", ratio(1, 2), "lower");
    assert!(doc["values"]
        .as_array()
        .expect("values")
        .iter()
        .any(|row| key(row)[5][2] == "complete"));
    // The unbounded legal source tail after `done` makes stopping at `go` illegal.
    // A source graph truncated at measure absorption would wrongly lower MIN to -1/2.
}

#[trace("FR-877-AC-10")]
#[test]
fn elapsed_region_completion_at_window_and_first_crossing_are_distinct() {
    let boundary = pair("4 ms", &quantile("AtWindow", "0.5", "<= 4 ms"));
    let doc = proof(&boundary, "AtWindow", ratio(1, 2), "lower");
    let complete = doc["values"]
        .as_array()
        .expect("values")
        .iter()
        .filter(|row| key(row)[5][2] == "complete")
        .collect::<Vec<_>>();
    assert!(!complete.is_empty());
    for row in complete {
        let product = key(row);
        assert_eq!(product[4][1][5][2], "4");
        assert_eq!(product[4][1][5][3], "0");
        assert_eq!(product[4][1][4][0][1], "4");
        assert_eq!(
            product[4][1][4][0][3], "0",
            "completed keys cannot keep traversing clocks"
        );
    }
    let beyond = pair("5 ms", &quantile("PastWindow", "0.5", "<= 4 ms"));
    refutation(&beyond, "PastWindow", ratio(1, 1));
    let upper = pair("5 ms", &quantile("Censored", "0.5", ">= 4 ms"));
    let doc = proof(&upper, "Censored", ratio(-1, 2), "upper");
    let censored: Vec<_> = doc["values"]
        .as_array()
        .expect("values")
        .iter()
        .filter(|row| key(row)[5][2] == "censored")
        .collect();
    assert!(
        !censored.is_empty(),
        "crossing W retains frozen censored keys"
    );
    assert!(censored
        .iter()
        .all(|row| row["value"] == json!({"numerator": "-1", "denominator": "2"})));
    let negative = pair(
        "1 ms",
        &(quantile("NegativeLower", "0.5", "<= -1 ms")
            + &quantile("NegativeUpper", "0.5", ">= -1 ms")),
    );
    refutation(&negative, "NegativeLower", ratio(1, 1));
    proof(&negative, "NegativeUpper", ratio(-1, 2), "upper");
}

#[trace("FR-877-AC-6")]
#[test]
fn elapsed_region_unreachable_later_activation_keeps_value_free_vacuity() {
    let measure = "elapsed from holds(c.retried) until holds(c.late) within 4 ms";
    let claims = measured_quantile("VacuousLower", "0.5", "<= 2 ms", measure)
        + &measured_quantile("VacuousUpper", "0.5", ">= 2 ms", measure);
    let world = pair("2 ms", &claims);
    for claim in ["VacuousLower", "VacuousUpper"] {
        let record = settle(&world, claim);
        assert!(
            matches!(
                record.terminal().map(|terminal| terminal.value()),
                Some(TerminalValue::Proved {
                    basis: fsl_replay::ProofBasis::Exhaustive,
                    certification: fsl_replay::Certification::Certified,
                })
            ),
            "{record:#?}"
        );
        let doc = document(&record);
        assert_eq!(doc["objective"]["timed"]["route"], "region");
        assert_eq!(doc["kind"], "conditional");
        assert_eq!(doc["conditional"], json!({"mode": "vacuous"}));
        assert_eq!(doc["objective"]["targets"], json!([]));
        assert_eq!(doc["values"], json!([]));
        assert_eq!(doc["ranking"], json!([]));
        let checked = check(&world, claim, &doc);
        assert!(
            matches!(
                checked,
                Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(_))
            ),
            "{checked:#?}"
        );
    }
}

#[trace("FR-877-AC-10")]
#[test]
fn elapsed_region_measure_clock_survives_later_source_clock_resets() {
    let world = model(
        &timed_world::document(&["x"], &[("go", &["phase", "inflight", "x"]), ("again", &["phase", "x"]), ("done", &["phase", "late"])]),
        "pre Go using v on M::Call::go { self.phase = 0 and self.x >= 1 ms }\n\
         post Went using v on M::Call::go { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre Again using v on M::Call::again { self.phase = 1 and self.x >= 1 ms }\n\
         post Reset using v on M::Call::again { self.phase = 2 and self.x = 0 ms }\n\
         pre Done using v on M::Call::done { self.phase = 2 and self.x >= 1 ms }\n\
         post Finished using v on M::Call::done { self.phase = 3 and self.late = true }\n\
         time invariant Wait when { self.phase < 3 } { self.x <= 1 ms }\n",
        &quantile("Two", "0.5", ">= 1.5 ms"),
    );
    proof(&world, "Two", ratio(-1, 2), "upper");
}

#[trace("FR-877-AC-10")]
#[test]
fn elapsed_region_traversal_does_not_repeat_activation_or_reset_the_measure() {
    let operations: &[(&str, &[&str])] = &[
        ("go", &["phase", "inflight", "x"]),
        ("middle", &["phase"]),
        ("done", &["phase", "late"]),
    ];
    let body = "pre Go using v on M::Call::go { self.phase = 0 and self.x >= 1 ms }\n\
         post Went using v on M::Call::go { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre Middle using v on M::Call::middle { self.phase = 1 and self.x >= 2 ms }\n\
         post MiddleDone using v on M::Call::middle { self.phase = 2 }\n\
         pre Done using v on M::Call::done { self.phase = 2 and self.x >= 3 ms }\n\
         post Finished using v on M::Call::done { self.phase = 3 and self.late = true }\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant MiddleWait when { self.phase = 1 } { self.x <= 2 ms }\n\
         time invariant LastWait when { self.phase = 2 } { self.x <= 3 ms }\n";
    // `inflight` stays true through every traversed region and `middle`.
    // Only its first actual observation starts the measure: M remains 3 ms.
    let claims = quantile("Three", "0.5", ">= 2.5 ms");
    let world = model(&timed_world::document(&["x"], operations), body, &claims);
    proof(&world, "Three", ratio(-1, 2), "upper");
}

fn active_tail(invariant: &str, claims: &str) -> World {
    model(
        &timed_world::document(&["x"], &[("go", &["phase", "inflight", "x"])]),
        &format!(
            "pre Go using v on M::Call::go {{ self.phase = 0 and self.x >= 1 ms }}\n\
             post Went using v on M::Call::go {{ self.phase = 1 and self.inflight = true and self.x = 0 ms }}\n\
             time invariant Before when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
             {invariant}"
        ),
        claims,
    )
}

#[trace("FR-877-AC-10")]
#[test]
fn elapsed_region_active_idle_and_closed_or_strict_source_locks_pay_censor_reward() {
    for invariant in [
        "",
        "time invariant Lock when { self.phase = 1 } { self.x <= 1 ms }\n",
        "time invariant Lock when { self.phase = 1 } { self.x < 1 ms }\n",
    ] {
        let claims = quantile("Lower", "0.5", "<= 4 ms") + &quantile("Upper", "0.5", ">= 4 ms");
        let world = active_tail(invariant, &claims);
        refutation(&world, "Lower", ratio(1, 1));
        let doc = proof(&world, "Upper", ratio(-1, 2), "upper");
        assert!(
            doc["values"]
                .as_array()
                .expect("values")
                .iter()
                .any(|row| key(row)[4][1][6] == "idle-entry"),
            "idle and stop-at-lock summaries retain their source entry key"
        );
    }
}

#[trace("FR-877-AC-10")]
#[test]
fn elapsed_region_real_state_limit_never_emits_numeric_region_evidence() {
    let world = skew(&quantile("Lower", "0.4", "<= 1.5 ms"));
    let record = settle_limited(&world, "Lower", |limits| limits.model.limits.max_states = 1);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ExactProbMaxStates,
                ..
            }))
        ),
        "{record:#?}"
    );
    assert!(record
        .terminal()
        .expect("terminal")
        .exact_certificate_document()
        .is_none());
}

/// `skip` is inactive; `go` completes at 2, or fairly at 1/2 when `fair`.
fn skip_go(fair: bool, pulse: bool, claims: &str) -> World {
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("go", &["phase", "inflight", "retried", "x"]),
            ("skip", &["phase"]),
            ("done", &["phase", "late"]),
            ("pulse", &["x"]),
        ],
    ))
    .expect("JSON");
    if fair {
        parameter(&mut package, "go", "lost", "ix://filament/native/Boolean");
    }
    let retried = if fair { "lost" } else { "false" };
    let random = if fair {
        "random M::Call::go(lost) ~ { true: 1, false: 1 };\n"
    } else {
        ""
    };
    let initial = if pulse {
        "pre Skip using v on M::Call::skip { false }\n\
         pre Pulse using v on M::Call::pulse { self.phase = 0 and self.x >= 1 ms }\n\
         post Pulsed using v on M::Call::pulse { self.x = 0 ms }\n"
    } else {
        "pre Skip using v on M::Call::skip { self.phase = 0 and self.x >= 1 ms }\n\
         pre Pulse using v on M::Call::pulse { false }\n\
         post Pulsed using v on M::Call::pulse { self.x = 0 ms }\n"
    };
    model(&serde_json::to_vec(&package).expect("package"), &format!(
        "pre Go using v on M::Call::go {{ self.phase = 0 and self.x >= 1 ms }}\n\
         post Went using v on M::Call::go {{ self.phase = 1 and self.inflight = true and self.retried = {retried} and self.x = 0 ms }}\n\
         {random}{initial}\
         post Skipped using v on M::Call::skip {{ self.phase = 3 }}\n\
         pre Done using v on M::Call::done {{ self.phase = 1 and ((self.retried and self.x >= 1 ms) or (not self.retried and self.x >= 2 ms)) }}\n\
         post Finished using v on M::Call::done {{ self.phase = 2 and self.late = true }}\n\
         time invariant Before when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         time invariant Early when {{ self.phase = 1 and self.retried }} {{ self.x <= 1 ms }}\n\
         time invariant Late when {{ self.phase = 1 and not self.retried }} {{ self.x <= 2 ms }}\n"
    ), claims)
}

#[trace("FR-877-AC-11")]
#[test]
fn elapsed_region_zero_upper_bound_is_proved_when_only_inactive_choices_are_tight() {
    let world = skip_go(false, false, &quantile("Inactive", "0.5", ">= 1.5 ms"));
    proof(&world, "Inactive", ratio(0, 1), "upper");
}

#[trace("FR-877-AC-13")]
#[test]
fn elapsed_region_zero_upper_bound_extracts_activating_tight_choice_over_inactive_tie() {
    let world = skip_go(true, false, &quantile("Tie", "0.5", ">= 1.5 ms"));
    let witness = refutation(&world, "Tie", ratio(1, 2));
    assert!(witness.subsystem.is_none());
    assert_eq!(
        witness.paths.len(),
        2,
        "the activating policy replays both fair outcomes"
    );
    assert!(witness
        .paths
        .iter()
        .all(|path| path.steps.iter().any(|step| step
            .action
            .as_ref()
            .is_some_and(|action| action.operation.contains("Call/go")))));
}

#[trace("FR-877-AC-16")]
#[test]
fn elapsed_region_inactive_divergent_pulses_attain_zero_without_a_quiescent_tail() {
    let world = skip_go(false, true, &quantile("Pulse", "0.5", ">= 1.5 ms"));
    let doc = proof(&world, "Pulse", ratio(0, 1), "upper");
    for row in doc["values"].as_array().expect("values") {
        let product = key(row);
        let clocks = product[4][1][4].as_array().expect("model clocks");
        assert_eq!(
            clocks.len(),
            1,
            "the private progress clock is not a certificate model clock"
        );
        assert!(clocks.iter().all(|clock| clock[0][1] == "x"));
        assert_eq!(
            product[4][1][5][0], "elapsed",
            "no private tick claim clock is exported"
        );
    }
}

/// Urgent retry has full kernel {early:1/4, late:1/4, retry:1/2}.
/// The internal toggle adds a real end component; fallback censors the measure.
fn geometric(inactive_component: bool, claims: &str) -> World {
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("first", &["phase", "inflight", "x"]),
            ("retry", &["phase"]),
            ("fallback", &["phase"]),
            ("early", &["late"]),
            ("late", &["late"]),
            ("toggle", &["retried"]),
        ],
    ))
    .expect("JSON");
    parameter(
        &mut package,
        "retry",
        "outcome",
        &timed_world::ident("Phase"),
    );
    let first_at = if inactive_component { "0 ms" } else { "1 ms" };
    let toggle = if inactive_component {
        "self.phase = 0 or self.phase = 1"
    } else {
        "self.phase = 1"
    };
    model(&serde_json::to_vec(&package).expect("package"), &format!(
        "pre First using v on M::Call::first {{ self.phase = 0 and not self.inflight and self.x >= {first_at} }}\n\
         post Started using v on M::Call::first {{ self.phase = 1 and self.inflight = true and self.x = 0 ms }}\n\
         pre Retry using v on M::Call::retry {{ self.phase = 1 }}\n\
         post Retried using v on M::Call::retry {{ self.phase = (if outcome = 0 then 2 else if outcome = 1 then 3 else 1) }}\n\
         random M::Call::retry(outcome) ~ {{ 0: 1, 1: 1, 2: 2 }};\n\
         pre Fallback using v on M::Call::fallback {{ self.phase = 1 }}\n\
         post FellBack using v on M::Call::fallback {{ self.phase = 0 }}\n\
         pre Early using v on M::Call::early {{ self.phase = 2 and not self.late and self.x >= 1 ms }}\n\
         post EarlyDone using v on M::Call::early {{ self.late = true }}\n\
         pre Late using v on M::Call::late {{ self.phase = 3 and not self.late and self.x >= 2 ms }}\n\
         post LateDone using v on M::Call::late {{ self.late = true }}\n\
         pre Toggle using v on M::Call::toggle {{ {toggle} }}\n\
         post Toggled using v on M::Call::toggle {{ self.retried = not self.retried }}\n\
         time invariant Before when {{ self.phase = 0 and not self.inflight }} {{ self.x <= {first_at} }}\n\
         time invariant Urgent when {{ self.phase = 1 }} {{ self.x <= 0 ms }}\n\
         time invariant EarlyWait when {{ self.phase = 2 and not self.late }} {{ self.x <= 1 ms }}\n\
         time invariant LateWait when {{ self.phase = 3 and not self.late }} {{ self.x <= 2 ms }}\n"
    ), claims)
}

fn document_limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        states: 4096,
        edges: 65_536,
        ..super::limits()
    }
}

fn subsystem(witness: &ProbabilisticCounterexample) -> Value {
    assert!(
        witness.paths.is_empty(),
        "cyclic equality requires a subsystem, not a finite truncation"
    );
    serde_json::from_slice(
        witness
            .subsystem
            .as_ref()
            .expect("cyclic subsystem")
            .as_bytes(),
    )
    .expect("elapsed certificate document")
}

fn replace_subsystem(witness: &mut ProbabilisticCounterexample, doc: &Value) {
    witness.subsystem = Some(Box::new(
        ProbabilitySubsystemCertificate::from_bytes(
            &serde_json::to_vec(doc).expect("document"),
            document_limits(),
            &Cancel::new(),
        )
        .expect("the tampered document remains syntactically admitted"),
    ));
}

fn action_is(action: &ProductAction, operation: &str) -> bool {
    let bytes = action.to_bytes().expect("action body");
    let text = std::str::from_utf8(&bytes).expect("UTF-8 action body");
    text.contains(&format!("/{operation}\""))
}

/// Change only a fixture operation's identity in the existing canonical action.
fn substitute_operation(action: &ProductAction, from: &str, to: &str) -> ProductAction {
    assert!(action_is(action, from));
    let bytes = action.to_bytes().expect("action body");
    let text = std::str::from_utf8(&bytes).expect("UTF-8 action body");
    ProductAction::parse(
        text.replace(&format!("/{from}\""), &format!("/{to}\""))
            .as_bytes(),
    )
    .expect("the replacement is a canonical scheduled action")
}

#[trace("FR-877-AC-14")]
#[trace("FR-877-AC-18")]
#[test]
fn elapsed_region_geometric_equality_uses_a_finite_cyclic_subsystem() {
    let world = geometric(false, &quantile("Equality", "0.5", ">= 1.5 ms"));
    // Retrying forever has probability 0. Each eventual completion is early or
    // late with probability 1/2, so the exact signed expectation is 0.
    let witness = refutation(&world, "Equality", ratio(1, 2));
    let doc = subsystem(&witness);
    assert_eq!(doc["kind"], "exact");
    assert_eq!(doc["objective"]["timed"]["form"], "elapsed-quantile");
    assert_eq!(doc["objective"]["timed"]["route"], "region");
    assert!(witness.scheduler.iter().any(|(_, choice)| matches!(choice,
        ProbabilisticSchedulerChoice::Deterministic(action) if action_is(action, "retry"))));
    assert!(
        witness
            .scheduler
            .iter()
            .all(|(_, choice)| matches!(choice, ProbabilisticSchedulerChoice::Deterministic(_))),
        "offered quotient rows are deterministic"
    );
    assert!(
        witness
            .scheduler
            .windows(2)
            .all(|rows| rows[0].0 < rows[1].0),
        "complete-key order"
    );
    assert!(
        doc["values"]
            .as_array()
            .expect("values")
            .iter()
            .any(|row| key(row)[5][2] == "active"
                && row["value"] == json!({"numerator": "0", "denominator": "1"})),
        "the active retry component has equality value 0"
    );
    assert_eq!(
        rejected_rule(&world, "Equality", &doc),
        ProbabilityCertificateRule::InequalityFails,
        "counterexample-role exact chain values do not certify the claim in proof role"
    );
    let typed = fsl_replay::read_probability_certificate(
        witness.subsystem.as_ref().expect("subsystem").as_bytes(),
        document_limits(),
        &Cancel::new(),
    )
    .expect("the normal reader admits exact elapsed subsystem syntax");
    let proof_bytes =
        fsl_replay::write_probability_certificate(&typed, document_limits(), &Cancel::new())
            .expect("the claim-role maximum writer");
    let proof_doc: Value = serde_json::from_slice(&proof_bytes).expect("proof document");
    assert_eq!(
        proof_doc["kind"], "upper",
        "normal maximum proof role remains upper"
    );
    fsl_replay::read_probability_certificate(&proof_bytes, document_limits(), &Cancel::new())
        .expect("upper elapsed proof syntax remains admitted");
    let recipe_bytes =
        fsl_replay::write_elapsed_quantile_subsystem(&typed, document_limits(), &Cancel::new())
            .expect("the counterexample-role exact writer");
    let recipe_doc: Value = serde_json::from_slice(&recipe_bytes).expect("recipe document");
    assert_eq!(recipe_doc["kind"], "exact");
    assert_eq!(
        recipe_doc["objective"]["optimization"],
        proof_doc["objective"]["optimization"]
    );
}

#[trace("FR-877-AC-18")]
#[test]
fn elapsed_region_cyclic_recipe_rejects_changed_exit_internal_choice_and_missing_component() {
    let world = geometric(false, &quantile("Equality", "0.5", ">= 1.5 ms"));
    for mutation in 0..4 {
        let changed = settle_witness_tampered(&world, "Equality", move |witness| {
            let index = witness
                .scheduler
                .iter()
                .position(|(_, choice)| {
                    matches!(choice,
                ProbabilisticSchedulerChoice::Deterministic(action) if action_is(action, "retry"))
                })
                .expect("retry exit owner row");
            match mutation {
                0 | 1 => {
                    let ProbabilisticSchedulerChoice::Deterministic(action) =
                        &witness.scheduler[index].1
                    else {
                        panic!("deterministic recipe");
                    };
                    let replacement = substitute_operation(
                        action,
                        "retry",
                        if mutation == 0 { "fallback" } else { "toggle" },
                    );
                    witness.scheduler[index].1 =
                        ProbabilisticSchedulerChoice::Deterministic(replacement);
                }
                2 => {
                    witness.scheduler.remove(index);
                }
                3 => {
                    let ProbabilisticSchedulerChoice::Deterministic(action) =
                        &witness.scheduler[index].1
                    else {
                        panic!("deterministic recipe");
                    };
                    witness.scheduler[index].1 = ProbabilisticSchedulerChoice::Randomized(vec![(
                        action.clone(),
                        ratio(1, 1),
                    )]);
                }
                _ => unreachable!("four mutations"),
            }
        });
        parity(&changed);
    }
}

#[trace("FR-877-AC-18")]
#[test]
fn elapsed_region_cyclic_subsystem_cannot_drop_or_reprice_full_outcome_support() {
    let world = geometric(false, &quantile("Equality", "0.5", ">= 1.5 ms"));
    for mutation in 0..3 {
        let changed = settle_witness_tampered(&world, "Equality", move |witness| {
            let mut doc = subsystem(witness);
            let rows = doc["values"].as_array_mut().expect("values");
            match mutation {
                0 => {
                    rows.pop().expect("reachable value row");
                }
                1 => {
                    let index = rows
                        .iter()
                        .position(|row| {
                            row["value"] == json!({"numerator": "-1", "denominator": "2"})
                        })
                        .expect("negative completion outcome");
                    rows.remove(index);
                }
                2 => {
                    let mut changed = 0;
                    for row in rows {
                        if row["value"] == json!({"numerator": "-1", "denominator": "2"}) {
                            row["value"] = json!({"numerator": "1", "denominator": "2"});
                            changed += 1;
                        }
                    }
                    assert!(
                        changed > 0,
                        "the full draw kernel includes a negative terminal"
                    );
                }
                _ => unreachable!("three mutations"),
            }
            replace_subsystem(witness, &doc);
        });
        parity(&changed);
    }
}

#[trace("FR-877-AC-18")]
#[test]
fn elapsed_region_inactive_zero_time_component_cannot_omit_its_required_exit() {
    let world = geometric(true, &quantile("Equality", "0.5", ">= 1.5 ms"));
    refutation(&world, "Equality", ratio(1, 2));
    let changed = settle_witness_tampered(&world, "Equality", |witness| {
        let index = witness
            .scheduler
            .iter()
            .position(|(_, choice)| {
                matches!(choice,
            ProbabilisticSchedulerChoice::Deterministic(action) if action_is(action, "first"))
            })
            .expect("the nonprogressive inactive component needs its activating exit");
        witness.scheduler.remove(index);
    });
    parity(&changed);
}

#[trace("FR-877-AC-15")]
#[test]
fn elapsed_region_active_zero_time_toggle_must_exit_through_normalized_kernels() {
    let claims = [
        super::quantile("AtMostTwo", "0.5", "<= 2 ms"),
        super::quantile("AtMostOne", "0.5", "<= 1 ms"),
        super::quantile("AtLeastOne", "0.5", ">= 1 ms"),
        super::quantile("Tight", "0.9", ">= 2 ms"),
    ]
    .concat();
    let world = super::retx_with(
        &[("send", &["late", "x"]), ("toggle", &["retried"])],
        super::GUARD,
        true,
        super::TOGGLE,
        &claims,
    );
    let lower = settle(&world, "AtMostTwo");
    assert_eq!(proved_value(&lower), ratio(2, 5));
    assert!(accepted(&world, "AtMostTwo", &document(&lower)));
    refutation(&world, "AtMostOne", ratio(1, 1));
    let upper = proof(&world, "AtLeastOne", ratio(-1, 2), "upper");
    refutation(&world, "Tight", ratio(9, 10));
    // An active toggle can loop at zero time, but that stay is inadmissible.
    // The zero assignment satisfies its internal equations and still fails
    // the independently normalized exit bound for this signed objective.
    let mut forged = upper;
    let mut changed = 0;
    for row in forged["values"].as_array_mut().expect("values") {
        if key(row)[5][2] == "active" {
            row["value"] = json!({"numerator": "0", "denominator": "1"});
            changed += 1;
        }
    }
    assert!(changed > 0);
    assert_eq!(
        rejected_rule(&world, "AtLeastOne", &forged),
        ProbabilityCertificateRule::InequalityFails
    );
}

#[trace("FR-877-AC-17")]
#[test]
fn elapsed_region_probability_zero_divergent_retry_does_not_make_a_global_source_lock() {
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("go", &["phase", "inflight", "x"]),
            ("retry", &["phase", "late", "x"]),
        ],
    ))
    .expect("JSON");
    parameter(
        &mut package,
        "retry",
        "again",
        "ix://filament/native/Boolean",
    );
    let world = model(&serde_json::to_vec(&package).expect("package"),
        "pre Go using v on M::Call::go { self.phase = 0 and self.x >= 1 ms }\n\
         post Went using v on M::Call::go { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre Retry using v on M::Call::retry { self.phase = 1 and self.x >= 1 ms }\n\
         post Retried using v on M::Call::retry { self.phase = (if again then 1 else 2) and self.late = not again and self.x = 0 ms }\n\
         random M::Call::retry(again) ~ { true: 1, false: 1 };\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant RetryWait when { self.phase = 1 } { self.x <= 1 ms }\n\
         time invariant Locked when { self.phase = 2 } { self.x <= 0 ms }\n",
        &quantile("Half", "0.4", "<= 1 ms"));
    proof(&world, "Half", ratio(1, 10), "lower");
}

fn workload_quantile(name: &str, q: &str, comparison: &str) -> String {
    quantile(name, q, comparison).replace("under every scheduler", "under Weights")
}

/// The workload chooses an urgent early/late identity with weights 1:3.
/// Its free initial delay leaves residual region choices, but M is 1 or 2 ms.
fn weighted_completions(claims: &str) -> World {
    model(
        &timed_world::document(&["x"], &[
            ("first", &["phase", "inflight", "x"]), ("chooseEarly", &["phase"]),
            ("chooseLate", &["phase"]), ("early", &["late"]), ("late", &["late"]),
        ]),
        "pre First using v on M::Call::first { self.phase = 0 }\n\
         post Started using v on M::Call::first { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre ChooseEarly using v on M::Call::chooseEarly { self.phase = 1 }\n\
         post ChoseEarly using v on M::Call::chooseEarly { self.phase = 2 }\n\
         pre ChooseLate using v on M::Call::chooseLate { self.phase = 1 }\n\
         post ChoseLate using v on M::Call::chooseLate { self.phase = 3 }\n\
         pre Early using v on M::Call::early { self.phase = 2 and not self.late and self.x >= 1 ms }\n\
         post EarlyDone using v on M::Call::early { self.late = true }\n\
         pre Late using v on M::Call::late { self.phase = 3 and not self.late and self.x >= 2 ms }\n\
         post LateDone using v on M::Call::late { self.late = true }\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant Urgent when { self.phase = 1 } { self.x <= 0 ms }\n\
         time invariant EarlyWait when { self.phase = 2 and not self.late } { self.x <= 1 ms }\n\
         time invariant LateWait when { self.phase = 3 and not self.late } { self.x <= 2 ms }\n\
         workload Weights on M { weight Call::first = 1; weight Call::chooseEarly = 1; \
             weight Call::chooseLate = 3; weight Call::early = 1; weight Call::late = 1; }\n",
        claims,
    )
}

#[trace("FR-877-AC-5", "FR-920-AC-4")]
#[test]
fn elapsed_region_workload_rebuilds_weighted_identities_and_signed_residual_objectives() {
    let claims = workload_quantile("Lower", "0.2", "<= 1 ms")
        + &workload_quantile("Upper", "0.5", ">= 1.5 ms")
        + &workload_quantile("LowerRefuted", "0.3", "<= 1 ms")
        + &workload_quantile("UpperRefuted", "0.2", ">= 1.5 ms");
    let world = weighted_completions(&claims);
    // P(M<=1)=P(M<1.5)=1/4. The shifted MIN is 1/4-1/5=1/20;
    // the shifted MAX is 1/4-1/2=-1/4, independent of the first delay.
    for (claim, value, kind, optimization) in [
        ("Lower", ratio(1, 20), "lower", "workload-minimum"),
        ("Upper", ratio(-1, 4), "upper", "workload-maximum"),
    ] {
        let doc = proof(&world, claim, value, kind);
        assert_eq!(doc["objective"]["optimization"], optimization);
        for other in [
            "workload",
            if optimization == "workload-minimum" {
                "workload-maximum"
            } else {
                "workload-minimum"
            },
        ] {
            assert!(
                super::objective_mismatch(&world, claim, &super::relabelled(&doc, other)),
                "the checker independently derives {optimization}, not {other}"
            );
        }
    }
    refutation(&world, "LowerRefuted", ratio(3, 4));
    refutation(&world, "UpperRefuted", ratio(1, 4));
}

/// A cyclic full draw with no fallback competitor. Under the workload,
/// retry:toggle weights 1:3 give each terminal probability 1/16 per attempt
/// and return probability 7/8; normalization gives eventual probabilities 1/2.
/// In the given form the scheduler resolves zero-delay ties using existing
/// all-given semantics, and the active zero-time toggle must eventually exit.
fn cyclic_kernel(given: bool, workload: bool, claims: &str) -> World {
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("first", &["phase", "inflight", "x"]),
            ("retry", &["phase"]),
            ("toggle", &["retried"]),
            ("early", &["late"]),
            ("late", &["late"]),
        ],
    ))
    .expect("JSON");
    parameter(
        &mut package,
        "retry",
        "outcome",
        &timed_world::ident("Phase"),
    );
    let first_guard = if given { " and self.x >= 1 ms" } else { "" };
    let delays = if given {
        "delay M::Call::first ~ discrete { 1 ms: 1 };\n\
         delay M::Call::retry ~ discrete { 0 ms: 1 };\n\
         delay M::Call::toggle ~ discrete { 0 ms: 1 };\n\
         delay M::Call::early ~ discrete { 1 ms: 1 };\n\
         delay M::Call::late ~ discrete { 2 ms: 1 };\n"
    } else {
        ""
    };
    let weights = if workload {
        "workload Weights on M { weight Call::first = 1; weight Call::retry = 1; \
             weight Call::toggle = 3; weight Call::early = 1; weight Call::late = 1; }\n"
    } else {
        ""
    };
    model(&serde_json::to_vec(&package).expect("package"), &format!(
        "pre First using v on M::Call::first {{ self.phase = 0{first_guard} }}\n\
         post Started using v on M::Call::first {{ self.phase = 1 and self.inflight = true and self.x = 0 ms }}\n\
         pre Retry using v on M::Call::retry {{ self.phase = 1 }}\n\
         post Retried using v on M::Call::retry {{ self.phase = (if outcome = 0 then 2 else if outcome = 1 then 3 else 1) }}\n\
         random M::Call::retry(outcome) ~ {{ 0: 1, 1: 1, 2: 2 }};\n\
         pre Toggle using v on M::Call::toggle {{ self.phase = 1 }}\n\
         post Toggled using v on M::Call::toggle {{ self.retried = not self.retried }}\n\
         pre Early using v on M::Call::early {{ self.phase = 2 and not self.late and self.x >= 1 ms }}\n\
         post EarlyDone using v on M::Call::early {{ self.late = true }}\n\
         pre Late using v on M::Call::late {{ self.phase = 3 and not self.late and self.x >= 2 ms }}\n\
         post LateDone using v on M::Call::late {{ self.late = true }}\n\
         time invariant Before when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         time invariant Urgent when {{ self.phase = 1 }} {{ self.x <= 0 ms }}\n\
         time invariant EarlyWait when {{ self.phase = 2 and not self.late }} {{ self.x <= 1 ms }}\n\
         time invariant LateWait when {{ self.phase = 3 and not self.late }} {{ self.x <= 2 ms }}\n\
         {delays}{weights}"
    ), claims)
}

#[trace("FR-877-AC-5", "FR-877-AC-14", "FR-877-AC-18")]
#[test]
fn elapsed_region_workload_geometric_equality_replays_the_full_weighted_cyclic_kernel() {
    let claims = workload_quantile("Equality", "0.5", ">= 1.5 ms")
        + &workload_quantile("Upper", "0.6", ">= 1.5 ms");
    let world = cyclic_kernel(false, true, &claims);
    let doc = proof(&world, "Upper", ratio(-1, 10), "upper");
    assert_eq!(doc["objective"]["optimization"], "workload-maximum");
    let witness = refutation(&world, "Equality", ratio(1, 2));
    let doc = subsystem(&witness);
    assert_eq!(doc["kind"], "exact");
    assert_eq!(doc["objective"]["optimization"], "workload-maximum");
    let changed = settle_witness_tampered(&world, "Equality", |witness| {
        let mut doc = subsystem(witness);
        let rows = doc["values"].as_array_mut().expect("values");
        let index = rows
            .iter()
            .position(|row| row["value"] == json!({"numerator": "-1", "denominator": "2"}))
            .expect("the weighted retry still has a negative terminal outcome");
        rows.remove(index);
        replace_subsystem(witness, &doc);
    });
    parity(&changed);
}

#[trace("FR-877-AC-14", "FR-877-AC-15", "FR-877-AC-18")]
#[test]
fn elapsed_region_all_given_urgent_retry_preserves_cyclic_equality_and_tie_progress() {
    let claims = quantile("Equality", "0.5", ">= 1.5 ms") + &quantile("Upper", "0.6", ">= 1.5 ms");
    let world = cyclic_kernel(true, false, &claims);
    proof(&world, "Upper", ratio(-1, 10), "upper");
    let witness = refutation(&world, "Equality", ratio(1, 2));
    let doc = subsystem(&witness);
    assert_eq!(doc["kind"], "exact");
    assert_eq!(doc["objective"]["timed"]["route"], "region");
    assert!(
        doc["values"]
            .as_array()
            .expect("values")
            .iter()
            .any(|row| key(row)[5][2] == "active"
                && row["value"] == json!({"numerator": "0", "denominator": "1"})),
        "the given zero-delay retry is priced by its full exiting kernel"
    );
    let changed = settle_witness_tampered(&world, "Equality", |witness| {
        witness.scheduler.clear();
    });
    parity(&changed);
}

fn delayed_lock(given: bool, claims: &str) -> World {
    let delays = if given {
        "delay M::Call::first ~ discrete { 1 ms: 1 };\n\
         delay M::Call::done ~ discrete { 5 ms: 1 };\n"
    } else {
        ""
    };
    model(&timed_world::document(&["x"], &[
        ("first", &["phase", "inflight", "x"]), ("done", &["phase", "late"]),
    ]), &format!(
        "pre First using v on M::Call::first {{ self.phase = 0 and self.x >= 1 ms }}\n\
         post Started using v on M::Call::first {{ self.phase = 1 and self.inflight = true and self.x = 0 ms }}\n\
         pre Done using v on M::Call::done {{ self.phase = 1 and self.x >= 1 ms }}\n\
         post Finished using v on M::Call::done {{ self.phase = 2 and self.late = true }}\n\
         time invariant Before when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         time invariant During when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
         {delays}"
    ), claims)
}

#[trace("FR-877-AC-10", "FR-877-AC-17")]
#[test]
fn elapsed_region_given_delay_lock_uses_actual_support_instead_of_free_source_continuations() {
    let claim = quantile("Lock", "0.5", ">= 1.5 ms");
    let given = delayed_lock(true, &claim);
    // The only given completion delay is infeasible under x<=2, so every
    // active run locks without B, transformed reward -1/2.
    let doc = proof(&given, "Lock", ratio(-1, 2), "upper");
    assert!(
        doc["values"]
            .as_array()
            .expect("values")
            .iter()
            .any(|row| key(row)[4][1][6] == "idle-entry" && key(row)[5][2] == "active"),
        "the actual given source lock has an active stop summary"
    );
    // Without the declarations, done at x=1 is legal and refutes the same
    // strict quantile with mass 1. Free continuation is a different source.
    let free = delayed_lock(false, &claim);
    refutation(&free, "Lock", ratio(1, 1));
}

#[trace("FR-877-AC-5", "FR-877-AC-15")]
#[test]
fn elapsed_region_strict_retx_workload_keeps_cyclic_shifted_minimum() {
    let claims =
        super::quantile("Four", "0.5", "<= 4 ms").replace("under every scheduler", "under Weights");
    let declarations = format!(
        "{}workload Weights on M {{ weight Call::send = 1; weight Call::toggle = 3; }}\n",
        super::TOGGLE
    );
    let world = super::retx_with(
        &[("send", &["late", "x"]), ("toggle", &["retried"])],
        super::STRICT,
        true,
        &declarations,
        &claims,
    );
    // Even when send loses once at the latest permitted instant, a second
    // send occurs by 4 ms. Zero-time toggles do not remove its 99/100 mass.
    let doc = proof(&world, "Four", ratio(49, 100), "lower");
    assert_eq!(doc["objective"]["optimization"], "workload-minimum");
}

/// Pulse-first disables the other pending tie member by resetting x below its
/// guard. A pulse-first policy can diverge without activating; a weighted
/// tie chooses go with probability 1/2 on each return and activates almost surely.
fn given_pulses(claims: &str) -> World {
    model(&timed_world::document(&["x"], &[
        ("go", &["phase", "inflight", "x"]), ("pulse", &["x"]), ("done", &["phase", "late"]),
    ]),
        "pre Go using v on M::Call::go { self.phase = 0 and self.x >= 1 ms }\n\
         post Went using v on M::Call::go { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre Pulse using v on M::Call::pulse { self.phase = 0 and self.x >= 1 ms }\n\
         post Pulsed using v on M::Call::pulse { self.x = 0 ms }\n\
         pre Done using v on M::Call::done { self.phase = 1 and self.x >= 2 ms }\n\
         post Finished using v on M::Call::done { self.phase = 2 and self.late = true }\n\
         delay M::Call::go ~ discrete { 1 ms: 1 };\n\
         delay M::Call::pulse ~ discrete { 1 ms: 1 };\n\
         delay M::Call::done ~ discrete { 2 ms: 1 };\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant During when { self.phase = 1 } { self.x <= 2 ms }\n\
         workload Weights on M { weight Call::go = 1; weight Call::pulse = 1; weight Call::done = 1; }\n",
        claims,
    )
}

#[trace("FR-877-AC-16", "FR-877-AC-17")]
#[test]
fn elapsed_region_all_given_progress_distinguishes_divergent_stay_from_probability_zero_path() {
    let claims =
        quantile("Every", "0.5", ">= 1.5 ms") + &workload_quantile("Weighted", "0.5", ">= 1.5 ms");
    let world = given_pulses(&claims);
    proof(&world, "Every", ratio(0, 1), "upper");
    // Under the workload, eventual go has mass sum_n 2^(-n-1)=1.
    // The infinite pulse path exists but its probability is 0, so it does
    // not contribute an optional zero stay to this weighted kernel.
    proof(&world, "Weighted", ratio(-1, 2), "upper");
}
