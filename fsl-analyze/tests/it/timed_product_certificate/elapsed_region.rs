// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand values and independent replay for later-activation elapsed quantiles.

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine as _;
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::AnalyzeRecord;
use fsl_foundation::{evidence::EvidenceMode, Code};
use fsl_replay::{
    Certification, ExactProbabilityCertificateCheck, IncompleteCause, InconclusiveCause,
    ModelCheckLimit, ProbabilisticCounterexample, ProbabilisticSchedulerChoice,
    ProbabilityCertificateRule, ProbabilityDocumentError, ProbabilityDocumentLimits, ProductAction,
    TerminalValue,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::witness_run::{copy_path, copy_scheduler_choice, copy_witness};
use super::{
    accepted, check, document, is_refuted, proved_value, ratio, rejected_rule, settle,
    settle_limited, settle_witness_tampered, PROFILES,
};
use crate::timed_world::{self, World};

mod mixed;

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
    skew_with_prefix(claims, false)
}

fn skew_with_prefix(claims: &str, given_prefix: bool) -> World {
    let mut operations: Vec<(&str, &[&str])> = vec![
        ("first", &["phase", "inflight", "x"]),
        ("start", &["phase", "inflight"]),
        ("left", &["phase", "late"]),
        ("right", &["phase", "late"]),
    ];
    if given_prefix {
        operations.push(("prepare", &["retried", "x", "y"]));
    }
    let mut package: Value =
        serde_json::from_slice(&timed_world::document(&["x", "y"], &operations)).expect("JSON");
    parameter(
        &mut package,
        "first",
        "lost",
        "ix://filament/native/Boolean",
    );
    let mut body = "pre First using v on M::Call::first { self.phase = 0 }\n\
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
         time invariant Started when { self.phase = 2 } { self.x <= 2 ms }\n"
        .to_owned();
    if given_prefix {
        body = body.replace(
            "pre First using v on M::Call::first { self.phase = 0 }",
            "pre First using v on M::Call::first { self.phase = 0 and self.retried }",
        );
        body.push_str(
            "pre Prepare using v on M::Call::prepare { self.phase = 0 and not self.retried }\n\
             post Prepared using v on M::Call::prepare { self.retried = true and self.x = 0 ms and self.y = 0 ms }\n\
             delay M::Call::prepare ~ discrete { 1 ms: 1 };\n",
        );
    }
    model(
        &serde_json::to_vec(&package).expect("package"),
        &body,
        claims,
    )
}

fn proof(world: &World, claim: &str, value: Rational, kind: &str) -> Value {
    proof_checked(world, claim, value, kind, |doc| check(world, claim, doc))
}

fn proof_checked(
    world: &World,
    claim: &str,
    value: Rational,
    kind: &str,
    check: impl FnOnce(&Value) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
) -> Value {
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
    let checked = check(&doc);
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "independent checker: {claim}: {checked:?}"
    );
    doc
}

fn refutation(world: &World, claim: &str, mass: Rational) -> ProbabilisticCounterexample {
    let record = settle(world, claim);
    assert!(is_refuted(&record), "{claim}: {record:#?}");
    let reproduced = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the checker retained a reproduced refutation");
    assert_eq!(
        *reproduced.mass().expect("replayed path-set mass"),
        mass,
        "{claim}"
    );
    copy_witness(&world.system(), reproduced.evidence())
}

fn fixed_workload_objective(world: &World, claim: &str, doc: &Value) {
    assert_eq!(doc["objective"]["optimization"], "workload");
    for forged in ["workload-minimum", "workload-maximum"] {
        assert!(
            super::objective_mismatch(world, claim, &super::relabelled(doc, forged)),
            "{claim}: a single-kernel product must reject the residual spelling {forged}"
        );
    }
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

fn structural_refusal(record: &AnalyzeRecord) {
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Inconclusive(
                InconclusiveCause::ReplayRefused(Code::InvalidRuntimeInput)
            ))
        ),
        "a structurally invalid recipe must refuse invalid_runtime_input: {record:#?}"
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
        let refused = check(&world, claim, &digital);
        assert!(
            matches!(refused, Err(ProbabilityDocumentError::ObjectiveMismatch)),
            "{claim}: changing the route must refuse ObjectiveMismatch: {refused:#?}"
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
        if kind == "upper" {
            let mut loose = honest.clone();
            for row in loose["values"].as_array_mut().expect("values") {
                row["value"] = json!({"numerator": "1", "denominator": "2"});
            }
            assert_eq!(
                rejected_rule(&world, claim, &loose),
                ProbabilityCertificateRule::ThresholdMissed,
                "loose upper inequalities hold, but the strict initial threshold fails"
            );
            loose["kind"] = json!("exact");
            assert_eq!(
                rejected_rule(&world, claim, &loose),
                ProbabilityCertificateRule::InequalityFails,
                "exact maximum documents require equalities at terminals and Bellman rows"
            );
            assert!(
                super::objective_mismatch(&world, claim, &super::relabelled(&loose, "minimum")),
                "declared optimization is checked before the inexact value equations"
            );
        }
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
                        .find(|step| step.elapsed != ratio(0, 1))
                        .expect("the interior policy delays");
                    step.elapsed = fixture_add(&step.elapsed, &ratio(1, 1));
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
    model(
        &timed_world::document(&["x"], &[("go", &["phase", "inflight", "x"]), ("done", &["phase", "late"])]),
        &format!(
            "pre Go using v on M::Call::go {{ self.phase = 0 and self.x >= 1 ms }}\n\
             post Went using v on M::Call::go {{ self.phase = 1 and self.inflight = true and self.x = 0 ms }}\n\
             pre Done using v on M::Call::done {{ self.phase = 1 and self.x >= {after} }}\n\
             post Finished using v on M::Call::done {{ self.phase = 2 and self.late = true }}\n\
             time invariant Before when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
             time invariant During when {{ self.phase = 1 }} {{ self.x <= {after} }}\n"
        ),
        claims,
    )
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
        &(quantile("NegativeLower", "0.5", "<= rational(-1, 1) ms")
            + &quantile("NegativeUpper", "0.5", ">= rational(-1, 1) ms")),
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
        let maximum = if invariant.is_empty() {
            ratio(-1, 2)
        } else {
            ratio(0, 1)
        };
        let doc = proof(&world, "Upper", maximum, "upper");
        let active = doc["values"]
            .as_array()
            .expect("values")
            .iter()
            .filter(|row| key(row)[5][2] == "active")
            .collect::<Vec<_>>();
        assert!(
            !active.is_empty(),
            "activation remains reachable before the source locks"
        );
        assert!(
            active
                .iter()
                .all(|row| row["value"] == json!({"numerator": "-1", "denominator": "2"})),
            "every activating policy has signed reward -1/2"
        );
        assert!(
            active.iter().any(|row| key(row)[4][1][6] == "idle-entry"),
            "idle and stop-at-lock summaries retain their source entry key"
        );
        // A bounded source has no divergent continuation even before A:
        // stopping inactive is legal and attains MAX 0. Its activating
        // continuations still carry the independently checked reward -1/2.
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
            Some(TerminalValue::Incomplete(IncompleteCause::Stopped { stop }))
                if stop.setting == Some(ModelCheckLimit::ExactProbMaxStates.setting())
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

#[trace("FR-877-AC-11", "FR-203-AC-42")]
#[test]
fn elapsed_region_zero_upper_bound_is_proved_when_only_inactive_choices_are_tight() {
    let world = skip_go(false, false, &quantile("Inactive", "0.5", ">= 1.5 ms"));
    proof(&world, "Inactive", ratio(0, 1), "upper");
    let mut request = super::request(&world, "Inactive");
    request.limits.document.bytes = 1;
    let record = super::settle_in_mode(request, EvidenceMode::Off);
    assert_eq!(proved_value(&record), ratio(0, 1));
    let terminal = record.terminal().expect("the ordinary bound settles");
    assert!(matches!(
        terminal.value().native_value(),
        TerminalValue::Proved { certification: Certification::Uncertified, .. }
    ));
    assert!(terminal.exact_certificate_document().is_none());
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
            ("finish_late", &["late"]),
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
         post Retried using v on M::Call::retry {{ (outcome = 0 and self.phase = 2) or (outcome = 1 and self.phase = 3) or (outcome = 2 and self.phase = 1) }}\n\
         random M::Call::retry(outcome) ~ {{ 0: 1, 1: 1, 2: 2 }};\n\
         pre Fallback using v on M::Call::fallback {{ self.phase = 1 }}\n\
         post FellBack using v on M::Call::fallback {{ self.phase = 0 }}\n\
         pre Early using v on M::Call::early {{ self.phase = 2 and not self.late and self.x >= 1 ms }}\n\
         post EarlyDone using v on M::Call::early {{ self.late = true }}\n\
         pre Late using v on M::Call::finish_late {{ self.phase = 3 and not self.late and self.x >= 2 ms }}\n\
         post LateDone using v on M::Call::finish_late {{ self.late = true }}\n\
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
        fsl_replay::subsystem_from_bytes(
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

/// A real fixture identity with no non-random arguments, encoded by its public owner.
fn fixture_action(
    world: &World,
    witness: &ProbabilisticCounterexample,
    name: &str,
) -> ProductAction {
    let system = world.system();
    let (_, _, operation) = system
        .operations()
        .into_iter()
        .find(|(_, operation_name, _)| *operation_name == name)
        .expect("the fixture declares this operation");
    let identity = fsl_eval::simulation::model::ScheduledIdentity {
        operation: operation.to_owned(),
        receiver: super::copy_object_reference(
            witness
                .binding
                .as_ref()
                .expect("this fixture binds the Call receiver"),
        ),
        arguments: Vec::new(),
    };
    ProductAction::Identity(
        fsl_replay::Schedule::of(&system, &identity)
            .expect("the operation's actual declaration and arguments form a schedule"),
    )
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
        ProbabilityCertificateRule::Malformed,
        "selected-chain closure omits unselected fallback states required in claim role"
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
    let claims =
        quantile("Equality", "0.5", ">= 1.5 ms") + &quantile("Fallback", "0.5", "<= 1.5 ms");
    let world = geometric(false, &claims);
    let fallback = refutation(&world, "Fallback", ratio(1, 1));
    assert!(
        fallback.scheduler.iter().any(|(_, choice)| matches!(choice,
        ProbabilisticSchedulerChoice::Deterministic(action) if action_is(action, "fallback"))),
        "the independently reproduced lower witness chooses the legal fallback exit"
    );
    let toggle = fixture_action(&world, &fallback, "toggle");
    for mutation in 0..4 {
        let changed = settle_witness_tampered(&world, "Equality", |witness| {
            if mutation == 0 {
                // A fallback changes the selected closure. Copy its whole
                // reproduced recipe, excluding now-unreachable early/late
                // rows, while retaining the equality subsystem's zero values.
                witness.scheduler = fallback
                    .scheduler
                    .iter()
                    .map(|(key, choice)| (key.clone(), copy_scheduler_choice(choice)))
                    .collect();
                return;
            }
            let index = witness
                .scheduler
                .iter()
                .position(|(_, choice)| {
                    matches!(choice,
                ProbabilisticSchedulerChoice::Deterministic(action) if action_is(action, "retry"))
                })
                .expect("retry exit owner row");
            match mutation {
                1 => {
                    witness.scheduler[index].1 =
                        ProbabilisticSchedulerChoice::Deterministic(toggle.clone());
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
        if mutation == 0 {
            parity(&changed);
        } else {
            structural_refusal(&changed);
        }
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
    structural_refusal(&changed);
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
         post Retried using v on M::Call::retry { ((again and self.phase = 1) or (not again and self.phase = 2)) and self.late = not again and self.x = 0 ms }\n\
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
            ("chooseLate", &["phase"]), ("early", &["late"]), ("finish_late", &["late"]),
        ]),
        "pre First using v on M::Call::first { self.phase = 0 }\n\
         post Started using v on M::Call::first { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre ChooseEarly using v on M::Call::chooseEarly { self.phase = 1 }\n\
         post ChoseEarly using v on M::Call::chooseEarly { self.phase = 2 }\n\
         pre ChooseLate using v on M::Call::chooseLate { self.phase = 1 }\n\
         post ChoseLate using v on M::Call::chooseLate { self.phase = 3 }\n\
         pre Early using v on M::Call::early { self.phase = 2 and not self.late and self.x >= 1 ms }\n\
         post EarlyDone using v on M::Call::early { self.late = true }\n\
         pre Late using v on M::Call::finish_late { self.phase = 3 and not self.late and self.x >= 2 ms }\n\
         post LateDone using v on M::Call::finish_late { self.late = true }\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant Urgent when { self.phase = 1 } { self.x <= 0 ms }\n\
         time invariant EarlyWait when { self.phase = 2 and not self.late } { self.x <= 1 ms }\n\
         time invariant LateWait when { self.phase = 3 and not self.late } { self.x <= 2 ms }\n\
         workload Weights on M { weight Call::first = 1; weight Call::chooseEarly = 1; \
             weight Call::chooseLate = 3; weight Call::early = 1; weight Call::finish_late = 1; }\n",
        claims,
    )
}

#[trace("FR-877-AC-5", "FR-920-AC-4")]
#[trace("FR-877-AC-19")]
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
            ("finish_late", &["late"]),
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
         delay M::Call::finish_late ~ discrete { 2 ms: 1 };\n"
    } else {
        ""
    };
    let weights = if workload {
        "workload Weights on M { weight Call::first = 1; weight Call::retry = 1; \
             weight Call::toggle = 3; weight Call::early = 1; weight Call::finish_late = 1; }\n"
    } else {
        ""
    };
    model(&serde_json::to_vec(&package).expect("package"), &format!(
        "pre First using v on M::Call::first {{ self.phase = 0{first_guard} }}\n\
         post Started using v on M::Call::first {{ self.phase = 1 and self.inflight = true and self.x = 0 ms }}\n\
         pre Retry using v on M::Call::retry {{ self.phase = 1 }}\n\
         post Retried using v on M::Call::retry {{ (outcome = 0 and self.phase = 2) or (outcome = 1 and self.phase = 3) or (outcome = 2 and self.phase = 1) }}\n\
         random M::Call::retry(outcome) ~ {{ 0: 1, 1: 1, 2: 2 }};\n\
         pre Toggle using v on M::Call::toggle {{ self.phase = 1 }}\n\
         post Toggled using v on M::Call::toggle {{ self.retried = not self.retried }}\n\
         pre Early using v on M::Call::early {{ self.phase = 2 and not self.late and self.x >= 1 ms }}\n\
         post EarlyDone using v on M::Call::early {{ self.late = true }}\n\
         pre Late using v on M::Call::finish_late {{ self.phase = 3 and not self.late and self.x >= 2 ms }}\n\
         post LateDone using v on M::Call::finish_late {{ self.late = true }}\n\
         time invariant Before when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         time invariant Urgent when {{ self.phase = 1 }} {{ self.x <= 0 ms }}\n\
         time invariant EarlyWait when {{ self.phase = 2 and not self.late }} {{ self.x <= 1 ms }}\n\
         time invariant LateWait when {{ self.phase = 3 and not self.late }} {{ self.x <= 2 ms }}\n\
         {delays}{weights}"
    ), claims)
}

#[trace("FR-877-AC-5", "FR-877-AC-14", "FR-877-AC-18")]
#[trace("FR-877-AC-19")]
#[test]
fn elapsed_region_workload_geometric_equality_replays_the_full_weighted_cyclic_kernel() {
    let claims = workload_quantile("Equality", "0.5", ">= 1.5 ms")
        + &workload_quantile("Upper", "0.6", ">= 1.5 ms");
    for (given, kind, optimization) in [
        (false, "upper", "workload-maximum"),
        (true, "exact", "workload"),
    ] {
        let world = cyclic_kernel(given, true, &claims);
        // Free delays select one weighted identity at a time. Given delays
        // instead resolve the entire weighted zero-delay tie. Both kernels
        // eventually complete early/late with probability 1/2 each; the
        // free per-attempt probabilities 1/16 do not describe the given race.
        let doc = proof(&world, "Upper", ratio(-1, 10), kind);
        assert_eq!(doc["objective"]["optimization"], optimization);
        if given {
            fixed_workload_objective(&world, "Upper", &doc);
        }
        let witness = refutation(&world, "Equality", ratio(1, 2));
        let doc = subsystem(&witness);
        assert_eq!(doc["kind"], "exact");
        assert_eq!(
            doc["objective"]["optimization"], optimization,
            "counterexample metadata follows the full product, not only the selected chain"
        );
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
    structural_refusal(&changed);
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
    let claim = quantile("Lock", "0.5", ">= 1.5 ms") + &quantile("LockLower", "0.5", "<= 1.5 ms");
    let given = delayed_lock(true, &claim);
    // The only given completion delay is infeasible under x<=2, so every
    // active run locks without B, transformed reward -1/2. The initial
    // source already has no divergent continuation, so a legal inactive
    // stop attains MAX 0 and no activating policy attains that equality.
    let doc = proof(&given, "Lock", ratio(0, 1), "upper");
    refutation(&given, "LockLower", ratio(1, 1));
    let active = doc["values"]
        .as_array()
        .expect("values")
        .iter()
        .filter(|row| key(row)[5][2] == "active")
        .collect::<Vec<_>>();
    assert!(!active.is_empty());
    assert!(
        active
            .iter()
            .all(|row| row["value"] == json!({"numerator": "-1", "denominator": "2"})),
        "actual given-source activation retains the lock reward -1/2"
    );
    assert!(
        active.iter().any(|row| key(row)[4][1][6] == "idle-entry"),
        "the actual given source lock has an active stop summary"
    );
    // Without the declarations, done at x=1 is legal and refutes the same
    // strict quantile with mass 1. Free continuation is a different source.
    let free = delayed_lock(false, &claim);
    refutation(&free, "Lock", ratio(1, 1));
}

#[trace("FR-877-AC-5", "FR-877-AC-15")]
#[trace("FR-877-AC-19")]
#[test]
fn elapsed_region_strict_retx_workload_keeps_cyclic_shifted_minimum() {
    for (guard, toggle, workload, route) in [
        (super::GUARD, false, "One", "digital"),
        (super::STRICT, true, "Weights", "region"),
    ] {
        let operations: Vec<(&str, &[&str])> = if toggle {
            vec![("send", &["late", "x"]), ("toggle", &["retried"])]
        } else {
            vec![("send", &["late", "x"])]
        };
        let declarations = if toggle {
            format!(
                "{}workload Weights on M {{ weight Call::send = 1; weight Call::toggle = 3; }}\n",
                super::TOGGLE
            )
        } else {
            "workload One on M { weight Call::send = 1; }\n".to_owned()
        };
        let claims = super::quantile("Four", "0.5", "<= 4 ms")
            .replace("under every scheduler", &format!("under {workload}"));
        let world = super::retx_with(&operations, guard, true, &declarations, &claims);
        // The original closed Retx and the strict toggle extension both have
        // least P(M<=4)=99/100, so the shifted minimum is 49/100.
        let record = settle(&world, "Four");
        assert_eq!(
            proved_value(&record),
            ratio(49, 100),
            "{route}: {record:#?}"
        );
        let doc = document(&record);
        assert_eq!(doc["objective"]["timed"]["route"], route);
        assert_eq!(doc["objective"]["timed"]["form"], "elapsed-quantile");
        assert_eq!(doc["objective"]["optimization"], "workload-minimum");
        if route == "digital" {
            assert_eq!(
                doc["kind"], "exact",
                "the original closed AC5 subject retains its exact certificate"
            );
        } else {
            assert!(doc["kind"] == "exact" || doc["kind"] == "lower");
        }
        assert!(
            accepted(&world, "Four", &doc),
            "{route}: the checker accepts the shifted workload value"
        );
    }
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
#[trace("FR-920-AC-4")]
#[trace("FR-877-AC-19")]
#[test]
fn elapsed_region_all_given_progress_distinguishes_divergent_stay_from_probability_zero_path() {
    let claims =
        quantile("Every", "0.5", ">= 1.5 ms") + &workload_quantile("Weighted", "0.5", ">= 1.5 ms");
    let world = given_pulses(&claims);
    proof(&world, "Every", ratio(0, 1), "upper");
    // Under the workload, eventual go has mass sum_n 2^(-n-1)=1.
    // The infinite pulse path exists but its probability is 0, so it does
    // not contribute an optional zero stay to this weighted kernel.
    let doc = proof(&world, "Weighted", ratio(-1, 2), "exact");
    fixed_workload_objective(&world, "Weighted", &doc);
}

#[trace("FR-877-AC-10", "FR-877-AC-12")]
#[trace("FR-920-AC-4")]
#[trace("FR-877-AC-19")]
#[test]
fn elapsed_region_given_workload_freezes_first_complete_model_key_before_later_tied_reset() {
    let world = model(
        &timed_world::document(&["x", "y"], &[
            ("first", &["phase", "inflight", "x", "y"]),
            ("finish", &["late"]), ("mutate", &["retried", "y"]),
            ("noise", &["inflight"]),
        ]),
        "pre First using v on M::Call::first { self.phase = 0 and self.x >= 1 ms and self.y <= 3 ms }\n\
         post Started using v on M::Call::first { self.phase = 1 and self.inflight = true and self.x = 0 ms and self.y = 0 ms }\n\
         pre Finish using v on M::Call::finish { self.phase = 1 and not self.late and self.x >= 1 ms }\n\
         post Finished using v on M::Call::finish { self.late = true }\n\
         pre Mutate using v on M::Call::mutate { self.phase = 1 and not self.retried and self.x >= 1 ms }\n\
         post Mutated using v on M::Call::mutate { self.retried = true and self.y = 0 ms }\n\
         pre Noise using v on M::Call::noise { self.phase = 1 and self.x >= 1 ms }\n\
         post Noised using v on M::Call::noise { self.inflight = true }\n\
         delay M::Call::first ~ discrete { 1 ms: 1 };\n\
         delay M::Call::finish ~ discrete { 1 ms: 1 };\n\
         delay M::Call::mutate ~ discrete { 1 ms: 1 };\n\
         delay M::Call::noise ~ discrete { 1 ms: 1 };\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant During when { self.phase = 1 and not self.late } { self.x <= 1 ms }\n\
         workload Weights on M { weight Call::first = 1; weight Call::finish = 1; weight Call::mutate = 1; weight Call::noise = 1; }\n",
        &(workload_quantile("Frozen", "0.5", "<= 1 ms")
            + &workload_quantile("FrozenUpper", "0.5", ">= 1 ms")),
    );
    for (claim, value, route, kind) in [
        ("Frozen", ratio(1, 2), "digital", "exact"),
        ("FrozenUpper", ratio(-1, 2), "region", "exact"),
    ] {
        let record = settle(&world, claim);
        assert_eq!(proved_value(&record), value, "{claim}: {record:#?}");
        let doc = document(&record);
        assert_eq!(doc["objective"]["timed"]["route"], route);
        assert_eq!(doc["kind"], kind);
        assert!(accepted(&world, claim, &doc));
        fixed_workload_objective(&world, claim, &doc);
        let mut completed_y = std::collections::BTreeSet::new();
        for row in doc["values"].as_array().expect("values") {
            let product = key(row);
            if product[5][2] != "complete" {
                continue;
            }
            assert_eq!(
                product[4][1][5][2], "1",
                "every tie order completes at elapsed 1"
            );
            assert_eq!(
                row["value"],
                if route == "digital" {
                    json!({"numerator": "1", "denominator": "2"})
                } else {
                    json!({"numerator": "-1", "denominator": "2"})
                }
            );
            let clocks = product[4][1][4].as_array().expect("model clocks");
            let x = clocks.iter().find(|clock| clock[0][1] == "x").expect("x");
            let y = clocks.iter().find(|clock| clock[0][1] == "y").expect("y");
            assert_eq!(x[1], "1", "none of the tied operations resets x");
            assert_eq!(
                y[2], "4",
                "the harmless initial y guard keeps y=1 unsaturated"
            );
            if route == "region" {
                assert_eq!(product[4][1][5][3], "0");
                assert_eq!(x[3], "0");
                assert_eq!(y[3], "0");
            }
            completed_y.insert(y[1].as_str().expect("y ticks").to_owned());
        }
        assert_eq!(
            completed_y,
            std::collections::BTreeSet::from(["0".to_owned(), "1".to_owned()]),
            "{claim}: finish-before-mutate freezes y=1; mutate-before-finish completes with y=0"
        );
    }
    // Finish first has two future orders of mutate/noise to marginalize.
    // Source replay executes the full tie and then noise advances time
    // forever. Freezing the objective neither duplicates that prefix mass
    // nor turns this legal divergent source into a time-lock.
}

#[trace("FR-877-AC-10")]
#[trace("FR-920-AC-4")]
#[trace("FR-877-AC-19")]
#[test]
fn elapsed_region_given_workload_threads_zero_elapsed_activation_between_tied_operations() {
    let world = model(
        &timed_world::document(&["x"], &[
            ("first", &["phase", "x"]), ("start", &["inflight"]), ("finish", &["late"]),
        ]),
        "pre First using v on M::Call::first { self.phase = 0 and self.x >= 1 ms }\n\
         post Prepared using v on M::Call::first { self.phase = 1 and self.x = 0 ms }\n\
         pre Start using v on M::Call::start { self.phase = 1 and not self.inflight and self.x >= 1 ms }\n\
         post Started using v on M::Call::start { self.inflight = true }\n\
         pre Finish using v on M::Call::finish { self.phase = 1 and not self.late and self.x >= 1 ms }\n\
         post Finished using v on M::Call::finish { self.late = true }\n\
         delay M::Call::first ~ discrete { 1 ms: 1 };\n\
         delay M::Call::start ~ discrete { 1 ms: 1 };\n\
         delay M::Call::finish ~ discrete { 1 ms: 1 };\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant During when { self.phase = 1 and not self.late } { self.x <= 1 ms }\n\
         workload Weights on M { weight Call::first = 1; weight Call::start = 1; weight Call::finish = 1; }\n",
        &(workload_quantile("Zero", "0.5", "<= 0 ms")
            + &workload_quantile("ZeroUpper", "0.5", ">= 0 ms")),
    );
    // Start then finish are separate observations at the same instant, M=0.
    // Finish then start completes at activation under the existing same-
    // observation rule, also M=0. The earlier preparation is not activation.
    for (claim, value, route, kind) in [
        ("Zero", ratio(1, 2), "digital", "exact"),
        ("ZeroUpper", ratio(-1, 2), "region", "exact"),
    ] {
        let record = settle(&world, claim);
        assert_eq!(proved_value(&record), value, "{claim}: {record:#?}");
        let doc = document(&record);
        assert_eq!(doc["objective"]["timed"]["route"], route);
        assert_eq!(doc["kind"], kind);
        assert!(accepted(&world, claim, &doc));
        fixed_workload_objective(&world, claim, &doc);
        let mut completed = 0;
        for row in doc["values"].as_array().expect("values") {
            let product = key(row);
            if product[5][2] == "complete" {
                completed += 1;
                assert_eq!(
                    product[4][1][5][2], "0",
                    "activation reset is threaded between tie hops"
                );
                let clocks = product[4][1][4].as_array().expect("model clocks");
                assert_eq!(
                    clocks[0][1], "1",
                    "the subject has advanced since preparation"
                );
                if route == "region" {
                    assert_eq!(product[4][1][5][3], "0");
                    assert_eq!(clocks[0][3], "0");
                }
            }
        }
        assert!(
            completed > 0,
            "{claim}: the checked document retains a zero-elapsed completed key"
        );
    }
}

#[trace("FR-877-AC-10")]
#[test]
fn elapsed_region_threshold_above_window_keeps_censor_infinite_and_window_clock_capped() {
    let claims = quantile("Lower", "0.5", "<= 5.5 ms") + &quantile("Upper", "0.5", ">= 5.5 ms");
    let complete = pair("1 ms", &claims);
    let completed_doc = proof(&complete, "Lower", ratio(1, 2), "lower");
    refutation(&complete, "Upper", ratio(1, 1));
    let censored = pair("5 ms", &claims);
    refutation(&censored, "Lower", ratio(1, 1));
    let censored_doc = proof(&censored, "Upper", ratio(-1, 2), "upper");
    for (doc, decided, elapsed, elapsed_fraction, model, model_fraction) in [
        (&completed_doc, "complete", "2", "0", "2", "0"),
        (&censored_doc, "censored", "9", "0", "8", "1"),
    ] {
        assert_eq!(doc["objective"]["timed"]["scale"], "2");
        let mut decided_rows = 0;
        for row in doc["values"].as_array().expect("values") {
            let product = key(row);
            let clock = &product[4][1][5];
            assert_eq!(clock[0], "elapsed");
            assert_eq!(
                clock[1], "8",
                "W=4 ms is scaled to 8, independently of c=5.5"
            );
            let window = clock[1]
                .as_str()
                .expect("window")
                .parse::<u64>()
                .expect("window ticks");
            assert_eq!(
                window + 1,
                9,
                "the encoded elapsed window derives cap 9, not threshold-derived 12"
            );
            if let Some(integer) = clock[2].as_str() {
                assert!(integer.parse::<u64>().expect("elapsed ticks") <= 9);
            }
            if product[5][2] != decided {
                continue;
            }
            decided_rows += 1;
            assert_eq!(clock[2], elapsed, "the decided elapsed clock is frozen");
            assert_eq!(clock[3], elapsed_fraction);
            let model_clocks = product[4][1][4].as_array().expect("model clocks");
            assert_eq!(
                model_clocks[0][1], model,
                "x retains its model-clock cap independently of elapsed saturation"
            );
            assert_eq!(
                model_clocks[0][3], model_fraction,
                "the decided model coordinates are frozen too"
            );
        }
        assert!(
            decided_rows > 0,
            "the checked document retains {decided} keys"
        );
    }
    // Mandatory B at 5 ms is a genuine source continuation. The objective
    // freezes in the first open region beyond W, before that observation;
    // elapsed is saturated there, while x remains in an open model region.
    // A larger finite comparison must never turn the censor into completion.
}

#[trace("FR-877-AC-10", "FR-877-AC-12")]
#[test]
fn elapsed_region_all_given_long_delay_freezes_at_first_censor_before_the_actual_source_outcome() {
    let claims = quantile("Lower", "0.5", "<= 1 ms") + &quantile("Upper", "0.5", ">= 1 ms");
    let world = model(
        &timed_world::document(&["x"], &[
            ("first", &["phase", "inflight", "x"]), ("done", &["phase", "late"]),
        ]),
        "pre First using v on M::Call::first { self.phase = 0 and self.x >= 1 ms }\n\
         post Started using v on M::Call::first { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre Done using v on M::Call::done { self.phase = 1 and self.x >= 9 ms }\n\
         post Finished using v on M::Call::done { self.phase = 2 and self.late = true }\n\
         delay M::Call::first ~ discrete { 1 ms: 1 };\n\
         delay M::Call::done ~ discrete { 9 ms: 1 };\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant During when { self.phase = 1 } { self.x <= 10 ms }\n",
        &claims,
    );
    let lower = refutation(&world, "Lower", ratio(1, 1));
    let digital = subsystem(&lower);
    assert_eq!(digital["kind"], "exact");
    assert_eq!(digital["objective"]["timed"]["route"], "digital");
    let region = proof(&world, "Upper", ratio(-1, 2), "upper");
    for (doc, route, model_integer, model_fraction) in [
        (&digital, "digital", "5", None),
        (&region, "region", "4", Some("1")),
    ] {
        assert_eq!(doc["objective"]["timed"]["scale"], "1");
        let mut censored = 0;
        for row in doc["values"].as_array().expect("values") {
            let product = key(row);
            if product[5][2] != "censored" {
                continue;
            }
            censored += 1;
            let elapsed = &product[4][1][5];
            assert_eq!(elapsed[0], "elapsed");
            assert_eq!(elapsed[1], "4");
            assert_eq!(elapsed[2], "5", "elapsed is saturated immediately beyond W");
            let clocks = product[4][1][4].as_array().expect("model clocks");
            assert_eq!(clocks.len(), 1);
            assert_eq!(clocks[0][0][1], "x");
            assert_eq!(
                clocks[0][1], model_integer,
                "{route}: freeze x at the first censor, not the future 9 ms outcome"
            );
            assert_eq!(
                clocks[0][2], "11",
                "the model cap comes from its legal 10 ms invariant"
            );
            if let Some(fraction) = model_fraction {
                assert_eq!(elapsed[3], "0");
                assert_eq!(clocks[0][3], fraction);
            } else {
                assert_eq!(elapsed.as_array().expect("digital elapsed").len(), 3);
                assert_eq!(
                    clocks[0].as_array().expect("digital clock").len(),
                    3,
                    "digital coordinates have integer time and no fractional member"
                );
            }
            assert_eq!(row["value"], json!({"numerator": "-1", "denominator": "2"}));
        }
        assert!(
            censored > 0,
            "{route}: the checked evidence retains first-censor keys"
        );
    }
    // The source takes the legal full 9 ms race and then idles forever.
    // It has no global lock before activation, so an inactive stop cannot
    // raise the strict-transform maximum from -1/2 to 0.
}
#[trace("FR-922-AC-3", "FR-922-AC-5")]
#[test]
fn elapsed_region_shared_successor_preserves_last_constant_mean_infimum() {
    for invariant in ["self.y <= 2 ms", "self.y < 2 ms"] {
        let body = format!(
            "pre Done using v on M::Call::done {{ self.phase = 0 and self.x > 1 ms }}\n\
             post Finished using v on M::Call::done {{ self.phase = 1 and self.late = true }}\n\
             time invariant Before when {{ self.phase = 0 }} {{ {invariant} }}\n"
        );
        let world = model(
            &timed_world::document(&["x", "y"], &[("done", &["phase", "late"])]),
            &body,
            "probabilistic MeanLow using inf on M over (c: M::Call) under every scheduler on origin \
                 { expected elapsed until holds(c.late) >= 1 ms }\n\
             probabilistic MeanHigh using inf on M over (c: M::Call) under every scheduler on origin \
                 { expected elapsed until holds(c.late) <= 2 ms }\n\
             probabilistic MeanCut using inf on M over (c: M::Call) under every scheduler on origin \
                 { expected elapsed until holds(c.late) >= 1.5 ms }\n",
        );
        // No reset separates x and y. Completions occur in (1, 2] for
        // the closed invariant and (1, 2) for the strict one. Both have
        // infimum 1 and supremum 2; the strict upper limit is unattained.
        // Bounding y keeps pre-target states nonquiescent without raising x's cap.
        for (claim, value) in [("MeanLow", ratio(1, 1)), ("MeanHigh", ratio(2, 1))] {
            let record = settle(&world, claim);
            assert_eq!(
                proved_value(&record),
                value,
                "{invariant}, {claim}: {record:#?}"
            );
            let doc = document(&record);
            assert_eq!(doc["objective"]["timed"]["route"], "region");
            assert_eq!(doc["objective"]["timed"]["form"], "expected-elapsed");
            assert_eq!(
                doc["objective"]["timed"]["scale"], "3",
                "the mean objective retains LCD 1 times the three fractional-rank subdivisions"
            );
            for row in doc["values"].as_array().expect("values") {
                let product = key(row);
                assert_eq!(product[4][1][0], "boundary-region");
                assert_eq!(product[4][1][3], "1", "boundary keys retain the plain LCD");
                let clocks = product[4][1][4].as_array().expect("model clocks");
                assert_eq!(
                    clocks.iter().find(|clock| clock[0][1] == "x").expect("x")[2],
                    "2"
                );
                assert_eq!(
                    clocks.iter().find(|clock| clock[0][1] == "y").expect("y")[2],
                    "3"
                );
            }
            assert!(
                accepted(&world, claim, &doc),
                "{invariant}, {claim}: independent mean-corner check"
            );
        }
        let cut = settle(&world, "MeanCut");
        assert!(
            is_refuted(&cut),
            "{invariant}: a legal completion at 1.25 ms refutes the 1.5 ms lower bound: {cut:#?}"
        );
    }
}
#[trace("FR-877-AC-9", "FR-202-AC-2", "FR-202-AC-10", "FR-202-AC-15")]
#[test]
fn elapsed_region_finite_scheduler_rows_bind_the_unchanged_complete_paths() {
    let world = skew(&quantile("Interior", "0.4", "<= 1 ms"));
    let honest = refutation(&world, "Interior", ratio(1, 1));
    assert!(honest.subsystem.is_none());
    assert_eq!(
        honest.paths.len(),
        2,
        "the honest policy includes both fair outcomes"
    );
    let first = fixture_action(&world, &honest, "first");
    for mutation in 0..8 {
        let first = first.clone();
        let changed = settle_witness_tampered(&world, "Interior", move |witness| {
            let initial = witness
                .scheduler
                .iter()
                .position(|(key, _)| key == &witness.initial_key)
                .expect("the honest finite policy selects its initial move");
            match mutation {
                0 => witness.scheduler.clear(),
                1 => {
                    witness.scheduler.remove(initial);
                }
                2 => {
                    witness.scheduler[initial].1 =
                        ProbabilisticSchedulerChoice::Deterministic(ProductAction::TerminalStutter)
                }
                3 => {
                    assert!(witness.scheduler.len() > 1);
                    witness.scheduler.reverse();
                }
                4 => {
                    let (key, choice) = &witness.scheduler[initial];
                    let duplicate = (key.clone(), copy_scheduler_choice(choice));
                    witness.scheduler.insert(initial + 1, duplicate);
                }
                5 => {
                    // This canonical key claims an idle entry at the bounded,
                    // nonquiescent initial state. No represented path reaches it.
                    let mut unrelated: Value =
                        serde_json::from_slice(witness.initial_key.as_bytes())
                            .expect("initial key");
                    unrelated[4][1][6] = json!("idle-entry");
                    let unrelated = fsl_replay::ProbabilityProductKey::from_canonical_bytes(
                        serde_json::to_vec(&unrelated).expect("canonical key"),
                    );
                    assert!(witness.scheduler.iter().all(|(key, _)| key != &unrelated));
                    let choice = copy_scheduler_choice(&witness.scheduler[initial].1);
                    witness.scheduler.push((unrelated, choice));
                    witness
                        .scheduler
                        .sort_by(|left, right| left.0.cmp(&right.0));
                }
                6 => {
                    let ProbabilisticSchedulerChoice::Deterministic(action) =
                        &witness.scheduler[initial].1
                    else {
                        panic!("the honest offered row is deterministic");
                    };
                    witness.scheduler[initial].1 =
                        ProbabilisticSchedulerChoice::Randomized(vec![(
                            action.clone(),
                            ratio(1, 1),
                        )]);
                }
                7 => {
                    // First is enabled at time zero, but the refuting paths
                    // delay to an interior t before taking that fair draw.
                    assert_ne!(
                        witness.scheduler[initial].1,
                        ProbabilisticSchedulerChoice::Deterministic(first.clone())
                    );
                    witness.scheduler[initial].1 =
                        ProbabilisticSchedulerChoice::Deterministic(first.clone());
                }
                _ => unreachable!("eight scheduler-only mutations"),
            }
        });
        if mutation == 7 {
            parity(&changed);
        } else {
            structural_refusal(&changed);
        }
    }
}

#[trace("FR-877-AC-9", "FR-202-AC-2", "FR-202-AC-10")]
#[test]
fn elapsed_region_finite_workload_scheduler_binds_the_full_weighted_kernel() {
    let world = weighted_completions(&workload_quantile("Weighted", "0.3", "<= 1 ms"));
    let honest = refutation(&world, "Weighted", ratio(3, 4));
    assert!(honest.subsystem.is_none());
    assert_eq!(
        honest.paths.len(),
        2,
        "both weighted identity outcomes are represented"
    );
    let late = fixture_action(&world, &honest, "chooseLate");
    for mutation in 0..3 {
        let late = late.clone();
        let changed = settle_witness_tampered(&world, "Weighted", move |witness| {
            let branch = witness
                .scheduler
                .iter()
                .position(|(_, choice)| {
                    matches!(choice,
                ProbabilisticSchedulerChoice::Deterministic(action)
                    if action_is(action, "chooseEarly") || action_is(action, "chooseLate"))
                })
                .expect("the workload resolves its weighted branch");
            assert!(matches!(
                witness.scheduler[branch].1,
                ProbabilisticSchedulerChoice::Deterministic(ProductAction::WorkloadResolve { .. })
            ));
            match mutation {
                0 => witness.scheduler.clear(),
                1 => {
                    witness.scheduler[branch].1 =
                        ProbabilisticSchedulerChoice::Deterministic(late.clone())
                }
                2 => {
                    let ProbabilisticSchedulerChoice::Deterministic(
                        ProductAction::WorkloadResolve { delay, .. },
                    ) = &mut witness.scheduler[branch].1
                    else {
                        panic!("the workload's complete kernel");
                    };
                    *delay = delay.checked_add(1).expect("the fixture's zero delay fits");
                }
                _ => unreachable!("three scheduler-only mutations"),
            }
        });
        structural_refusal(&changed);
    }
}

/// A fair draw has distinct Boolean states, then join restores the same
/// complete model/clock/measure key on both positive-probability histories.
fn reconvergent_policy(claims: &str) -> World {
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("first", &["phase", "inflight", "x"]),
            ("draw", &["phase", "retried"]),
            ("join", &["phase", "retried"]),
            ("finish", &["late"]),
            ("miss", &["phase"]),
        ],
    ))
    .expect("JSON");
    parameter(&mut package, "draw", "lost", "ix://filament/native/Boolean");
    model(&serde_json::to_vec(&package).expect("package"),
        "pre First using v on M::Call::first { self.phase = 0 and not self.inflight and self.x >= 1 ms }\n\
         post Started using v on M::Call::first { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre Draw using v on M::Call::draw { self.phase = 1 }\n\
         post Drawn using v on M::Call::draw { self.phase = 2 and self.retried = lost }\n\
         random M::Call::draw(lost) ~ { true: 1, false: 1 };\n\
         pre Join using v on M::Call::join { self.phase = 2 }\n\
         post Joined using v on M::Call::join { self.phase = 3 and self.retried = false }\n\
         pre Finish using v on M::Call::finish { self.phase = 3 and not self.late }\n\
         post Finished using v on M::Call::finish { self.late = true }\n\
         pre Miss using v on M::Call::miss { self.phase = 3 and not self.late }\n\
         post Missed using v on M::Call::miss { self.phase = 0 }\n\
         time invariant Before when { self.phase = 0 and not self.inflight } { self.x <= 1 ms }\n\
         time invariant Urgent when { self.phase > 0 and not self.late } { self.x <= 0 ms }\n",
        claims,
    )
}

#[trace("FR-877-AC-9", "FR-202-AC-10", "FR-202-AC-15")]
#[test]
fn elapsed_region_finite_reconvergent_histories_share_one_full_key_policy_row() {
    let world = reconvergent_policy(&quantile("Miss", "0.5", "<= 1 ms"));
    let honest = refutation(&world, "Miss", ratio(1, 1));
    assert!(honest.subsystem.is_none());
    assert_eq!(honest.paths.len(), 2);
    let joined = honest
        .paths
        .iter()
        .map(|path| {
            path.steps
                .iter()
                .find(|step| {
                    step.action
                        .as_ref()
                        .is_some_and(|action| action.operation.contains("Call/join"))
                })
                .expect("each fair history rejoins")
                .post_key
                .clone()
        })
        .collect::<Vec<_>>();
    assert_eq!(
        joined[0], joined[1],
        "the histories rejoin at the same full key, including clocks and phase"
    );
    let finish = fixture_action(&world, &honest, "finish");
    let joined = joined[0].clone();
    let changed = settle_witness_tampered(&world, "Miss", move |witness| {
        let row = witness
            .scheduler
            .iter_mut()
            .find(|(key, _)| key == &joined)
            .expect("the common full key has one offered policy row");
        assert!(
            matches!(&row.1, ProbabilisticSchedulerChoice::Deterministic(action) if action_is(action, "miss"))
        );
        // Finish is a legal enabled choice with M=0. The untouched paths
        // instead choose miss on both histories and then censor with mass 1.
        row.1 = ProbabilisticSchedulerChoice::Deterministic(finish.clone());
    });
    parity(&changed);
}

/// `start` and `finish` are both urgent in phase 1, so a workload orders the
/// tie. Each sets its own flag and neither disables the other, so both orders
/// reach the one state holding both flags, with the measure complete at 0 ms.
fn tied_orders(claims: &str) -> World {
    model(
        &timed_world::document(&["x"], &[
            ("first", &["phase", "x"]), ("start", &["inflight"]), ("finish", &["late"]),
        ]),
        "pre First using v on M::Call::first { self.phase = 0 }\n\
         post Prepared using v on M::Call::first { self.phase = 1 and self.x = 0 ms }\n\
         pre Start using v on M::Call::start { self.phase = 1 and not self.inflight }\n\
         post Started using v on M::Call::start { self.inflight = true }\n\
         pre Finish using v on M::Call::finish { self.phase = 1 and not self.late }\n\
         post Finished using v on M::Call::finish { self.late = true }\n\
         time invariant Before when { self.phase = 0 } { self.x <= 1 ms }\n\
         time invariant Urgent when { self.phase = 1 and not (self.inflight and self.late) } \
             { self.x <= 0 ms }\n\
         workload Weights on M { weight Call::first = 1; weight Call::start = 1; weight Call::finish = 1; }\n",
        claims,
    )
}

/// FSpec FR-421: the workload draws the order of tied identities, `start`
/// first and `finish` first each with `1/2`. Both orders complete the measure
/// at 0 ms, so `P(M < 1 ms) = 1/2 + 1/2 = 1` and `quantile 0.5 >= 1 ms` is
/// refuted with the mass of both orders. Each order is its own path to the one
/// joined key, and neither is counted twice.
#[trace("FR-877-AC-9", "FR-202-AC-10")]
#[test]
fn elapsed_region_workload_tied_orders_are_two_paths_to_one_key() {
    let world = tied_orders(&workload_quantile("Tied", "0.5", ">= 1 ms"));
    let honest = refutation(&world, "Tied", ratio(1, 1));
    assert!(honest.subsystem.is_none());
    let order = |path: &fsl_replay::ProbabilityWitnessPath| {
        path.steps
            .iter()
            .filter_map(|step| step.action.as_ref())
            .map(|action| action.operation.clone())
            .collect::<Vec<_>>()
    };
    let [left, right] = honest.paths.as_slice() else {
        panic!("one path per order: {honest:#?}");
    };
    assert_ne!(order(left), order(right), "{honest:#?}");
    assert_eq!(
        left.steps.last().map(|step| &step.post_key),
        right.steps.last().map(|step| &step.post_key),
        "the orders meet in one key"
    );
    let system = world.system();
    for forge in [0, 1] {
        let changed = settle_witness_tampered(&world, "Tied", |witness| {
            let repeated = copy_path(&system, &witness.paths[0]);
            match forge {
                0 => witness.paths.push(repeated),
                _ => witness.paths[1] = repeated,
            }
        });
        assert!(!is_refuted(&changed), "{changed:#?}");
    }
}

#[trace("FR-877-AC-9", "FR-877-AC-10")]
#[trace("FR-202-AC-4")]
#[test]
fn elapsed_region_finite_tree_storage_limit_falls_back_to_checked_compact_subsystem() {
    const STAGES: usize = 12;
    let native_slots = (1_usize << STAGES)
        .checked_mul(2 * STAGES)
        .and_then(|slots| {
            slots.checked_mul(std::mem::size_of::<
                fsl_analyze::exact_probabilistic::ProducedStep,
            >())
        })
        .expect("the complete tree's native slot lower bound fits");
    let full_tree_inline_lower_bound =
        u64::try_from(native_slots).expect("the full-tree lower bound fits the public byte limit");
    let storage_bytes = full_tree_inline_lower_bound / 4;
    assert!(
        full_tree_inline_lower_bound > storage_bytes,
        "the allowance cannot admit even the full tree's inline ProducedStep slots"
    );
    let mut names = Vec::new();
    for stage in 0..STAGES {
        names.push(format!("draw_{stage}"));
        names.push(format!("join_{stage}"));
    }
    let mut operations: Vec<(&str, &[&str])> = Vec::new();
    for (index, name) in names.iter().enumerate() {
        let modifies: &[&str] = if index + 1 == names.len() {
            &["phase", "retried", "late"]
        } else {
            &["phase", "retried"]
        };
        operations.push((name, modifies));
    }
    let mut package: Value =
        serde_json::from_slice(&timed_world::document(&["x"], &operations)).expect("JSON");
    // Expand the shared fixture's finite Phase bound to its last join.
    // document_unbounded instead adds a non-random Integer argument.
    let maximum = package["types"][0]["constraints"]
        .as_array_mut()
        .expect("Phase constraints")
        .iter_mut()
        .find(|constraint| constraint["keyword"] == "max")
        .expect("Phase maximum");
    maximum["operands"]["value"] = json!((2 * STAGES).to_string());
    let mut body =
        String::from("time invariant Urgent when { not self.late } { self.x <= 0 ms }\n");
    for stage in 0..STAGES {
        let draw = format!("draw_{stage}");
        let join = format!("join_{stage}");
        parameter(&mut package, &draw, "coin", "ix://filament/native/Boolean");
        let even = stage * 2;
        let odd = even + 1;
        let next = odd + 1;
        let completed = if stage + 1 == STAGES {
            " and self.late = true"
        } else {
            ""
        };
        body.push_str(&format!(
            "pre Draw{stage} using v on M::Call::{draw} {{ self.phase = {even} }}\n\
             post Drawn{stage} using v on M::Call::{draw} {{ self.phase = {odd} and self.retried = coin }}\n\
             random M::Call::{draw}(coin) ~ {{ true: 1, false: 1 }};\n\
             pre Join{stage} using v on M::Call::{join} {{ self.phase = {odd} }}\n\
             post Joined{stage} using v on M::Call::{join} {{ self.phase = {next} and self.retried = false{completed} }}\n"
        ));
    }
    let claims = measured_quantile(
        "Tree",
        "0.5",
        "<= rational(-1, 1) ms",
        "elapsed from holds(not c.late) until holds(c.late) within 1 ms",
    );
    let world = model(
        &serde_json::to_vec(&package).expect("package"),
        &body,
        &claims,
    );
    let mut exact_limits = super::request(&world, "Tree").limits;
    exact_limits.document.storage_bytes = storage_bytes;
    exact_limits.model.limits.max_states = 4096;
    exact_limits.model.limits.max_transitions = 65_536;
    exact_limits.max_iterations = 1_000_000;
    // The compact graph has 37 keys; its flat complete tree requires 4096
    // paths of 24 native ProducedStep slots before any heap payloads or
    // transient copies. One quarter of that lower bound cannot admit it.
    // Compact processing also retains keys, parser trees and chain solves:
    // the zero-path control checks their actual admission under this cap.
    for max_paths in [0, 1_000_000] {
        exact_limits.max_witness_paths = max_paths;
        let record = settle_limited(&world, "Tree", |limits| *limits = exact_limits);
        assert!(
            is_refuted(&record),
            "stages={STAGES}, max_witness_paths={max_paths}, storage_bytes={storage_bytes}, full_tree_inline_lower_bound={full_tree_inline_lower_bound}: {record:#?}"
        );
        let reproduced = record
            .probabilistic_counterexample
            .as_ref()
            .expect("the compact refutation was independently reproduced");
        assert_eq!(
            *reproduced.mass().expect("replayed path-set mass"),
            ratio(1, 1)
        );
        let witness = reproduced.evidence();
        assert!(
            witness.paths.is_empty(),
            "max_witness_paths={max_paths}: use the compact alternative"
        );
        let doc = subsystem(witness);
        assert_eq!(doc["kind"], "exact");
        assert_eq!(doc["objective"]["timed"]["form"], "elapsed-quantile");
        assert_eq!(
            doc["values"].as_array().expect("compact values").len(),
            3 * STAGES + 1,
            "one joined even state and two Boolean odd states per stage, plus the final state"
        );
        let checked =
            world
                .checker()
                .replay_witness(&witness.item, witness, &exact_limits, &Cancel::new());
        match checked {
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(token)) => {
                assert_eq!(*token.mass().expect("replayed path-set mass"), ratio(1, 1));
            }
            other => {
                panic!("max_witness_paths={max_paths}: compact evidence must replay within the same limits: {other:?}")
            }
        }
    }
}
