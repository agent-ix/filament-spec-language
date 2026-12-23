// SPDX-License-Identifier: AGPL-3.0-or-later
//! Mixed class kernels, complete given support and source-only progress.

use super::super::witness_run::{copy_path, copy_witness};
use super::super::{is_refuted, relabelled, settle_limited, settle_witness_tampered};
use super::{
    document_limits, key, model, parity, quantile, ratio, refutation, set_key, settle,
    skew_with_prefix, structural_refusal, subsystem,
};
use crate::timed_world::{self, World};
use filament_exact::{Cancel, CancelCause, Rational};
use fsl_analyze::analyze::claim_identity;
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{
    ExactProbabilityCertificateCheck, InconclusiveCause, ProbabilisticSchedulerChoice,
    ProbabilityCertificateRule, ProbabilityDocumentError, ProbabilityDocumentLimit, ProductAction,
    TerminalValue,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn checker_limits() -> fsl_replay::ProbabilityDocumentLimits {
    let mut limits = document_limits();
    limits.state_edge_visits =
        fsl_analyze::exact_probabilistic::ExactProbLimits::default().max_state_edge_visits;
    limits
}

fn check(
    world: &World,
    claim: &str,
    doc: &Value,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let claims = world.package.checked().probabilistic_model().claims();
    let identity = claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        claim,
    ))
    .expect("claim identity");
    world.checker().check_document(
        claims,
        &identity,
        &serde_json::to_vec(doc).expect("document"),
        checker_limits(),
        &Cancel::new(),
    )
}

fn proof(world: &World, claim: &str, value: Rational, kind: &str) -> Value {
    super::proof_checked(world, claim, value, kind, |doc| check(world, claim, doc))
}

fn accepted(world: &World, claim: &str, doc: &Value) -> bool {
    matches!(
        check(world, claim, doc),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    )
}

fn rejected_rule(world: &World, claim: &str, doc: &Value) -> ProbabilityCertificateRule {
    match check(world, claim, doc) {
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => rejection.rule,
        other => panic!("expected rejection, got {other:?}"),
    }
}

fn public_keys(doc: &Value) {
    let rows = doc["values"].as_array().expect("values");
    assert!(!rows.is_empty());
    for row in rows {
        let product = key(row);
        assert_eq!(product.as_array().expect("product key").len(), 8);
        let clocks = product[4][1][4].as_array().expect("model clocks");
        assert_eq!(clocks.len(), 1, "only the declared model clock is public");
        assert_eq!(clocks[0][0][1], "x");
        assert_eq!(product[4][1][5][0], "elapsed");
        assert!(
            product[7].is_null() || product[7][0] == "tied",
            "private race/source bookkeeping cannot become a pending state: {product}"
        );
    }
}

fn round_trip(doc: &Value, subsystem: bool) -> Value {
    let typed = fsl_replay::read_probability_certificate(
        &serde_json::to_vec(doc).expect("document"),
        document_limits(),
        &Cancel::new(),
    )
    .expect("the real reader accepts mixed elapsed evidence");
    let bytes = if subsystem {
        fsl_replay::write_elapsed_quantile_subsystem(&typed, document_limits(), &Cancel::new())
    } else {
        fsl_replay::write_probability_certificate(&typed, document_limits(), &Cancel::new())
    }
    .expect("the real writer retains mixed elapsed evidence");
    let read = fsl_replay::read_probability_certificate(&bytes, document_limits(), &Cancel::new())
        .expect("the written evidence reads back");
    assert_eq!(read, typed);
    let written: Value = serde_json::from_slice(&bytes).expect("written document");
    assert_eq!(
        &written, doc,
        "canonical write/read retains all class-row evidence"
    );
    written
}

fn race(claims: &str) -> World {
    race_from(claims, 1)
}

fn race_from(claims: &str, b_from: u32) -> World {
    timed_world::mixed_elapsed_race_world(super::super::PROFILES, claims, b_from)
}

#[trace("FR-877-AC-20", "FR-921-AC-34", "FR-921-AC-35")]
#[test]
fn mixed_elapsed_quantile_uses_the_complete_conditioned_race_kernel() {
    let world = race(
        &(quantile("Lower", "0.5", "<= 1 ms")
            + &quantile("Upper", "0.5", ">= 1 ms")
            + &quantile("Refuted", "0.75", "<= 1 ms")),
    );
    proof(&world, "Lower", ratio(0, 1), "lower");
    let upper = proof(&world, "Upper", ratio(-1, 2), "upper");
    assert!(upper["values"]
        .as_array()
        .expect("values")
        .iter()
        .any(|row| key(row)[5][2] == "complete"));
    // Completion freezes the objective, but the source's legal idle tail
    // continues. A false global source lock would permit inactive value 0
    // instead of the independently checked upper value -1/2.
    let witness = refutation(&world, "Refuted", ratio(1, 2));
    assert!(!witness.scheduler.is_empty());
}

#[trace("FR-203-AC-27")]
#[test]
fn mixed_elapsed_quantile_keeps_distinct_roots_and_refutes_from_the_nonzero_root() {
    let world = race_from(
        &(quantile("Proved", "0.25", "<= 1 ms")
            + &quantile("Refuted", "0.75", "<= 1 ms")
            + &quantile("TightRefuted", "0.5", ">= 2 ms")),
        2,
    )
    .with_initial_states(&[(2, false, false, false), (0, false, false, false)]);
    let system = world.system();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let initials = system
        .try_initial(&mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    let model_keys = initials
        .iter()
        .map(|state| {
            system
                .state_key(state, Default::default(), &exec)
                .unwrap_or_else(|error| std::panic::panic_any(error))
                .0
        })
        .collect::<Vec<_>>();
    let semantics = model_keys
        .iter()
        .map(|bytes| serde_json::from_slice::<Value>(bytes).expect("model key")["semantic"].clone())
        .collect::<Vec<_>>();
    assert_ne!(semantics[0], semantics[1]);

    fn contains_json(value: &Value, wanted: &Value) -> bool {
        value == wanted
            || match value {
                Value::Array(items) => items.iter().any(|item| contains_json(item, wanted)),
                Value::Object(items) => items.values().any(|item| contains_json(item, wanted)),
                _ => false,
            }
    }

    // Root zero never activates and has value zero. The second root must
    // start its mixed race, whose hand probability at one ms is at least 1/2.
    let doc = proof(&world, "Proved", ratio(0, 1), "lower");
    for (semantic, expected) in semantics.iter().zip([
        json!({"numerator": "0", "denominator": "1"}),
        json!({"numerator": "1", "denominator": "4"}),
    ]) {
        let rows = doc["values"]
            .as_array()
            .expect("values")
            .iter()
            .filter(|row| {
                let product = key(row);
                product[5][2] == "inactive"
                    && product[4][1][6] == "running"
                    && product[4][1][4]
                        .as_array()
                        .expect("clocks")
                        .iter()
                        .all(|clock| clock[1] == "0" && clock[3] == "0")
                    && contains_json(&product, semantic)
            })
            .collect::<Vec<_>>();
        assert_eq!(rows.len(), 1, "one stated value for each original root");
        assert_eq!(rows[0]["value"], expected);
    }

    // B cannot complete before two ms, so only A's one-ms draw completes
    // strictly before two: mass1/2 gives signed maximum zero at q=1/2.
    // That activating equality must not be masked by root zero's inactive zero.
    for (name, mass, compact) in [
        ("Refuted", ratio(1, 2), false),
        ("Refuted", ratio(1, 2), true),
        ("TightRefuted", ratio(1, 2), false),
        ("TightRefuted", ratio(1, 2), true),
    ] {
        let record = if compact {
            settle_limited(&world, name, |limits| limits.max_witness_paths = 0)
        } else {
            settle(&world, name)
        };
        assert!(
            is_refuted(&record),
            "{name} nonzero root, compact={compact}: {record:#?}"
        );
        let reproduced = record
            .probabilistic_counterexample
            .as_ref()
            .expect("independent replay accepts the selected original root");
        assert_eq!(reproduced.mass().expect("mass"), &mass);
        let witness = reproduced.evidence();
        assert_eq!(witness.subsystem.is_some(), compact);
        assert_eq!(witness.paths.is_empty(), compact);
        assert_eq!(
            system
                .state_key(&witness.initial, Default::default(), &exec)
                .unwrap_or_else(|error| std::panic::panic_any(error))
                .0,
            model_keys[1],
            "the refutation retains initial tuple index one"
        );
        let initial_key: Value =
            serde_json::from_slice(witness.initial_key.as_bytes()).expect("product key");
        assert!(contains_json(&initial_key, &semantics[1]));
        assert!(!contains_json(&initial_key, &semantics[0]));
    }
}

#[trace("FR-877-AC-19", "FR-877-AC-20", "FR-877-AC-22", "FR-920-AC-14")]
#[test]
fn mixed_elapsed_workload_retains_residual_transform_optimization() {
    let claims = (quantile("Lower", "0.5", "<= 1 ms") + &quantile("Upper", "0.5", ">= 1 ms"))
        .replace("under every scheduler", "under All");
    let world = race(&claims);
    for (name, value, kind, expected, other) in [
        (
            "Lower",
            ratio(0, 1),
            "lower",
            "workload-minimum",
            "workload-maximum",
        ),
        (
            "Upper",
            ratio(-1, 2),
            "upper",
            "workload-maximum",
            "workload-minimum",
        ),
    ] {
        let doc = proof(&world, name, value, kind);
        assert_eq!(doc["objective"]["optimization"], expected);
        let written = round_trip(&doc, false);
        assert!(accepted(&world, name, &written));
        public_keys(&written);
        for spelling in ["workload", other] {
            let checked = check(&world, name, &relabelled(&doc, spelling));
            assert!(
                matches!(checked, Err(ProbabilityDocumentError::OptimizationMismatch)),
                "{spelling}: {checked:?}"
            );
        }
    }
}

#[trace("FR-877-AC-9", "FR-877-AC-22", "FR-921-AC-34")]
#[test]
fn omitting_one_given_branch_cannot_refute_a_mixed_elapsed_quantile() {
    let world = race(&quantile("Refuted", "0.75", "<= 1 ms"));
    let system = world.system();
    let mut witness = refutation(&world, "Refuted", ratio(1, 2));
    assert_eq!(witness.paths.len(), 2, "the complete two-draw policy tree");
    witness.paths.pop();
    parity(&settle_witness_tampered(&world, "Refuted", |offered| {
        *offered = copy_witness(&system, &witness);
    }));
    let mut repeated = refutation(&world, "Refuted", ratio(1, 2));
    repeated.paths.push(copy_path(&system, &repeated.paths[0]));
    let record = settle_witness_tampered(&world, "Refuted", |offered| {
        *offered = copy_witness(&system, &repeated);
    });
    assert!(
        matches!(
            record.terminal().expect("terminal stop").value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
                | TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(_))
        ),
        "repeating a positive branch cannot establish refutation: {record:#?}"
    );
    assert!(record.probabilistic_counterexample.is_none());
}

#[trace("FR-877-AC-9", "FR-877-AC-22", "FR-921-AC-34")]
#[test]
fn mixed_elapsed_checker_rejects_missing_or_repeated_rows_and_forged_elapsed_values() {
    let world =
        race(&(quantile("Upper", "0.5", ">= 1 ms") + &quantile("Refuted", "0.75", "<= 1 ms")));
    let honest = proof(&world, "Upper", ratio(-1, 2), "upper");
    for mutate_clock in [false, true] {
        let mut changed = honest.clone();
        let row = changed["values"]
            .as_array_mut()
            .expect("values")
            .iter_mut()
            .find(|row| key(row)[5][2] == "active")
            .expect("later activation is reachable");
        if mutate_clock {
            let mut product = key(row);
            product[4][1][5][3] = json!("999");
            set_key(row, &product);
        } else {
            row["value"] = json!({"numerator": "-1", "denominator": "1"});
        }
        assert_eq!(
            rejected_rule(&world, "Upper", &changed),
            if mutate_clock {
                ProbabilityCertificateRule::Malformed
            } else {
                ProbabilityCertificateRule::InequalityFails
            },
        );
    }
    let witness = refutation(&world, "Refuted", ratio(1, 2));
    let system = world.system();
    for repeated in [false, true] {
        let mut changed = copy_witness(&system, &witness);
        let rows = changed
            .scheduler
            .iter_mut()
            .find_map(|(_, choice)| match choice {
                ProbabilisticSchedulerChoice::Deterministic(ProductAction::FreeDelays(rows)) => {
                    Some(rows)
                }
                _ => None,
            })
            .expect("the independently replayed policy selects a class race");
        assert_eq!(rows.len(), 2);
        if repeated {
            rows.insert(1, rows[0].clone());
        } else {
            rows.pop();
        }
        structural_refusal(&settle_witness_tampered(&world, "Refuted", |offered| {
            *offered = copy_witness(&system, &changed);
        }));
    }
}

#[trace("FR-877-AC-22", "FR-921-AC-35")]
#[test]
fn mixed_elapsed_visit_limits_and_cancellation_cannot_accept_numeric_or_vacuous_evidence() {
    let world = race(&quantile("Upper", "0.5", ">= 1 ms"));
    let doc = proof(&world, "Upper", ratio(-1, 2), "upper");
    let bytes = serde_json::to_vec(&doc).expect("document");
    let claims = world.package.checked().probabilistic_model().claims();
    let identity = claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        "Upper",
    ))
    .expect("claim identity");
    let subject = world.checker();
    let run =
        |limits, cancel: &Cancel| subject.check_document(claims, &identity, &bytes, limits, cancel);
    let limits = checker_limits();
    assert!(matches!(
        run(limits, &Cancel::new()),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
    let mut bounded_limits = limits;
    bounded_limits.state_edge_visits = 0;
    let bounded = run(bounded_limits, &Cancel::new());
    assert!(
        matches!(bounded, Err(ProbabilityDocumentError::Stopped(_))),
        "the bounded visit route stops without accepting evidence: {bounded:?}"
    );
    for (offered, expected) in [
        (
            fsl_replay::ProbabilityDocumentLimits {
                storage_bytes: 0,
                ..limits
            },
            ProbabilityDocumentLimit::StorageBytes,
        ),
        (
            fsl_replay::ProbabilityDocumentLimits {
                states: 0,
                ..limits
            },
            ProbabilityDocumentLimit::States,
        ),
        (
            fsl_replay::ProbabilityDocumentLimits {
                scalar_bits: 0,
                ..limits
            },
            ProbabilityDocumentLimit::RationalBits,
        ),
    ] {
        let actual = run(offered, &Cancel::new());
        let (cause, unit, setting, bound, position) = match expected {
            ProbabilityDocumentLimit::StorageBytes => (
                fsl_foundation::stop_record::StopCause::StorageLimit,
                fsl_foundation::stop_record::StopUnit::Bytes,
                "certificate_check.max_working_bytes",
                offered.storage_bytes,
                None,
            ),
            ProbabilityDocumentLimit::States => (
                fsl_foundation::stop_record::StopCause::SearchLimit,
                fsl_foundation::stop_record::StopUnit::Count,
                "exact_prob.max_states",
                offered.states as u64,
                Some(fsl_foundation::stop_record::RoutePosition {
                    kind: "state",
                    index: offered.states as u64,
                }),
            ),
            ProbabilityDocumentLimit::RationalBits => (
                fsl_foundation::stop_record::StopCause::ValueLimit,
                fsl_foundation::stop_record::StopUnit::Bits,
                "exact_prob.max_rational_bits",
                offered.scalar_bits,
                None,
            ),
            _ => unreachable!(),
        };
        assert!(
            matches!(
                actual,
                Err(ProbabilityDocumentError::Stopped(ref stop))
                    if stop.cause == cause
                        && stop.setting == Some(setting)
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
    let fixture = FixtureContext::new().with_deadline();
    assert!(matches!(
        run(limits, fixture.bounds().cancel()),
        Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
    ));
}

#[trace("FR-877-AC-15", "FR-877-AC-22", "FR-921-AC-35")]
#[test]
fn mixed_elapsed_zero_time_toggle_cannot_be_valued_as_a_divergent_stay() {
    let world = model(
        &timed_world::document(&["x"], &[
            ("start", &["phase", "inflight", "x"]),
            ("toggle", &["retried"]),
            ("done", &["phase", "late"]),
        ]),
        "pre Start using v on M::Call::start { self.phase = 0 }\n\
         post Started using v on M::Call::start { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         delay M::Call::start ~ discrete { 0 ms: 1 };\n\
         pre Toggle using v on M::Call::toggle { self.phase = 1 }\n\
         post Toggled using v on M::Call::toggle { self.retried = not self.retried }\n\
         pre Done using v on M::Call::done { self.phase = 1 }\n\
         post Finished using v on M::Call::done { self.phase = 2 and self.late = true }\n\
         delay M::Call::done ~ discrete { 2 ms: 1 };\n\
         time invariant During when { self.phase = 1 } { self.x <= 2 ms }\n",
        &quantile("Upper", "0.5", ">= 1.5 ms"),
    );
    // Every admissible continuation completes at elapsed 2, so the strict
    // indicator is 0 and its signed reward is -1/2. Toggling forever at the
    // same instant cannot turn that active component into a legal zero stay.
    let mut forged = proof(&world, "Upper", ratio(-1, 2), "upper");
    let mut active = 0;
    for row in forged["values"].as_array_mut().expect("values") {
        if key(row)[5][2] == "active" {
            row["value"] = json!({"numerator": "0", "denominator": "1"});
            active += 1;
        }
    }
    assert!(active > 0);
    assert_eq!(
        rejected_rule(&world, "Upper", &forged),
        ProbabilityCertificateRule::InequalityFails
    );
}

#[trace("FR-877-AC-9", "FR-877-AC-22", "FR-920-AC-14", "FR-921-AC-34")]
#[test]
fn a_compact_mixed_elapsed_refutation_keeps_whole_public_actions() {
    let world = race(&quantile("Refuted", "0.75", "<= 1 ms"));
    let record = settle_limited(&world, "Refuted", |limits| limits.max_witness_paths = 0);
    assert!(is_refuted(&record), "{record:#?}");
    let reproduced = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the compact policy replays independently");
    assert_eq!(*reproduced.mass().expect("replayed mass"), ratio(1, 2));
    let witness = reproduced.evidence();
    assert!(witness.paths.is_empty());
    assert!(witness.subsystem.is_some());
    assert!(!witness.scheduler.is_empty());
    public_keys(&round_trip(&subsystem(witness), true));
    let mut races = 0;
    for (_, choice) in &witness.scheduler {
        if let ProbabilisticSchedulerChoice::Deterministic(
            action @ ProductAction::FreeDelays(rows),
        ) = choice
        {
            races += 1;
            assert_eq!(
                rows.len(),
                2,
                "both conditioned given vectors remain public"
            );
            assert!(rows
                .iter()
                .all(|row| row.given.len() == 1 && row.free.len() == 1));
            let bytes = action.to_bytes().expect("class-row action writer");
            let fixture = FixtureContext::new();
            assert_eq!(
                ProductAction::parse(&bytes, fixture.bounds(), fixture.storage())
                    .expect("class-row action reader")
                    .expect("the fixture action is valid"),
                *action
            );
        }
    }
    assert!(
        races > 0,
        "the compact public policy contains a conditioned class race"
    );
}

#[trace("FR-877-AC-21")]
#[test]
fn a_given_prefix_preserves_the_dense_elapsed_skew_suffix() {
    let claims = quantile("Lower", "0.4", "<= 1.5 ms")
        + &quantile("Upper", "0.6", ">= 1.5 ms")
        + &quantile("LowerRefuted", "0.4", "<= 1 ms")
        + &quantile("UpperRefuted", "0.4", ">= 1.5 ms");
    let world = skew_with_prefix(&claims, true);
    proof(&world, "Lower", ratio(1, 10), "lower");
    proof(&world, "Upper", ratio(-1, 10), "upper");
    refutation(&world, "LowerRefuted", ratio(1, 1));
    refutation(&world, "UpperRefuted", ratio(1, 2));
}

#[trace("FR-877-AC-16", "FR-877-AC-21", "FR-921-AC-35")]
#[test]
fn a_mixed_race_crossing_the_private_tick_keeps_inactive_divergence() {
    let claims = quantile("Upper", "0.5", ">= 1.5 ms");
    let world = model(
        &timed_world::document(
            &["x"],
            &[
                ("pulse", &["x"]),
                ("go", &["phase", "inflight", "x"]),
                ("done", &["phase", "late"]),
            ],
        ),
        "pre Pulse using v on M::Call::pulse { self.phase = 0 and self.x >= 1.5 ms }\n\
         post Pulsed using v on M::Call::pulse { self.x = 0 ms }\n\
         delay M::Call::pulse ~ discrete { 1.5 ms: 1 };\n\
         pre Go using v on M::Call::go { self.phase = 0 and self.x >= 1 ms }\n\
         post Went using v on M::Call::go { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre Done using v on M::Call::done { self.phase = 1 }\n\
         post Finished using v on M::Call::done { self.phase = 2 and self.late = true }\n\
         delay M::Call::done ~ discrete { 2 ms: 1 };\n\
         time invariant Before when { self.phase = 0 } { self.x <= 2 ms }\n\
         time invariant During when { self.phase = 1 } { self.x <= 2 ms }\n",
        &claims,
    );
    let doc = proof(&world, "Upper", ratio(0, 1), "upper");
    public_keys(&round_trip(&doc, false));
}
