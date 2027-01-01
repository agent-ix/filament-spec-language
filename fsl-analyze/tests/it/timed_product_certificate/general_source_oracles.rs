// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-source General envelopes, separate from reset reductions.

use super::witness_run::{copy_undefined_witness, copy_witness};
use super::*;
use crate::route::TestRoot;
use filament_semantic_value::fairness::FairnessKind;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSystem, TimedState, TimedSystem};
use fsl_replay::DigitalProductKeyRead as _;
use fsl_replay::{NativeGeneralLongRunControl, NativeRegionKey};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};

mod analysis_inputs;
mod source_domains;
mod workload;

fn every_claim(name: &str, predicate: &str, fairness: &str, comparison: &str) -> String {
    format!(
        "probabilistic {name} using inf on M over (c: M::Call) \
         under every scheduler {fairness} on origin {{ \
         long_run_fraction holds({predicate}) weighted by delay {comparison} }}\n"
    )
}

fn persistent_offset() -> World {
    persistent_offset_profile("inf")
}

fn persistent_offset_profile(profile: &str) -> World {
    let package = timed_world::document(
        &["x", "y"],
        &[
            ("setup", &["phase", "x"]),
            ("down", &["phase", "y"]),
            ("up", &["phase", "x"]),
        ],
    );
    let claims = (every_claim("Lower", "c.phase = 1", "", ">= rational(1, 2)")
        + &every_claim("Upper", "c.phase = 1", "", "<= rational(1, 2)"))
        .replace("using inf", &format!("using {profile}"));
    let body = format!(
        "{}\
         pre Setup using v on M::Call::setup {{ self.phase = 0 and self.x > 0 ms and self.x < 1 ms }}\n\
         post Started using v on M::Call::setup {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Down using v on M::Call::down {{ self.phase = 1 and self.y = 1 ms }}\n\
         post Downed using v on M::Call::down {{ self.phase = 2 and self.y = 0 ms }}\n\
         pre Up using v on M::Call::up {{ self.phase = 2 and self.x = 1 ms }}\n\
         post Upped using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
         time invariant SetupTime when {{ self.phase = 0 }} {{ self.x < 1 ms }}\n\
         time invariant TrueTime when {{ self.phase = 1 }} {{ self.y <= 1 ms }}\n\
         time invariant FalseTime when {{ self.phase = 2 }} {{ self.x <= 1 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world(&package, PROFILES, &body)
}

fn given_persistent_offset(lower: &str, upper: &str) -> World {
    given_offset(lower, upper, true)
}

fn given_offset(lower: &str, upper: &str, give_cycle: bool) -> World {
    let package = timed_world::document(
        &["x", "y"],
        &[
            ("setup", &["phase", "x"]),
            ("down", &["phase", "y"]),
            ("up", &["phase", "x"]),
        ],
    );
    let claims = every_claim("Lower", "c.phase = 1", "", lower)
        + &every_claim("Upper", "c.phase = 1", "", upper);
    let cycle_delays = if give_cycle {
        "delay M::Call::down ~ discrete { 500 us: 1 };\n\
         delay M::Call::up ~ discrete { 500 us: 1 };\n"
    } else {
        ""
    };
    let body = format!(
        "{}\
         unit us : Time = rational(1, 1000000) * s;\n\
         pre Setup using v on M::Call::setup {{ self.phase = 0 and self.x > 0 ms and self.x < 1 ms }}\n\
         post Started using v on M::Call::setup {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Down using v on M::Call::down {{ self.phase = 1 and self.y = 1 ms }}\n\
         post Downed using v on M::Call::down {{ self.phase = 2 and self.y = 0 ms }}\n\
         pre Up using v on M::Call::up {{ self.phase = 2 and self.x = 1 ms }}\n\
         post Upped using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
         time invariant SetupTime when {{ self.phase = 0 }} {{ self.x < 1 ms }}\n\
         time invariant TrueTime when {{ self.phase = 1 }} {{ self.y <= 1 ms }}\n\
         time invariant FalseTime when {{ self.phase = 2 }} {{ self.x <= 1 ms }}\n\
         delay M::Call::setup ~ discrete {{ 0 ms: 1, 500 us: 1, 1 ms: 1 }};\n\
         {cycle_delays}{claims}",
        timed_world::DENSE,
    );
    timed_world::world(&package, PROFILES, &body)
}

#[trace("FR-196-AC-31", "FR-204-AC-49", "FR-921-AC-33")]
#[test]
fn general_given_persistent_offset_conditions_support_and_certifies_both_bounds() {
    let world = given_persistent_offset(">= rational(1, 2)", "<= rational(1, 2)");
    for name in ["Lower", "Upper"] {
        let proof = general_proof(&world, name, &ratio(1, 2));
        assert_eq!(proof["objective"]["timed"]["scale"], "2");
        rejects_changed_bound(&world, name, &proof);
    }
}

#[trace("FR-196-AC-31", "FR-204-AC-49", "FR-921-AC-33")]
#[test]
fn general_given_persistent_offset_replays_strict_refutations() {
    let world = given_persistent_offset(">= rational(3, 4)", "<= rational(1, 4)");
    for name in ["Lower", "Upper"] {
        let proof = general_refutation(&world, name);
        rejects_changed_bound(&world, name, &proof);
    }
}

#[trace("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-49", "FR-921-AC-33")]
#[test]
fn general_mixed_persistent_offset_preserves_given_setup_then_free_cycle() {
    let world = given_offset(">= rational(1, 2)", "<= rational(1, 2)", false);
    for name in ["Lower", "Upper"] {
        let proof = general_proof(&world, name, &ratio(1, 2));
        rejects_changed_bound(&world, name, &proof);
    }
}

fn each_cycle(activation: &str, comparison: &str, retry: bool) -> World {
    each_cycle_with_laws(activation, comparison, retry, "")
}

fn each_cycle_with_laws(activation: &str, comparison: &str, retry: bool, laws: &str) -> World {
    let mut operations = vec![("up", &["phase", "x"][..]), ("down", &["phase", "x"][..])];
    if retry {
        operations.push(("retry", &["x"][..]));
    }
    let package = timed_world::document(&["x"], &operations);
    let retry = if retry {
        "pre RetryReady using v on M::Call::retry { self.phase = 0 and self.x = 1 ms }\n\
        post Retried using v on M::Call::retry { self.x = 0 ms }\n"
    } else {
        ""
    };
    let body = format!(
        "{}\
        pre UpReady using v on M::Call::up {{ self.phase = 0 and self.x = 1 ms }}\n\
        post Raised using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
        pre DownReady using v on M::Call::down {{ self.phase = 1 and self.x = 2 ms }}\n\
        post Lowered using v on M::Call::down {{ self.phase = 0 and self.x = 0 ms }}\n\
        time invariant TrueTime when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
        time invariant FalseTime when {{ self.phase = 1 }} {{ self.x <= 2 ms }}\n\
        {retry}{laws}\
        probabilistic Each using inf on M over (c: M::Call) under every scheduler \
        {activation} {{ long_run_fraction holds(q.phase = 0) weighted by delay {comparison} }}\n",
        timed_world::DENSE
    );
    timed_world::world(&package, PROFILES, &body)
}

fn each_proof(world: &World, expected: &Rational) -> Value {
    let record = settle(world, "Each");
    assert_eq!(proved_value(&record), *expected);
    let proof = document(&record);
    assert_eq!(proof["kind"], "conditional");
    assert_eq!(proof["conditional"]["mode"], "optimum");
    assert!(proof.get("realization").is_none());
    assert_general_metadata(&proof["conditional"]["post"]);
    assert_eq!(proof["conditional"]["reset"]["kind"], "exact");
    assert!(general_accepted(world, "Each", &proof));
    proof
}

#[trace("FR-196-AC-15", "FR-204-AC-46", "FSpec-FR-725-AC-15", "FR-921-AC-33")]
#[test]
fn general_each_initial_and_later_activation_certify_original_history() {
    for activation in [
        "on each (q: M::Call)",
        "on each (q: M::Call) when (q.phase = 1)",
    ] {
        for comparison in [">= rational(1, 3)", "<= rational(1, 3)"] {
            let world = each_cycle(activation, comparison, false);
            each_proof(&world, &ratio(1, 3));
        }
    }
}

#[trace("FR-196-AC-16", "FR-201-AC-53", "FR-203-AC-42", "FR-204-AC-45", "FR-204-AC-46")]
#[test]
fn ordinary_general_each_settles_active_waiting_and_vacuous_roots_without_certificate_bytes() {
    for (activation, expected) in [
        ("on each (q: M::Call)", Some(ratio(1, 3))),
        ("on each (q: M::Call) when (q.phase = 1)", Some(ratio(1, 3))),
        ("on each (q: M::Call) when (false)", None),
    ] {
        let world = each_cycle(activation, ">= rational(1, 3)", false);
        let mut request = request(&world, "Each");
        request.limits.document.bytes = 1;
        let record = settle_in_mode(request, EvidenceMode::Off);
        let terminal = record.terminal().expect("the conditional fraction settles");
        let TerminalValue::Proved {
            basis,
            certification: Certification::Uncertified,
        } = terminal.value().native_value()
        else {
            panic!("ordinary conditional fraction: {terminal:?}");
        };
        match (basis, expected) {
            (ProofBasis::Exhaustive, None) => {}
            (ProofBasis::ExactValue { value, entries, .. }, Some(expected)) => {
                assert_eq!(value.value(), &expected);
                let [entry] = entries.as_slice() else {
                    panic!("one activating root");
                };
                assert!(entry.binding.is_some() && entry.instance.is_some());
            }
            _ => panic!("unexpected conditional basis: {basis:?}"),
        }
        assert!(terminal.exact_certificate_document().is_none());
        let checked = settle(&world, "Each");
        let checked = checked.terminal().expect("the checked conditional fraction settles");
        let TerminalValue::Proved {
            basis: checked_basis,
            certification: Certification::Certified,
        } = checked.value().native_value()
        else {
            panic!("checked conditional fraction: {checked:?}");
        };
        assert_eq!(basis, checked_basis, "{activation}");
        assert!(checked.exact_certificate_document().is_some());
    }
}

#[trace("FR-196-AC-16", "FR-201-AC-54", "FSpec-FR-725-AC-15", "FR-921-AC-33")]
#[test]
fn general_each_never_activating_retry_cannot_supply_a_zero_conditional_minimum() {
    let world = each_cycle(
        "on each (q: M::Call) when (q.phase = 1)",
        ">= rational(1, 3)",
        true,
    );
    let proof = each_proof(&world, &ratio(1, 3));
    assert!(!proof["conditional"]["reset"]["ranking"]
        .as_array()
        .unwrap()
        .is_empty());
    for part in ["post", "reset"] {
        let mut changed = proof.clone();
        let value = &mut changed["conditional"][part]["values"][0]["value"];
        *value = if *value == json!({"numerator":"0","denominator":"1"}) {
            json!({"numerator":"1","denominator":"1"})
        } else {
            json!({"numerator":"0","denominator":"1"})
        };
        assert!(
            !general_accepted(&world, "Each", &changed),
            "the independent {part} proof rejects a forged value"
        );
    }
}

#[trace("FR-196-AC-16", "FR-201-AC-53", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
#[test]
fn general_each_unreachable_activation_has_a_value_free_vacuous_certificate() {
    let world = each_cycle(
        "on each (q: M::Call) when (false)",
        ">= rational(9, 10)",
        false,
    );
    let record = settle(&world, "Each");
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                ..
            })
        ),
        "{record:#?}"
    );
    let proof = document(&record);
    assert_eq!(proof["conditional"], json!({"mode":"vacuous"}));
    assert_eq!(proof["values"], json!([]));
    assert!(matches!(
        general_check(&world, "Each", &proof),
        Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(_))
    ));
}

#[trace("FR-204-AC-46", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
#[test]
fn general_each_refutation_preserves_the_original_failing_instance() {
    let world = each_cycle(
        "on each (q: M::Call) when (q.phase = 1)",
        ">= rational(1, 2)",
        false,
    );
    let record = settle(&world, "Each");
    assert!(is_refuted(&record), "{record:#?}");
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .found
        .evidence();
    assert!(witness.instance.is_some());
    assert!(matches!(
        world.checker().replay_witness(
            &witness.item,
            witness,
            &ExactProbLimits::default(),
            fixture_bounds().cancel()
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
    ));
}

fn fresh_grid(fresh: &str) -> World {
    let mut package: Value = serde_json::from_slice(&timed_world::timers_document(
        1,
        &[
            ("grow", &["phase", "ts"]),
            ("finish", &["phase", "x", "ts"]),
        ],
    ))
    .expect("timer package");
    package["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(timed_world::wire_field("x", "ix://filament/native/Clock"));
    let claims = every_claim("Lower", "c.phase = 0", "", ">= rational(2, 3)")
        + &every_claim("Upper", "c.phase = 0", "", "<= rational(2, 3)");
    let body = format!(
        "{}\
         unit us : Time = rational(1, 1000000) * s;\n\
         pre Grow using v on M::Call::grow {{ self.phase = 0 and self.x = 1 ms }}\n\
         post Grown using v on M::Call::grow {{ self.phase = 1 and \
         self.ts = sequence[M::Timer {{ x: {fresh}, n: 0 }}] }}\n\
         post GrownData using v on M::Call::grow {{ self.phase = 1 and \
         size(self.ts) = 1 and forall(e in self.ts: e.n = 0) }}\n\
         pre Finish using v on M::Call::finish {{ self.phase = 1 and \
         exists(e in self.ts: e.x = 5 ms) }}\n\
         post Finished using v on M::Call::finish {{ self.phase = 0 and self.x = 0 ms and \
         self.ts = sequence[] }}\n\
         post FinishedData using v on M::Call::finish {{ self.phase = 0 and size(self.ts) = 0 }}\n\
         time invariant TrueTime when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
         time invariant FalseTime when {{ self.phase = 1 }} {{ forall(e in self.ts: e.x <= 5 ms) }}\n\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world_holding(
        &serde_json::to_vec(&package).expect("timer JSON"),
        PROFILES,
        &body,
        &json!({"ts":{"sequence":[]}}),
    )
}

fn fair_limit() -> World {
    let package = timed_world::document(
        &["x"],
        &[
            ("a", &["x"]),
            ("b", &["phase", "x"]),
            ("c", &["phase", "x"]),
        ],
    );
    let claim = every_claim(
        "Upper",
        "c.phase = 0",
        "fair strong Call::b",
        "<= rational(1, 2)",
    );
    let body = format!(
        "{}\
         pre A using v on M::Call::a {{ self.phase = 0 and self.x = 1 ms }}\n\
         post AReturned using v on M::Call::a {{ self.x = 0 ms }}\n\
         pre B using v on M::Call::b {{ self.phase = 0 and self.x = 1 ms }}\n\
         post BDeparted using v on M::Call::b {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre C using v on M::Call::c {{ self.phase = 1 and self.x = 1 ms }}\n\
         post CReturned using v on M::Call::c {{ self.phase = 0 and self.x = 0 ms }}\n\
         time invariant Boundary when {{ true }} {{ self.x <= 1 ms }}\n\
         {claim}",
        timed_world::DENSE,
    );
    timed_world::world(&package, PROFILES, &body)
}

fn initial(timed: &TimedSystem<'_, '_>, exec: &mut EvalContext<'_>) -> TimedState {
    let [initial] = &timed
        .initial(exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))[..]
    else {
        panic!("one original initial state");
    };
    assert!(initial
        .clocks()
        .values()
        .iter()
        .all(|value| *value == ratio(0, 1)));
    initial.clone()
}

fn wait(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    duration: &Rational,
    exec: &mut EvalContext<'_>,
) -> TimedState {
    timed
        .delay(state, duration, exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .expect("the source invariants admit this delay")
}

fn take(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    operation: &str,
    exec: &mut EvalContext<'_>,
) -> TimedState {
    let posts: Vec<_> = timed
        .steps(state, exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_iter()
        .filter(|(step, _)| step.operation().contains(&format!("Call/{operation}\"")))
        .map(|(_, post)| post)
        .collect();
    let Some((first, others)) = posts.split_first() else {
        panic!("the named original operation {operation} is enabled");
    };
    // Several qualified guard/clause rows can name the same physical post.
    // Inspect every row; a different data state or clock effect still fails.
    for post in others {
        assert_same_discrete(timed.system(), first, post, exec);
        assert_eq!(
            first.clocks(),
            post.clocks(),
            "one physical {operation} post across all rows: {posts:#?}"
        );
    }
    first.clone()
}

fn live_clocks(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    exec: &EvalContext<'_>,
) -> Vec<(String, Vec<usize>, Rational)> {
    timed
        .places()
        .iter()
        .zip(state.clocks().values())
        .filter(|(place, _)| {
            timed
                .live(place, state.discrete(), exec)
                .unwrap_or_else(|error| std::panic::panic_any(error))
        })
        .map(|(place, value)| {
            (
                timed
                    .model()
                    .clock(place.clock())
                    .expect("source clock")
                    .name()
                    .to_owned(),
                place.slots().to_vec(),
                value.fixture_copy(),
            )
        })
        .collect()
}

fn assert_same_discrete(
    system: &ModelSystem<'_>,
    left: &TimedState,
    right: &TimedState,
    exec: &EvalContext<'_>,
) {
    let key = |state: &TimedState| {
        system
            .state_key(state.discrete(), IdentityLimits::default(), exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .0
    };
    assert_eq!(key(left), key(right));
}

/// Use exactly the analyzed request's document and scalar ceilings.
pub(super) fn general_check(
    world: &World,
    name: &str,
    proof: &Value,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let original = request(world, name);
    let identity = claim_identity(original.claim).expect("original claim identity");
    world.checker().check_document(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        &serde_json::to_vec(proof).expect("candidate bytes"),
        fsl_replay::ProbabilityDocumentLimits::for_exact(&original.limits),
        fixture_bounds().cancel(),
    )
}

fn general_accepted(world: &World, name: &str, proof: &Value) -> bool {
    matches!(
        general_check(world, name, proof),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    )
}

fn general_proof(world: &World, name: &str, expected: &Rational) -> Value {
    // S1-S3, the initial model and the independent checker subject must all
    // admit before a missing numerical route can be the intended failure.
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let initial = timed
        .initial(&exec)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    assert!(!initial.is_empty(), "original initial states");
    assert!(initial.iter().all(|state| state
        .clocks()
        .values()
        .iter()
        .all(|value| *value == ratio(0, 1))));
    world.checker();
    let record = settle(world, name);
    assert_eq!(proved_value(&record), *expected);
    let proof = document(&record);
    assert_general_metadata(&proof);
    assert!(
        general_accepted(world, name, &proof),
        "independent original-source replay"
    );
    proof
}

fn assert_general_metadata(proof: &Value) {
    assert_eq!(proof["objective"]["timed"]["route"], "region");
    assert_eq!(
        proof["objective"]["timed"]["projection"],
        "region-corner-envelope/v1"
    );
    if proof["kind"] == "conditional" {
        assert!(proof.get("realization").is_none());
        match proof["conditional"]["mode"].as_str() {
            Some("ratio") => assert_general_metadata(&proof["conditional"]["numerator"]),
            Some("optimum") => assert_general_metadata(&proof["conditional"]["post"]),
            Some("vacuous") => {}
            mode => panic!("the original General conditional role: {mode:?}"),
        }
    } else {
        assert_eq!(proof["realization"], json!({"kind":"corner-limit/v1"}));
    }
}

fn general_refutation(world: &World, name: &str) -> Value {
    general_refutation_with_initial_key(world, name).0
}

fn general_refutation_with_initial_key(
    world: &World,
    name: &str,
) -> (Value, fsl_replay::ProbabilityProductKey) {
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    initial(&timed, &mut exec);
    world.checker();
    let record = settle(world, name);
    assert!(
        is_refuted(&record),
        "the interior bound is refuted: {record:#?}"
    );
    let replayed = record
        .probabilistic_counterexample
        .as_ref()
        .expect("independently replayed original-source refutation");
    assert_eq!(replayed.mass(), Some(&ratio(1, 1)));
    let evidence = replayed.found.evidence();
    let independently_replayed = world.checker().replay_witness(
        &evidence.item,
        evidence,
        &ExactProbLimits::default(),
        fixture_bounds().cancel(),
    );
    assert!(
        matches!(
            independently_replayed,
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "a concrete witness crosses the original interior bound: {independently_replayed:?}"
    );
    let proof: Value = serde_json::from_slice(
        evidence
            .subsystem
            .as_ref()
            .expect("replayed subsystem")
            .as_bytes(),
    )
    .expect("the retained subsystem document");
    assert_general_metadata(&proof);
    // A numerically valid envelope refutes the original interior threshold.
    // ThresholdMissed is distinct from an Accepted proof of that false claim.
    assert!(
        matches!(
            general_check(world, name, &proof),
            Ok(ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::ThresholdMissed,
                    ..
                }
            ))
        ),
        "the honest envelope must pass independent reconstruction and numerical checks"
    );
    (proof, evidence.initial_key.clone())
}

fn numerically_checked(world: &World, name: &str, proof: &Value) -> bool {
    matches!(
        general_check(world, name, proof),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
            | Ok(ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::ThresholdMissed,
                    ..
                }
            ))
    )
}

fn rejects_changed_bound(world: &World, name: &str, proof: &Value) {
    let mut altered = proof.clone();
    let value = &mut altered["values"][0]["value"];
    *value = if *value == json!({"numerator":"0","denominator":"1"}) {
        json!({"numerator":"1","denominator":"1"})
    } else {
        json!({"numerator":"0","denominator":"1"})
    };
    assert!(
        !numerically_checked(world, name, &altered),
        "an altered abstract bound must fail replay"
    );
}

/// Setup leaves x=0,y=delta. Each later cycle spends 1-delta true and
/// delta false; its actual clock vector returns exactly, preserving delta.
#[trace("FSpec-FR-725-AC-17", "FR-204-AC-49")]
#[test]
fn persistent_offset_source_keeps_distinct_concrete_continuation_gains() {
    let world = persistent_offset();
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let origin = initial(&timed, &mut exec);
    assert!(timed
        .steps(&origin, &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_empty());
    assert!(timed
        .delay(&origin, &ratio(1, 1), &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_none());
    for (delta, true_duration) in [(ratio(1, 4), ratio(3, 4)), (ratio(3, 4), ratio(1, 4))] {
        let started = take(
            &timed,
            &wait(&timed, &origin, &delta, &mut exec),
            "setup",
            &mut exec,
        );
        assert_eq!(
            live_clocks(&timed, &started, &exec),
            vec![
                ("x".to_owned(), vec![], ratio(0, 1)),
                ("y".to_owned(), vec![], delta.fixture_copy()),
            ]
        );
        assert!(timed
            .steps(&started, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .is_empty());
        let boundary = wait(&timed, &started, &true_duration, &mut exec);
        assert!(timed
            .delay(&boundary, &ratio(1, 10), &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .is_none());
        let down = take(&timed, &boundary, "down", &mut exec);
        let boundary = wait(&timed, &down, &delta, &mut exec);
        assert!(timed
            .delay(&boundary, &ratio(1, 10), &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .is_none());
        let up = take(&timed, &boundary, "up", &mut exec);
        assert_eq!(
            live_clocks(&timed, &up, &exec),
            live_clocks(&timed, &started, &exec)
        );
        assert_same_discrete(&system, &up, &started, &exec);
    }
}

/// The setup prefix is finite. Taking delta arbitrarily near either open
/// endpoint gives original initial infimum 0/supremum 1, without choosing it.
/// The native claim has a legal interior bound; replay proves a crossing
/// witness, not finite attainment or universal acceptance of either endpoint.
#[trace("FSpec-FR-725-AC-17", "FR-204-AC-49")]
#[test]
fn persistent_offset_general_refutes_both_interior_half_bounds() {
    let world = persistent_offset();
    for name in ["Lower", "Upper"] {
        let proof = general_refutation(&world, name);
        rejects_changed_bound(&world, name, &proof);
        let mut omitted = proof.clone();
        omitted["values"]
            .as_array_mut()
            .expect("complete bound rows")
            .remove(0);
        assert!(
            !numerically_checked(&world, name, &omitted),
            "the original setup row remains covered"
        );
    }
}

/// The timed profile retains the original directional long-run reading when
/// surviving clock ages require the General projection.
#[trace("FR-186-AC-15", "FR-204-AC-49", "FSpec-FR-407-AC-7")]
#[test]
fn timed_profile_persistent_offset_replays_both_directional_refutations() {
    let world = persistent_offset_profile("ev");
    for (name, reading, expected) in [
        ("Lower", "liminf", ratio(0, 1)),
        ("Upper", "limsup", ratio(1, 1)),
    ] {
        let original = request(&world, name);
        assert_eq!(
            fsl_semantics::check::temporal_profile_from_identity(
                original.claim.profile().identity()
            ),
            Some(filament_checked::model::temporal::TemporalProfile::Timed)
        );
        let (proof, initial_key) = general_refutation_with_initial_key(&world, name);
        let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&original.limits);
        let decoded = fsl_replay::read_general_long_run_probability_certificate(
            &serde_json::to_vec(&proof).expect("retained General envelope"),
            limits,
            fixture_bounds().cancel(),
        )
        .expect("the shared General document owner");
        let initial = decoded
            .certificate
            .values
            .iter()
            .find(|row| row.state == initial_key)
            .expect("the original initial key remains covered");
        assert_eq!(initial.value, expected);
        assert_eq!(proof["objective"]["timed"]["reading"], reading);
        rejects_changed_bound(&world, name, &proof);
    }
}

/// This executes the constructor; its 9/2 ms age is live for the false
/// half millisecond, while the observed phase clock survives Grow at 1 ms.
#[trace("FSpec-FR-725-AC-19", "FR-204-AC-50")]
#[test]
fn fresh_grid_source_executes_one_then_half_millisecond_cycle() {
    let world = fresh_grid("4500 us");
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let origin = initial(&timed, &mut exec);
    assert_eq!(
        live_clocks(&timed, &origin, &exec),
        vec![("x".to_owned(), vec![], ratio(0, 1))]
    );
    assert!(timed
        .steps(&origin, &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_empty());
    let boundary = wait(&timed, &origin, &ratio(1, 1), &mut exec);
    assert!(timed
        .delay(&boundary, &ratio(1, 10), &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_none());
    let grown = take(&timed, &boundary, "grow", &mut exec);
    let mut clocks = live_clocks(&timed, &grown, &exec);
    clocks.sort_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));
    assert_eq!(
        clocks,
        vec![
            ("ts.[slot].x".to_owned(), vec![0], ratio(9, 2)),
            ("x".to_owned(), vec![], ratio(1, 1)),
        ]
    );
    assert!(timed
        .steps(&grown, &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_empty());
    let boundary = wait(&timed, &grown, &ratio(1, 2), &mut exec);
    assert!(timed
        .delay(&boundary, &ratio(1, 10), &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_none());
    let finished = take(&timed, &boundary, "finish", &mut exec);
    assert_eq!(
        live_clocks(&timed, &finished, &exec),
        live_clocks(&timed, &origin, &exec)
    );
    assert_same_discrete(&system, &finished, &origin, &exec);
}

/// The repeating cycle has true duration 1 and total duration 3/2 ms,
/// hence ratio 2/3. The executed Fresh age contributes denominator 2.
#[trace("FSpec-FR-725-AC-19", "FR-204-AC-50")]
#[test]
fn fresh_grid_general_certifies_two_thirds_on_full_lcd_two() {
    let world = fresh_grid("4500 us");
    for name in ["Lower", "Upper"] {
        let proof = general_proof(&world, name, &ratio(2, 3));
        assert_eq!(proof["objective"]["timed"]["scale"], "2");
        rejects_changed_bound(&world, name, &proof);
        let mut altered = proof.clone();
        altered["objective"]["timed"]["scale"] = json!("1");
        assert!(!general_accepted(&world, name, &altered));
        assert!(
            !general_accepted(&fresh_grid("4000 us"), name, &proof),
            "Fresh constants are original-source evidence"
        );
    }
}

#[trace("FSpec-FR-725-AC-21", "FR-204-AC-51")]
#[test]
fn fair_limit_source_keeps_b_c_excursions_and_the_strong_b_obligation() {
    let world = fair_limit();
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Upper");
    assert_eq!(claim.fairness().len(), 1);
    assert_eq!(claim.fairness()[0].kind(), FairnessKind::Strong);
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let origin = initial(&timed, &mut exec);
    assert!(timed
        .steps(&origin, &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_empty());
    let boundary = wait(&timed, &origin, &ratio(1, 1), &mut exec);
    assert_eq!(
        timed
            .steps(&boundary, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .len(),
        2
    );
    assert!(timed
        .delay(&boundary, &ratio(1, 10), &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_none());
    let a = take(&timed, &boundary, "a", &mut exec);
    assert_same_discrete(&system, &a, &origin, &exec);
    assert_eq!(
        live_clocks(&timed, &a, &exec),
        live_clocks(&timed, &origin, &exec)
    );
    let b = take(&timed, &boundary, "b", &mut exec);
    assert!(timed
        .steps(&b, &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_empty());
    let boundary = wait(&timed, &b, &ratio(1, 1), &mut exec);
    assert_eq!(
        timed
            .steps(&boundary, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .len(),
        1
    );
    assert!(timed
        .delay(&boundary, &ratio(1, 10), &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_none());
    let c = take(&timed, &boundary, "c", &mut exec);
    assert_same_discrete(&system, &c, &origin, &exec);
    assert_eq!(
        live_clocks(&timed, &c, &exec),
        live_clocks(&timed, &origin, &exec)
    );
}

/// A fixed B probability delta has one unit of true residence per visit
/// to s and delta units false, so 1/(1+delta)<1. Sparse B/C excursions
/// approach 1 while visiting B infinitely often; A alone is an unfair core.
/// Replay checks a finite fair crossing of 1/2; it cannot establish exact
/// universal endpoint acceptance through the proof-only engine value field.
#[trace("FSpec-FR-725-AC-21", "FR-204-AC-51")]
#[test]
fn fair_limit_general_refutes_the_interior_half_bound_with_fair_replay() {
    let world = fair_limit();
    let proof = general_refutation(&world, "Upper");
    rejects_changed_bound(&world, "Upper", &proof);
    let mut altered = proof.clone();
    altered["objective"]["fairness"] = json!([]);
    assert!(
        !numerically_checked(&world, "Upper", &altered),
        "the fair claim cannot use an unfair objective"
    );
}

fn observation_core_prototype() -> World {
    let mut package: Value = serde_json::from_slice(&timed_world::timers_document(
        1,
        &[
            ("grow", &["phase", "ts"]),
            ("finish", &["phase", "x", "ts"]),
        ],
    ))
    .expect("bounded Timer package");
    package["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(timed_world::wire_field("x", "ix://filament/native/Clock"));
    let claim = every_claim(
        "Upper",
        "c.phase = 0 and c.x <= 1 ms",
        "",
        "<= rational(1, 2)",
    );
    let body = format!(
        "{}\
         pre Grow using v on M::Call::grow {{ self.phase = 0 and self.x > 0 ms }}\n\
         post Grown using v on M::Call::grow {{ self.phase = 1 and \
         self.ts = sequence[M::Timer {{ x: 0 ms, n: 0 }}] }}\n\
         post GrownData using v on M::Call::grow {{ self.phase = 1 and \
         size(self.ts) = 1 and forall(e in self.ts: e.n = 0) }}\n\
         pre Finish using v on M::Call::finish {{ self.phase = 1 and \
         forall(e in self.ts: e.x >= 1 ms) }}\n\
         post Finished using v on M::Call::finish {{ self.phase = 0 and self.x = 0 ms and \
         self.ts = sequence[] }}\n\
         post FinishedData using v on M::Call::finish {{ self.phase = 0 and size(self.ts) = 0 }}\n\
         time invariant TimerDeadline when {{ true }} {{ forall(e in self.ts: e.x <= 1 ms) }}\n\
         {claim}",
        timed_world::DENSE,
    );
    timed_world::world_holding(
        &serde_json::to_vec(&package).expect("Timer package JSON"),
        PROFILES,
        &body,
        &json!({"ts":{"sequence":[]}}),
    )
}

/// Source mechanics only: actual letters T/F/T have durations N/1 at
/// stamps 0,N,N+1. No observation occurs during the finite wait to Grow,
/// so the true letter at 0 is held even after Call.x crosses its P bound.
/// These two finite controls do not establish a General limiting envelope.
#[trace("FR-924-AC-10", "FSpec-FR-725-AC-16")]
#[test]
fn observation_core_source_preserves_held_letters_through_finite_timer_return_cycles() {
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_eval::simulation::model::PredicateReading;

    let world = observation_core_prototype();
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    world.checker();
    let origin = initial(&timed, &mut exec);
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Upper");
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("the original delay-fraction predicate");
    };
    assert!(predicate.clock_parts().is_some());
    let binding = world.reference("c");
    let read = |state: &TimedState, ctx: &mut EvalContext<'_>| {
        timed
            .claim_readings(state, &[(predicate, Some(&binding))], ctx)
            .expect("the original object's shared timed reading")
            .pop()
            .expect("one predicate")
    };
    assert!(matches!(
        read(&origin, &mut exec)
            .at(origin.clocks(), &exec)
            .expect("fixture clock reading fits"),
        PredicateReading::True
    ));
    assert!(timed
        .invariants(origin.discrete(), &mut exec)
        .expect("empty collection bounds")
        .is_empty());
    assert!(timed
        .is_quiescent(origin.discrete(), &mut exec)
        .expect("empty bounds are quiescent"));
    assert!(timed
        .steps(&origin, &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .is_empty());
    assert_eq!(
        live_clocks(&timed, &origin, &exec),
        vec![("x".to_owned(), vec![], ratio(0, 1))]
    );

    for (n, expected) in [(2, ratio(2, 3)), (4, ratio(4, 5))] {
        let before_grow = wait(&timed, &origin, &ratio(n, 1), &mut exec);
        assert!(timed
            .steps(&before_grow, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .iter()
            .all(|(step, _)| step.operation().contains("Call/grow\"")));
        assert!(timed
            .is_quiescent(before_grow.discrete(), &mut exec)
            .expect("free Grow does not prevent idle"));
        let grown = take(&timed, &before_grow, "grow", &mut exec);
        let mut clocks = live_clocks(&timed, &grown, &exec);
        clocks.sort_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));
        assert_eq!(
            clocks,
            vec![
                ("ts.[slot].x".to_owned(), vec![0], ratio(0, 1)),
                ("x".to_owned(), vec![], ratio(n, 1)),
            ]
        );
        assert!(matches!(
            read(&grown, &mut exec)
                .at(grown.clocks(), &exec)
                .expect("fixture clock reading fits"),
            PredicateReading::False
        ));
        assert_eq!(
            timed
                .invariants(grown.discrete(), &mut exec)
                .expect("live Timer upper bound")
                .len(),
            1
        );
        assert!(!timed
            .is_quiescent(grown.discrete(), &mut exec)
            .expect("live Timer bounds delay"));
        assert!(timed
            .steps(&grown, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .is_empty());
        let half = wait(&timed, &grown, &ratio(1, 2), &mut exec);
        assert!(timed
            .steps(&half, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .is_empty());
        let boundary = wait(&timed, &grown, &ratio(1, 1), &mut exec);
        let mut boundary_clocks = live_clocks(&timed, &boundary, &exec);
        boundary_clocks.sort_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));
        assert_eq!(
            boundary_clocks,
            vec![
                ("ts.[slot].x".to_owned(), vec![0], ratio(1, 1)),
                ("x".to_owned(), vec![], ratio(n + 1, 1)),
            ]
        );
        assert!(timed
            .delay(&boundary, &ratio(1, 10), &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .is_none());
        assert!(timed
            .steps(&boundary, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .iter()
            .all(|(step, _)| step.operation().contains("Call/finish\"")));
        let finished = take(&timed, &boundary, "finish", &mut exec);
        assert!(matches!(
            read(&finished, &mut exec)
                .at(finished.clocks(), &exec)
                .expect("fixture clock reading fits"),
            PredicateReading::True
        ));
        assert_eq!(
            live_clocks(&timed, &finished, &exec),
            live_clocks(&timed, &origin, &exec)
        );
        assert_same_discrete(&system, &finished, &origin, &exec);

        // Call.x measures elapsed time from the initial reset through the
        // return boundary; Grow's frame does not reset this observed age.
        let carried = &clocks[1].2;
        let total = &boundary_clocks[1].2;
        assert_eq!(carried.denominator(), ratio(1, 1).denominator());
        assert_eq!(total.denominator(), ratio(1, 1).denominator());
        let residence = Rational::from_parts(
            carried.numerator(),
            total.numerator(),
            fsl_replay_base::test_support::fixture_bounds(),
        )
        .expect("the observed total duration is positive");
        assert_eq!(
            residence, expected,
            "finite original-position residence, N={n}"
        );
    }
}

fn clock_predicate_idle() -> World {
    let document = timed_world::document(&["x"], &[("send", &["late", "x"])]);
    let predicate = "not c.late and c.x <= 2 ms";
    let claims = every_claim("Lower", predicate, "", ">= rational(1, 2)")
        + &every_claim("Upper", predicate, "", "<= rational(1, 2)");
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ not self.late and self.x > 1 ms }}\n\
         post Sent using v on M::Call::send {{ self.late = true and self.x = 0 ms }}\n\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world(&document, PROFILES, &body)
}

/// An idle observation advances the original clock before reading P, even
/// when send is enabled. Physical waiting alone does not emit a position.
#[trace("FSpec-FR-725-AC-16")]
#[test]
fn clock_predicate_source_tail_reads_advanced_ages_with_an_enabled_free_operation() {
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_eval::simulation::model::PredicateReading;

    let world = clock_predicate_idle();
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let origin = initial(&timed, &mut exec);
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Upper");
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("the original delay-fraction claim");
    };
    assert!(predicate.clock_parts().is_some());
    let binding = world.reference("c");
    let read = |state: &TimedState, ctx: &mut EvalContext<'_>| {
        timed
            .claim_readings(state, &[(predicate, Some(&binding))], ctx)
            .expect("the shared original-object timed reading")
            .pop()
            .expect("one predicate")
    };
    let reading = read(&origin, &mut exec);
    assert!(matches!(
        reading
            .at(origin.clocks(), &exec)
            .expect("fixture clock reading fits"),
        PredicateReading::True
    ));
    assert_eq!(
        reading
            .constant_after(origin.clocks(), None, &exec)
            .expect("fixture clock reading fits"),
        None
    );
    let holds = reading
        .holds_after(origin.clocks(), &exec)
        .expect("fixture delay set fits")
        .expect("defined clock-P");
    let [interval] = holds.intervals() else {
        panic!("one bounded true interval");
    };
    assert_eq!(interval.lower(), (&ratio(0, 1), false));
    assert_eq!(interval.upper(), Some((&ratio(2, 1), true)));

    let enabled = wait(&timed, &origin, &ratio(3, 2), &mut exec);
    assert!(timed
        .is_quiescent(enabled.discrete(), &mut exec)
        .expect("qualified idle source"));
    assert_eq!(
        timed
            .steps(&enabled, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .len(),
        1
    );
    let at_two = wait(&timed, &origin, &ratio(2, 1), &mut exec);
    assert!(matches!(
        read(&at_two, &mut exec)
            .at(at_two.clocks(), &exec)
            .expect("fixture clock reading fits"),
        PredicateReading::True
    ));
    let at_three = wait(&timed, &origin, &ratio(3, 1), &mut exec);
    assert!(matches!(
        read(&at_three, &mut exec)
            .at(at_three.clocks(), &exec)
            .expect("fixture clock reading fits"),
        PredicateReading::False
    ));
    assert_eq!(
        read(&at_three, &mut exec)
            .constant_after(at_three.clocks(), None, &exec)
            .expect("fixture clock reading fits"),
        Some(false)
    );
    let sent = take(&timed, &enabled, "send", &mut exec);
    assert!(matches!(
        read(&sent, &mut exec)
            .at(sent.clocks(), &exec)
            .expect("fixture clock reading fits"),
        PredicateReading::False
    ));
    assert_eq!(
        read(&sent, &mut exec)
            .constant_after(sent.clocks(), None, &exec)
            .expect("fixture clock reading fits"),
        Some(false)
    );
}

/// Every admitted run either sends once or has divergent qualified idle
/// observations. The initially true held interval is finite on each run,
/// however long its first wait, so both original initial envelopes are 0.
#[trace(
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-14",
    "FSpec-FR-725-AC-22",
    "FR-924-AC-10"
)]
#[test]
fn clock_predicate_general_rejects_a_positive_gain_from_unobserved_waiting() {
    let world = clock_predicate_idle();
    let proof = general_proof(&world, "Upper", &ratio(0, 1));
    rejects_changed_bound(&world, "Upper", &proof);
    let lower = general_refutation(&world, "Lower");
    let original = request(&world, "Lower");
    let typed = fsl_replay::read_general_long_run_probability_certificate(
        &serde_json::to_vec(&lower).expect("General document"),
        fsl_replay::ProbabilityDocumentLimits::for_exact(&original.limits),
        fixture_bounds().cancel(),
    )
    .expect("shared General certificate owner");
    assert!(!typed.certificate.values.is_empty());
    assert!(typed
        .certificate
        .values
        .iter()
        .all(|row| row.value == ratio(0, 1)));

    let mut altered = proof.clone();
    let row = altered["values"]
        .as_array_mut()
        .expect("complete values")
        .iter_mut()
        .find(|row| {
            let raw = URL_SAFE_NO_PAD
                .decode(row["state"].as_str().expect("key"))
                .expect("base64url key");
            let key: Value = serde_json::from_slice(&raw).expect("complete key");
            key[5] == json!(["delay-long-run", "region-ready", true])
        })
        .expect("an original true-P actual position remains represented");
    let raw = URL_SAFE_NO_PAD
        .decode(row["state"].as_str().expect("key"))
        .expect("base64url key");
    let mut key: Value = serde_json::from_slice(&raw).expect("complete key");
    key[5] = fsl_replay::GeneralLongRunControl::Ready { held: false }
        .to_json()
        .expect("the shared closed monitor owner");
    row["state"] =
        json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&key).expect("altered complete key")));
    assert!(
        !numerically_checked(&world, "Upper", &altered),
        "source reconstruction must reject an altered actual-position P bit"
    );
}

/// The legal interior claim is false because its original initial maximum
/// envelope is 1. The retained General rows certify that envelope through
/// an independently observing covered component; they do not claim that
/// the finite N=2 or N=4 source controls attain 1.
#[trace("FSpec-FR-725-AC-22")]
#[test]
fn timer_return_general_certifies_unit_initial_envelope_through_observing_cover() {
    use fsl_replay::{
        read_general_long_run_probability_certificate,
        write_general_long_run_probability_certificate, GeneralLongRunControl, LongRunOptimization,
        ProbabilityLimitReading,
    };

    let world = observation_core_prototype();
    let (proof, initial_key) = general_refutation_with_initial_key(&world, "Upper");
    let original = request(&world, "Upper");
    let document_limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&original.limits);
    let root = TestRoot::new();
    let cancel = root.bounds().cancel();
    let mut honest = read_general_long_run_probability_certificate(
        &serde_json::to_vec(&proof).expect("retained General envelope document"),
        document_limits,
        cancel,
    )
    .expect("the shared General evidence owner");
    assert_eq!(
        honest.certificate.optimization,
        LongRunOptimization::Maximum
    );
    assert_eq!(honest.reading, ProbabilityLimitReading::Limsup);
    assert!(honest.conditional.is_none(), "the original on-origin model");
    let original_initial = honest
        .certificate
        .values
        .iter()
        .find(|row| row.state == initial_key)
        .expect("the independently replayed original initial key is covered");
    assert_eq!(original_initial.value, ratio(1, 1));
    assert!(
        honest
            .certificate
            .components
            .iter()
            .any(|component| component.value == ratio(1, 1) && component.gain == ratio(1, 1)),
        "the unit envelope has a transported gain-optimal component"
    );

    let wire = |document: &fsl_replay::GeneralLongRunDocument| -> Value {
        serde_json::from_slice(
            &write_general_long_run_probability_certificate(document, document_limits, cancel)
                .expect("the altered document retains the declared General wire shape"),
        )
        .expect("General JSON")
    };
    let row = honest
        .certificate
        .values
        .iter_mut()
        .find(|row| row.state == initial_key)
        .expect("the original initial bound row");
    let original_value = std::mem::replace(&mut row.value, ratio(0, 1));
    assert!(
        !numerically_checked(&world, "Upper", &wire(&honest)),
        "an altered original initial envelope fails independent reconstruction"
    );
    honest
        .certificate
        .values
        .iter_mut()
        .find(|row| row.state == initial_key)
        .expect("the original initial bound row")
        .value = original_value;

    let finish_at = honest
        .certificate
        .values
        .iter()
        .position(|row| {
            match GeneralLongRunControl::from_key(&row.state, document_limits)
                .expect("the typed General source stage")
            {
                GeneralLongRunControl::Operation { identity, .. } => identity
                    .transition_identity(filament_canonical::Limits::new(document_limits.bytes))
                    .expect("the existing source scheduled identity")
                    .operation()
                    .contains("Call/finish\""),
                _ => false,
            }
        })
        .expect("the complete current Finish law remains covered beside the waiting core");
    let mut omitted_return = honest;
    omitted_return.certificate.values.remove(finish_at);
    assert!(
        !numerically_checked(&world, "Upper", &wire(&omitted_return)),
        "the gain core cannot erase an original return-operation law row"
    );
}

fn given_minimum_physical_fairness() -> World {
    let package = timed_world::document(&["x"], &[("A", &["x"]), ("B", &[])]);
    let body = format!(
        "{}\
         pre AEnabled using v on M::Call::A {{ true }}\n\
         post AReset using v on M::Call::A {{ self.x = 0 ms }}\n\
         pre BEnabled using v on M::Call::B {{ true }}\n\
         post BQueried using v on M::Call::B {{ true }}\n\
         delay M::Call::A ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::B ~ discrete {{ 2 ms: 1 }};\n\
         probabilistic Fair using inf on M over (c: M::Call) \
         under every scheduler fair strong Call::B on origin {{ \
         long_run_fraction holds(c.phase = 0) weighted by delay >= rational(1, 2) }}\n",
        timed_world::DENSE,
    );
    timed_world::world(&package, PROFILES, &body)
}

/// Authenticate the candidate's source law and the physical fairness
/// reader only. A finite prefix and its physical A-loop reading do not
/// establish an EN-5 fair-domain verdict or an empty-domain payoff.
#[trace("FSpec-FR-725-AC-16")]
#[test]
fn given_minimum_source_repeats_a_while_physical_b_remains_enabled() {
    use filament_checked::model::probabilistic::DelayDistribution;
    use filament_semantic_value::fairness::FairnessGranularity;
    use fsl_eval::simulation::model::TimedBehaviour;

    let world = given_minimum_physical_fairness();
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    world.checker();
    let origin = initial(&timed, &mut exec);
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Fair");
    assert!(matches!(
        &claim.scheduler(),
        filament_checked::model::probabilistic::ProbScheduler::Every
    ));
    assert_eq!(claim.fairness().len(), 1);
    assert_eq!(claim.fairness()[0].kind(), FairnessKind::Strong);
    assert_eq!(
        claim.fairness()[0].granularity(),
        FairnessGranularity::Whole
    );
    assert_eq!(claim.fairness()[0].operation().name(), "B");
    assert!(timed
        .invariants(origin.discrete(), &mut exec)
        .expect("no invariant")
        .is_empty());
    assert!(!timed
        .is_urgent(origin.discrete(), &mut exec)
        .expect("no urgency"));

    let mut behaviour = TimedBehaviour::new(origin.clone(), &exec).expect("the behaviour starts");
    for cycle in 1..=3 {
        let state = behaviour.last().state();
        let mut given = std::collections::BTreeMap::new();
        let mut a_transition = None;
        let mut seen_b = false;
        for window in timed
            .scheduled_windows(state, &mut exec)
            .expect("all original Given windows")
        {
            assert!(window.transition.transition().arguments().is_empty());
            let (name, expected) = if window.transition.operation().contains("Call/A\"") {
                let transition = system
                    .clone_transition_within(
                        window.transition.transition(),
                        IdentityLimits::default(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .unwrap_or_else(|error| match error {
                        fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                            std::panic::panic_any(stop)
                        }
                        other => panic!("fixture transition copies: {other:?}"),
                    });
                if let Some(previous) = &a_transition {
                    assert_eq!(
                        previous, &transition,
                        "duplicate rows retain the same A identity"
                    );
                }
                a_transition = Some(transition);
                ("A", ratio(1, 1))
            } else {
                assert!(
                    window.transition.operation().contains("Call/B\""),
                    "no foreign racer"
                );
                seen_b = true;
                let enabled = timed
                    .enabled_delays(state, &window.transition, &mut exec)
                    .expect("B's original physical enabledness");
                assert_eq!(enabled.len(), 1);
                assert_eq!(enabled[0].lower(), (&ratio(0, 1), true));
                assert_eq!(enabled[0].upper(), None, "B's physical guard never closes");
                ("B", ratio(2, 1))
            };
            let Some(DelayDistribution::Discrete(support)) = timed.delay_law(&window) else {
                panic!("both original identities have a Given law");
            };
            assert_eq!(support.as_slice(), [(expected.fixture_copy(), ratio(1, 1))]);
            assert!(window.intervals.iter().any(|interval| interval
                .contains(&expected, &exec)
                .expect("fixture delay comparison fits")));
            if let Some(previous) = given.insert(name, expected.fixture_copy()) {
                assert_eq!(
                    previous, expected,
                    "duplicate rows preserve the original law"
                );
            }
        }
        assert!(seen_b, "the current source still retains B");
        assert_eq!(given.len(), 2);
        assert!(
            fixture_less(&given["A"], &given["B"]),
            "the exact singleton Given vector has unique minimum A"
        );
        let b_target = take(&timed, state, "B", &mut exec);
        assert_same_discrete(&system, &b_target, state, &exec);
        assert_eq!(
            b_target.clocks(),
            state.clocks(),
            "every B query post is unchanged"
        );

        let delayed = wait(&timed, state, &ratio(1, 1), &mut exec);
        let expected_post = take(&timed, &delayed, "A", &mut exec);
        assert_same_discrete(&system, &expected_post, &origin, &exec);
        assert_eq!(
            expected_post.clocks(),
            origin.clocks(),
            "A resets the sole source age"
        );
        behaviour
            .advance(
                &timed,
                &ratio(1, 1),
                &a_transition.expect("the original A identity is present"),
                &mut exec,
            )
            .expect("the exact one-millisecond A source step");
        assert_same_discrete(&system, behaviour.last().state(), &expected_post, &exec);
        assert_eq!(behaviour.last().state().clocks(), expected_post.clocks());
        assert_eq!(behaviour.last().stamp(), &ratio(cycle, 1));
    }
    assert_eq!(behaviour.positions().len(), 4);
    let enabled = timed
        .loop_enabled(&behaviour, 0, &ratio(0, 1), &mut exec)
        .expect("the native physical loop-enabled reader");
    assert_eq!(enabled.len(), 3);
    assert!(enabled.iter().all(|window| window
        .iter()
        .any(|step| step.operation().contains("Call/B\""))));
    assert!(
        !timed
            .strongly_fair(
                &behaviour,
                0,
                &ratio(0, 1),
                |step| step.operation().contains("Call/B\""),
                &mut exec
            )
            .expect("the original strong physical-fairness reader"),
        "the physical A-only loop does not take its repeatedly enabled B"
    );
}
#[trace(
    "FR-196-AC-15",
    "FR-196-AC-16",
    "FR-204-AC-46",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15"
)]
#[test]
fn general_each_keeps_over_binding_distinct_from_the_activation_instance() {
    let package = timed_world::document(&["x"], &[]);
    let body = format!(
        "{}\
        probabilistic Each using inf on M over (c: M::Call) under every scheduler \
        on each (q: M::Call) when (q.inflight) \
        {{ long_run_fraction holds(c.inflight) weighted by delay >= rational(1, 10) }}\n",
        timed_world::DENSE,
    );
    let world = timed_world::world_armed(&package, PROFILES, &body, &["a", "b"], &["b"]);
    let record = settle(&world, "Each");
    assert!(is_refuted(&record), "{record:#?}");
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .found
        .evidence();
    assert_eq!(witness.binding.as_ref().unwrap().object().as_str(), "a");
    assert_eq!(witness.instance.as_ref().unwrap().object().as_str(), "b");
    assert!(matches!(
        world.checker().replay_witness(
            &witness.item,
            witness,
            &ExactProbLimits::default(),
            fixture_bounds().cancel()
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
    ));
    let mut swapped = copy_witness(&world.system(), witness);
    swapped.instance = swapped
        .binding
        .as_ref()
        .map(|reference| super::copy_object_reference(reference));
    assert!(
        !matches!(
            world.checker().replay_witness(
                &swapped.item,
                &swapped,
                &ExactProbLimits::default(),
                fixture_bounds().cancel(),
            ),
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "the over binding cannot replace the original activating instance"
    );
    let proof: Value =
        serde_json::from_slice(witness.subsystem.as_ref().unwrap().as_bytes()).unwrap();
    let values = proof["values"].as_array().unwrap();
    assert_eq!(
        values.len(),
        2,
        "q=a is independently vacuous for both over bindings"
    );
    assert!(values
        .iter()
        .any(|row| row["value"] == json!({"numerator":"0", "denominator":"1"})));
    assert!(values
        .iter()
        .any(|row| row["value"] == json!({"numerator":"1", "denominator":"1"})));
    assert!(numerically_checked(&world, "Each", &proof));
}

#[trace(
    "FR-196-AC-16",
    "FR-204-AC-46",
    "FR-924-AC-10",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15"
)]
#[test]
fn general_each_fairness_excludes_a_waiting_retry_cover_without_inventing_zero() {
    let world = each_cycle(
        "fair strong Call::up on each (q: M::Call) when (q.phase = 1)",
        ">= rational(1, 3)",
        true,
    );
    each_proof(&world, &ratio(1, 3));
}

fn bounded_general_lock() -> World {
    let package = timed_world::document(&["x"], &[("never", &["x"])]);
    let claims = every_claim("Upper", "c.x >= 0 ms", "", "<= rational(1, 10)")
        + &every_claim("Lower", "c.x >= 0 ms", "", ">= rational(1, 10)");
    let body = format!(
        "{}\
        pre Never using v on M::Call::never {{ self.x > 3 ms }}\n\
        post Unreachable using v on M::Call::never {{ self.x = 0 ms }}\n\
        time invariant Bound when {{ true }} {{ self.x <= 2 ms }}\n\
        {claims}",
        timed_world::DENSE,
    );
    timed_world::world(&package, PROFILES, &body)
}

#[trace("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
#[test]
fn general_original_bounded_lock_pays_zero_even_when_the_last_predicate_is_true() {
    let world = bounded_general_lock();
    let proof = general_proof(&world, "Upper", &ratio(0, 1));
    assert_eq!(proof["components"], json!([]));
    rejects_changed_bound(&world, "Upper", &proof);
    general_refutation(&world, "Lower");
}

#[trace(
    "FR-196-AC-28",
    "FR-204-AC-44",
    "FR-921-AC-33",
    "FR-924-AC-10",
    "FSpec-FR-725-AC-16"
)]
#[test]
fn general_mandatory_race_window_cannot_be_skipped_into_a_virtual_zero_payoff() {
    let package = timed_world::document(&["x"], &[("tick", &["phase", "x"])]);
    let claims = every_claim("Lower", "c.x >= 0 ms", "", ">= rational(9, 10)")
        + &every_claim("Upper", "c.x >= 0 ms", "", "<= rational(9, 10)");
    let body = format!(
        "{}\
        pre Tick using v on M::Call::tick {{ self.phase = 0 and self.x = 1 ms }}\n\
        post Ticked using v on M::Call::tick {{ self.phase = 1 and self.x = 0 ms }}\n\
        time invariant Bound when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n\
        {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(&package, PROFILES, &body);
    general_proof(&world, "Lower", &ratio(1, 1));
    general_refutation(&world, "Upper");
}
#[trace(
    "FR-196-AC-16",
    "FR-196-AC-18",
    "FR-204-AC-46",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-412-AC-35"
)]
#[test]
fn general_each_reset_rows_keep_both_original_roots_after_waiting_histories_converge() {
    let package = timed_world::document(
        &["x"],
        &[
            ("normalize", &["phase", "retried", "x"]),
            ("up", &["phase", "x"]),
            ("down", &["phase", "x"]),
        ],
    );
    let body = format!(
        "{}\
        pre Normalize using v on M::Call::normalize {{ self.phase = 0 and self.x = 0 ms }}\n\
        post Normalized using v on M::Call::normalize {{ self.phase = 1 and not self.retried and self.x = 0 ms }}\n\
        pre Up using v on M::Call::up {{ self.phase = 1 and self.x = 1 ms }}\n\
        post Upped using v on M::Call::up {{ self.phase = 2 and self.x = 0 ms }}\n\
        pre Down using v on M::Call::down {{ self.phase = 2 and self.x = 2 ms }}\n\
        post Downed using v on M::Call::down {{ self.phase = 1 and self.x = 0 ms }}\n\
        time invariant Initial when {{ self.phase = 0 }} {{ self.x <= 0 ms }}\n\
        time invariant TrueTime when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
        time invariant FalseTime when {{ self.phase = 2 }} {{ self.x <= 2 ms }}\n\
        probabilistic Each using inf on M over (c: M::Call) under every scheduler \
        on each (q: M::Call) when (q.phase = 2) \
        {{ long_run_fraction holds(q.phase = 1) weighted by delay >= rational(1, 3) }}\n",
        timed_world::DENSE,
    );
    let mut world = timed_world::world(&package, PROFILES, &body);
    let mut second: Value =
        serde_json::from_slice(world.documents.snapshots.values().next().unwrap()).unwrap();
    second["identity"]["identity"] = json!("s1");
    second["populations"][0]["objects"][0]["fields"]["retried"] = json!({"boolean":true});
    let bytes = serde_json::to_vec(&second).unwrap();
    let reference = fsl_semantics::model::observation::document_reference(&bytes).unwrap();
    world.documents.snapshots.insert(reference.clone(), bytes);
    let mut original = request(&world, "Each");
    original.subject.simulation.initial.push(reference.clone());
    let identity = claim_identity(original.claim).unwrap();
    let document_limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&original.limits);
    let engines = Engines::fsl().unwrap();
    let analysis_request = original;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        RequestIndex::new(0),
        analysis_request,
        crate::route::value_limits(),
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert_eq!(proved_value(&record), ratio(1, 3));
    let proof = document(&record);
    assert_eq!(proof["values"].as_array().unwrap().len(), 2);
    let mut input = world.subject_input();
    input.initial.push(reference);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let checker =
        fsl_replay::ProbabilityCheckSubject::from_checked(&world.package, input, &mut exec)
            .unwrap();
    let checked = |offered: &Value| {
        checker.check_document(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            &serde_json::to_vec(offered).unwrap(),
            document_limits,
            root.bounds().cancel(),
        )
    };
    assert!(matches!(
        checked(&proof),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
    let rows = proof["conditional"]["reset"]["values"].as_array().unwrap();
    let mut roots_by_source = std::collections::BTreeMap::<Vec<u8>, Vec<u64>>::new();
    for row in rows {
        let bytes = URL_SAFE_NO_PAD
            .decode(row["state"].as_str().unwrap())
            .unwrap();
        let mut key: Vec<Value> = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(key.len(), 9);
        let root = key.pop().unwrap().as_u64().unwrap();
        roots_by_source
            .entry(serde_json::to_vec(&key).unwrap())
            .or_default()
            .push(root);
    }
    assert!(
        roots_by_source.values().any(|roots| roots == &[0, 1]),
        "converged waiting keys retain both original reset targets"
    );
    let mut omitted = proof.clone();
    for member in ["values", "policy", "ranking"] {
        omitted["conditional"]["reset"][member]
            .as_array_mut()
            .unwrap()
            .retain(|row| {
                let bytes = URL_SAFE_NO_PAD
                    .decode(row["state"].as_str().unwrap())
                    .unwrap();
                let key: Vec<Value> = serde_json::from_slice(&bytes).unwrap();
                key.last() != Some(&json!(1))
            });
    }
    assert!(
        !matches!(
            checked(&omitted),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ),
        "each original root requires its complete independent reset proof"
    );
}

#[trace(
    "FR-196-AC-15",
    "FR-196-AC-28",
    "FR-196-AC-31",
    "FR-204-AC-46",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15"
)]
#[test]
fn general_each_given_and_mixed_activation_keep_the_original_causal_history() {
    for laws in [
        "delay M::Call::up ~ discrete { 1 ms: 1 };\n",
        "delay M::Call::up ~ discrete { 1 ms: 1 };\n\
         delay M::Call::down ~ discrete { 2 ms: 1 };\n",
    ] {
        for comparison in [">= rational(1, 3)", "<= rational(1, 3)"] {
            let world = each_cycle_with_laws(
                "on each (q: M::Call) when (q.phase = 1)",
                comparison,
                false,
                laws,
            );
            let proof = each_proof(&world, &ratio(1, 3));
            let mut premature = proof.clone();
            let row = &mut premature["values"][0];
            let bytes = URL_SAFE_NO_PAD
                .decode(row["state"].as_str().unwrap())
                .unwrap();
            let mut key: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(key[3], "waiting");
            key[3] = json!("active");
            row["state"] = json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&key).unwrap()));
            assert!(
                !general_accepted(&world, "Each", &premature),
                "the original first activation cannot be replaced by an active origin"
            );
        }
    }
}

#[trace("FR-203-AC-29", "FR-204-AC-45", "FR-921-AC-33")]
#[test]
fn general_each_limits_stop_at_the_original_paid_source_prefix_without_numeric_evidence() {
    let world = each_cycle(
        "on each (q: M::Call) when (q.phase = 1)",
        ">= rational(1, 3)",
        true,
    );
    let engines = Engines::fsl().unwrap();
    for (setting, expected) in [
        (0, ModelCheckLimit::ExactProbMaxStates),
        (1, ModelCheckLimit::ExactProbMaxTransitions),
        (2, ModelCheckLimit::CertificateMaxWorkingBytes),
        (3, ModelCheckLimit::ExactProbMaxRationalBits),
        (4, ModelCheckLimit::ExactProbMaxClocks),
    ] {
        let mut input = request(&world, "Each");
        match setting {
            0 => input.limits.model.limits.max_states = 1,
            1 => input.limits.model.limits.max_transitions = 1,
            2 => input.limits.document.storage_bytes = 1,
            3 => input.limits.max_rational_bits = 1,
            4 => input.limits.max_clocks = 0,
            _ => unreachable!(),
        }
        let analysis_request = input;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let record = analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
                crate::route::value_limits(),
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0);
        let terminal = record.terminal().unwrap();
        assert!(
            matches!(terminal.value(), TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(expected.setting())),
            "setting {setting}: {record:#?}"
        );
        assert!(terminal.exact_certificate_document().is_none());
    }
}
fn zero_given(activation: &str, predicate: &str) -> World {
    let package = timed_world::document(&["x"], &[("tick", &["phase", "x"])]);
    let claim = |name, comparison| {
        format!(
            "probabilistic {name} using inf on M over (c: M::Call) under every scheduler \
        {activation} {{ long_run_fraction holds({predicate}) weighted by delay {comparison} }}\n"
        )
    };
    let claims = claim("Upper", "<= rational(1, 10)") + &claim("Lower", ">= rational(1, 10)");
    let body = format!(
        "{}\
        pre Tick using v on M::Call::tick {{ true }}\n\
        post Ticked using v on M::Call::tick {{ self.phase = 1 and self.x = 0 ms }}\n\
        delay M::Call::tick ~ discrete {{ 0 ms: 1 }};\n\
        {claims}",
        timed_world::DENSE,
    );
    timed_world::world(&package, PROFILES, &body)
}

#[trace(
    "FR-204-AC-44",
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FR-924-AC-10",
    "FSpec-FR-725-AC-16"
)]
#[test]
fn general_exact_zero_given_source_is_a_lock_without_a_fabricated_idle_escape() {
    let world = zero_given("on origin", "c.x >= 0 ms");
    let proof = general_proof(&world, "Upper", &ratio(0, 1));
    assert_eq!(proof["components"], json!([]));
    assert_eq!(proof["policy"], json!([]));
    general_refutation(&world, "Lower");
    rejects_changed_bound(&world, "Upper", &proof);
}

#[trace(
    "FR-204-AC-44",
    "FR-196-AC-15",
    "FR-196-AC-16",
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15"
)]
#[test]
fn general_each_zero_given_activation_keeps_original_history_and_lock_payoff() {
    let world = zero_given("on each (q: M::Call) when (q.phase = 1)", "c.x >= 0 ms");
    let record = settle(&world, "Upper");
    assert_eq!(proved_value(&record), ratio(0, 1));
    let proof = document(&record);
    assert_eq!(proof["conditional"]["mode"], "optimum");
    assert!(general_accepted(&world, "Upper", &proof));
    assert!(!proof["conditional"]["reset"]["policy"].as_array().unwrap().is_empty(), "the waiting source must properly reach the original activation even when every active payoff is zero");
    let record = settle(&world, "Lower");
    assert!(is_refuted(&record), "{record:#?}");
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .found
        .evidence();
    assert!(witness.instance.is_some());
    assert!(matches!(
        world.checker().replay_witness(
            &witness.item,
            witness,
            &ExactProbLimits::default(),
            fixture_bounds().cancel()
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
    ));
}

/// A single random branch supplies half Active idle1 and half Waiting lock0.
/// Continuing to activate the latter gives1/2; ending that nonactivating
/// attempt gives1. Neither two initial roots nor denominator0 models it.
#[trace(
    "FR-196-AC-15",
    "FR-196-AC-16",
    "FR-204-AC-44",
    "FR-204-AC-46",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15"
)]
#[test]
fn general_each_waiting_lock_can_end_or_continue_before_activation() {
    let world = timed_world::general_waiting_lock_world(">= rational(3,4)", "<= rational(3,4)");
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let initials = timed
        .initial(&exec)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(
        initials.len(),
        1,
        "one canonical initial root, not a distribution over roots"
    );
    let before = timed
        .delay(&initials[0], &ratio(1, 1), &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .unwrap();
    let actions = timed
        .actions(before.discrete(), &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .unwrap();
    assert_eq!(actions.len(), 1);
    assert_eq!(actions[0].draws.len(), 2);
    assert!(
        actions[0]
            .draws
            .iter()
            .all(|draw| draw.probability == ratio(1, 2)),
        "the two alternatives are positive current draws of one original operation"
    );
    for (name, expected) in [("Lower", ratio(1, 2)), ("Upper", ratio(1, 1))] {
        let (proof, root) = general_refutation_with_initial_key(&world, name);
        assert_eq!(proof["conditional"]["mode"], "optimum");
        let root = json!(URL_SAFE_NO_PAD.encode(root.as_bytes()));
        let value = proof["values"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["state"] == root)
            .unwrap();
        assert_eq!(
            value["value"],
            json!({
            "numerator":expected.numerator().fixture_to_string(),
            "denominator":expected.denominator().fixture_to_string()})
        );
        if name == "Upper" {
            assert!(
                proof["conditional"]["reset"]["policy"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|row| row["choice"]["type"] == "reset"),
                "the maximum excludes a genuine nonactivating physical end"
            );
        }
        let mut vacuous = proof;
        vacuous["conditional"] = json!({"mode":"vacuous"});
        vacuous["values"] = json!([]);
        assert!(
            matches!(
                general_check(&world, name, &vacuous),
                Ok(ExactProbabilityCertificateCheck::Rejected(
                    fsl_replay::ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::InequalityFails,
                        ..
                    }
                ))
            ),
            "a legal Waiting end never erases reachable original activation"
        );
    }
}

#[trace(
    "FR-204-AC-44",
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FR-924-AC-10",
    "FSpec-FR-725-AC-16"
)]
#[test]
fn general_zero_time_retry_preserves_its_positive_support_idle_exit() {
    let claim = every_claim("Lower", "c.x >= 0 ms", "", ">= rational(9, 10)");
    let world = retx(
        "",
        true,
        "delay M::Call::send ~ discrete { 0 ms: 1 };\n",
        &claim,
    );
    general_proof(&world, "Lower", &ratio(1, 1));
}

#[trace("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
#[test]
fn general_probability_zero_divergent_retry_is_not_itself_a_source_lock() {
    let claims = every_claim("Upper", "c.x >= 0 ms", "", "<= rational(1, 10)")
        + &every_claim("Lower", "c.x >= 0 ms", "", ">= rational(1, 10)");
    let world = retx(
        " and self.x = 1 ms",
        true,
        "delay M::Call::send ~ discrete { 1 ms: 1 };\n\
        time invariant FinalBound when { self.late } { self.x <= 1 ms }\n",
        &claims,
    );
    let proof = general_proof(&world, "Upper", &ratio(0, 1));
    let (_, initial) = general_refutation_with_initial_key(&world, "Lower");
    assert!(proof["policy"].as_array().unwrap().iter().any(|row| row["state"] == json!(URL_SAFE_NO_PAD.encode(initial.as_bytes()))), "the initial positive-support divergent retry needs proper routing to the finite lock; it is not a physical lock");
}
fn bounded_positive_races(activation: &str, name: &str, comparison: &str) -> World {
    let package = timed_world::document(&["x"], &[("pulse", &["phase"])]);
    let body = format!(
        "{}\
        pre Pulse using v on M::Call::pulse {{ self.x > 0 ms }}\n\
        post Pulsed using v on M::Call::pulse {{ self.phase = 1 }}\n\
        time invariant Bounded when {{ true }} {{ self.x < 1 ms }}\n\
        probabilistic {name} using inf on M over (c: M::Call) under every scheduler \
        {activation} {{ long_run_fraction holds(c.x <= rational(1, 2) ms) weighted by delay {comparison} }}\n",
        timed_world::DENSE,
    );
    timed_world::world(&package, PROFILES, &body)
}

#[trace("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
#[test]
fn general_bounded_positive_races_are_original_global_locks_in_both_directions() {
    let upper = bounded_positive_races("on origin", "Q", "<= rational(1, 10)");
    let proof = general_proof(&upper, "Q", &ratio(0, 1));
    assert_eq!(proof["components"], json!([]));
    rejects_changed_bound(&upper, "Q", &proof);
    let lower = bounded_positive_races("on origin", "Q", ">= rational(1, 10)");
    general_refutation(&lower, "Q");
}

#[trace(
    "FR-196-AC-15",
    "FR-196-AC-16",
    "FR-204-AC-44",
    "FR-204-AC-46",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15"
)]
#[test]
fn general_each_bounded_positive_races_keep_later_activation_and_source_lock_payoff() {
    let activation = "on each (q: M::Call) when (q.phase = 1)";
    let upper = bounded_positive_races(activation, "Each", "<= rational(1, 10)");
    let proof = each_proof(&upper, &ratio(0, 1));
    assert!(proof["conditional"]["post"]["components"]
        .as_array()
        .unwrap()
        .is_empty());
    assert!(!proof["conditional"]["reset"]["policy"]
        .as_array()
        .unwrap()
        .is_empty());
    let mut vacuous = proof.clone();
    vacuous["conditional"] = json!({"mode": "vacuous"});
    vacuous["values"] = json!([]);
    assert!(
        matches!(
            general_check(&upper, "Each", &vacuous),
            Ok(ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::InequalityFails,
                    ..
                }
            ))
        ),
        "original positive-probability activation with a zero post payoff is not vacuous"
    );
    let lower = bounded_positive_races(activation, "Each", ">= rational(1, 10)");
    let record = settle(&lower, "Each");
    assert!(is_refuted(&record), "{record:#?}");
    let evidence = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .found
        .evidence();
    assert!(matches!(
        lower.checker().replay_witness(
            &evidence.item,
            evidence,
            &ExactProbLimits::default(),
            fixture_bounds().cancel()
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
    ));
}

/// Under every scheduler a free identity's window may close unfired (FR-204
/// "Over every scheduler", FR-204-AC-44). The free source draws one proposal
/// per identity and cannot wait past an earlier mandatory one, so a claim
/// whose answer depends on a later identity firing after that window closed
/// stops unavailable: no numerical answer is fabricated.
fn assert_free_race_source_unavailable(world: &World, name: &str) {
    let record = settle(world, name);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(
                IncompleteCause::RouteUnavailableRegionMdp
            ))
        ),
        "{record:#?}"
    );
    assert!(
        record.exact_probabilistic.is_none(),
        "an unavailable route has no exact value"
    );
}

fn forced_loser_source(undefined_wins: bool) -> World {
    forced_loser_source_with_predicate(
        undefined_wins,
        "quotient(2 - c.phase) > 0 and c.y >= 0 ms",
        ">= rational(3, 4)",
    )
}

fn forced_loser_source_with_predicate(
    undefined_wins: bool,
    predicate: &str,
    comparison: &str,
) -> World {
    let package = timed_world::document(
        &["x", "y"],
        &[
            ("a", &["phase", "x"]),
            ("b", &["phase", "x"]),
            ("c", &["x"]),
        ],
    );
    let (a, b) = if undefined_wins { (2, 1) } else { (1, 2) };
    let body = format!(
        "{}\
        function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
        pre A using v on M::Call::a {{ self.phase = 0 and self.x = {a} ms }}\n\
        post AReturned using v on M::Call::a {{ self.phase = 1 and self.x = 0 ms }}\n\
        pre B using v on M::Call::b {{ self.phase = 0 and self.x = {b} ms }}\n\
        post BReturned using v on M::Call::b {{ self.phase = 2 and self.x = 0 ms }}\n\
        pre C using v on M::Call::c {{ self.phase = 1 and self.x = 1 ms }}\n\
        post CReturned using v on M::Call::c {{ self.x = 0 ms }}\n\
        time invariant Boundary when {{ true }} {{ self.x <= 2 ms }}\n\
        {}",
        timed_world::DENSE,
        every_claim("Source", predicate, "", comparison),
    );
    timed_world::world_with_mode(
        &package,
        &format!("{PROFILES}profile d = \"filament.value.integer-division.truncating/v1\";\n"),
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    )
}

/// B's phase2 post is legal in its own later window, but A must fire first
/// and disables B. Actual observations are initial phase0 and phase1 posts;
/// reading quotient at the never-reached phase2 would invent an undefined P.
#[trace("FR-196-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_losing_race_post_does_not_observe_an_undefined_predicate() {
    let world = forced_loser_source(false);
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let first = wait(&timed, &initial(&timed, &mut exec), &ratio(1, 1), &mut exec);
    let steps = timed
        .steps(&first, &mut exec)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    assert!(!steps.is_empty());
    assert!(steps
        .iter()
        .all(|(step, _)| step.operation().contains("Call/a\"")));
    let mut state = take(&timed, &first, "a", &mut exec);
    for _ in 0..3 {
        state = take(
            &timed,
            &wait(&timed, &state, &ratio(1, 1), &mut exec),
            "c",
            &mut exec,
        );
    }
    // `a` fires at 1 ms in the source race. Under every scheduler `a`'s
    // window may also close unfired, and `b` then fires in its own window at
    // 2 ms into phase 2, where the quotient is undefined. The race of this
    // source cannot wait past `a`'s mandatory proposal, so it proves nothing
    // about that behaviour and the claim stops unavailable.
    assert_free_race_source_unavailable(&world, "Source");
}

/// Reversing the two original windows makes B the actual winner. Its P read
/// must still fail and produce the concrete original undefined refutation.
#[trace(
    "FR-202-AC-24",
    "FR-202-AC-26",
    "FR-196-AC-6",
    "FR-196-AC-30",
    "FSpec-FR-725-AC-16",
    "FR-281-AC-6"
)]
#[test]
fn general_actual_race_post_preserves_the_undefined_predicate_refutation() {
    let world = forced_loser_source(true);
    let record = settle(&world, "Source");
    assert!(
        matches!(
            record.terminal().map(|t| t.value()),
            Some(TerminalValue::Refuted)
        ),
        "{:?}",
        record.settlement
    );
    let undefined = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the concrete original refutation")
        .found
        .undefined()
        .expect("an actual undefined predicate");
    assert_eq!(
        undefined.evaluation.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let expected = take(
        &timed,
        &wait(&timed, &initial(&timed, &mut exec), &ratio(1, 1), &mut exec),
        "b",
        &mut exec,
    );
    let point = undefined
        .evaluation
        .site
        .time
        .as_ref()
        .expect("the actual timed failure");
    assert_eq!(point.stamp, ratio(1, 1));
    assert_eq!(
        point.clocks,
        timed
            .places()
            .iter()
            .zip(expected.clocks().values())
            .filter(|(place, _)| {
                timed
                    .live(place, expected.discrete(), &exec)
                    .unwrap_or_else(|error| std::panic::panic_any(error))
            })
            .map(|(_, value)| value.fixture_copy())
            .collect::<Vec<_>>()
    );
    let path = &undefined.path.paths[0];
    let delay = path
        .steps
        .iter()
        .position(|step| step.action.is_none() && fixture_less(&ratio(0, 1), &step.elapsed))
        .expect("the real pure delay remains before the winning operation");
    assert!(path.steps[delay + 1..].iter().any(|step| step
        .action
        .as_ref()
        .is_some_and(|action| action.operation.contains("Call/b\""))));
    let checker = world.checker();
    let limits = ExactProbLimits::default();
    assert!(matches!(
        checker.replay_undefined(
            &undefined.path.item,
            undefined,
            &limits,
            fixture_bounds().cancel()
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
    ));
    for bytes in [0_u64, 64, 1024] {
        let mut low = ExactProbLimits::default();
        low.document.storage_bytes = bytes;
        let replayed = checker.replay_undefined(
            &undefined.path.item,
            undefined,
            &low,
            fixture_bounds().cancel(),
        );
        assert!(
            matches!(replayed, Err(fsl_replay::ProbabilityWitnessError::Stopped(_))),
            "storage {bytes}: the stop is kept: {:?}",
            replayed.as_ref().err()
        );
    }
    for corruption in 0..4 {
        let mut changed = copy_undefined_witness(&system, undefined);
        match corruption {
            0 => changed.path.paths[0].steps[delay].elapsed = ratio(0, 1),
            1 => changed.path.paths[0].steps[delay].choice = fsl_replay::ProductAction::IdleObserve,
            2 => changed.path.paths[0].steps[delay].post_key = changed.path.initial_key.clone(),
            3 => {
                changed.path.paths[0].steps.remove(delay);
            }
            _ => unreachable!(),
        }
        assert!(
            !matches!(
                checker.replay_undefined(
                    &changed.path.item,
                    &changed,
                    &limits,
                    fixture_bounds().cancel()
                ),
                Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
            ),
            "a changed or omitted actual delay cannot reproduce the original failure: {corruption}"
        );
    }
    // Build a concrete physical run through the existing typed key owner.
    // Its losing-world variant is physically possible at B's later window,
    // but has no complete original proposal vector because A must fire first.
    let original_system = &system;
    let physical_candidate = |candidate_world: &World, duration: Rational| {
        let system = candidate_world.system();
        let root = TestRoot::new();
        let mut exec = root.exec();
        let timed = TimedSystem::new(&system, "M", &exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let first = initial(&timed, &mut exec);
        let pre = wait(&timed, &first, &duration, &mut exec);
        let (guarded, post) = timed
            .steps(&pre, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .into_iter()
            .find(|(step, _)| step.operation().contains("Call/b\""))
            .unwrap();
        let action = timed
            .actions(pre.discrete(), &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .unwrap()
            .into_iter()
            .find(|action| action.identity.operation.contains("Call/b\""))
            .unwrap();
        let draw = action
            .draws
            .iter()
            .find(|draw| {
                draw.successors
                    .iter()
                    .any(|(transition, _)| transition == guarded.transition())
            })
            .unwrap()
            .random
            .iter()
            .map(|value| {
                value
                    .checked_copy(fixture_bounds())
                    .unwrap_or_else(|stop| std::panic::panic_any(stop))
            })
            .collect();
        let metadata: Value =
            serde_json::from_slice(undefined.path.initial_key.as_bytes()).unwrap();
        let scale = metadata[4][1][3].as_str().unwrap().parse::<u64>().unwrap();
        let mut identities = Vec::new();
        for slot in 0..timed.places().len() {
            let bytes = timed
                .ordinary_clock_place_identity_bytes_with_budget(
                    slot,
                    IdentityLimits::default(),
                    &exec,
                )
                .unwrap();
            identities.push(serde_json::from_slice::<Value>(&bytes).unwrap());
        }
        let binding = super::copy_object_reference(timed.places()[0].object());
        let binding_json: Value = serde_json::from_str(
            &fsl_eval::simulation::model::reference_canonical_text(&binding).unwrap(),
        )
        .unwrap();
        let key = |state: &TimedState| {
            let discrete = system
                .state_key(state.discrete(), IdentityLimits::default(), &exec)
                .unwrap_or_else(|error| std::panic::panic_any(error))
                .0;
            let clocks = identities
                .iter()
                .zip(state.clocks().values())
                .map(|(identity, value)| {
                    let row = metadata[4][1][4]
                        .as_array()
                        .unwrap()
                        .iter()
                        .find(|row| row[0] == *identity)
                        .unwrap();
                    let cap = row[2].as_str().unwrap().parse::<u64>().unwrap();
                    let scaled = fixture_mul(value, &fixture_rational(scale, 1_i64));
                    assert_eq!(scaled.denominator(), &fixture_integer_value(1));
                    let ticks = scaled
                        .numerator()
                        .fixture_to_string()
                        .parse::<u64>()
                        .unwrap();
                    fsl_replay::RegionClock {
                        identity: identity.clone(),
                        cap,
                        place: if ticks >= cap {
                            fsl_replay::ClockPlace::Saturated
                        } else {
                            fsl_replay::ClockPlace::Integer(ticks)
                        },
                    }
                })
                .collect();
            fsl_replay::RegionKey {
                binding: Some(binding_json.clone()),
                discrete: serde_json::from_slice(&discrete).unwrap(),
                unit: metadata[4][1][2].clone(),
                scale,
                clocks,
                claim_clocks: Vec::new(),
                tail: fsl_replay::DigitalTail::Running,
                monitor: None,
                accumulator: None,
                pending: None,
                corner: None,
            }
            .encode()
            .unwrap()
        };
        let initial_key = key(&first);
        let delay_key = key(&pre);
        let post_key = key(&post);
        let claim = crate::claims::claim_ref(candidate_world.package.checker_record(), "Source");
        let mut candidate = copy_undefined_witness(original_system, undefined);
        candidate.path.item = claim_identity(claim).unwrap();
        candidate.path.binding = Some(binding);
        candidate.path.initial = first.discrete().clone();
        candidate.path.initial_key = initial_key.clone();
        let operation = fsl_replay::ProductAction::Identity(
            fsl_replay::Schedule::of(&system, &action.identity).unwrap(),
        );
        candidate.path.scheduler = vec![
            (
                initial_key,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::UnitDelay,
                ),
            ),
            (
                delay_key.clone(),
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(operation.clone()),
            ),
        ];
        candidate.path.paths = vec![fsl_replay::ProbabilityWitnessPath {
            steps: vec![
                fsl_replay::ProbabilityWitnessStep {
                    choice: fsl_replay::ProductAction::UnitDelay,
                    action: None,
                    transition: None,
                    draw: None,
                    post: pre.discrete().clone(),
                    post_key: delay_key,
                    resolved: None,
                    elapsed: duration.fixture_copy(),
                },
                fsl_replay::ProbabilityWitnessStep {
                    choice: operation,
                    action: Some(action.identity),
                    transition: Some(
                        system
                            .clone_transition_within(
                                guarded.transition(),
                                IdentityLimits::default(),
                                fixture_bounds(),
                                fixture_storage(),
                            )
                            .unwrap_or_else(|error| match error {
                                fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                                    std::panic::panic_any(stop)
                                }
                                other => panic!("fixture transition copies: {other:?}"),
                            }),
                    ),
                    draw: Some(draw),
                    post: post.discrete().clone(),
                    post_key: post_key.clone(),
                    resolved: None,
                    elapsed: ratio(0, 1),
                },
            ],
        }];
        candidate.product_state = post_key;
        candidate.evaluation.site.position = 2;
        candidate.evaluation.site.state_key = system
            .state_key(post.discrete(), IdentityLimits::default(), &exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .1;
        candidate.evaluation.site.time = Some(Box::new(fsl_replay::TimedPoint {
            stamp: duration,
            clocks: timed
                .places()
                .iter()
                .zip(post.clocks().values())
                .filter(|(place, _)| {
                    timed
                        .live(place, post.discrete(), &exec)
                        .unwrap_or_else(|error| std::panic::panic_any(error))
                })
                .map(|(_, value)| value.fixture_copy())
                .collect(),
        }));
        candidate
    };
    let original = physical_candidate(&world, ratio(1, 1));
    let native = fsl_replay::DigitalProductKeyInput::read(&undefined.path.initial_key)
        .expect("this original integer-window path uses the native digital owner");
    let physical: Value = serde_json::from_slice(original.path.initial_key.as_bytes()).unwrap();
    assert_eq!(physical[4][1][0], "region");
    assert_eq!(native.binding.as_ref(), physical.get(1));
    assert_eq!(native.discrete, physical[4][1][1]);
    assert_eq!(native.unit, physical[4][1][2]);
    assert_eq!(native.scale.to_string(), physical[4][1][3]);
    let clocks = physical[4][1][4].as_array().unwrap();
    assert_eq!(native.clocks.len(), clocks.len());
    for clock in native.clocks {
        let row = clocks.iter().find(|row| row[0] == clock.identity).unwrap();
        assert_eq!(row[1], clock.value.to_string());
        assert_eq!(row[2], clock.cap.to_string());
        assert_eq!(row[3], "0", "the same initial point has zero region rank");
    }
    assert!(matches!(
        checker.replay_undefined(
            &original.path.item,
            &original,
            &limits,
            fixture_bounds().cancel()
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
    ));
    let loser = forced_loser_source(false);
    let impossible = physical_candidate(&loser, ratio(2, 1));
    assert!(
        !matches!(
            loser.checker().replay_undefined(
                &impossible.path.item,
                &impossible,
                &limits,
                fixture_bounds().cancel()
            ),
            Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(_))
        ),
        "a physical delay past A's mandatory window does not prove an original B race"
    );
    assert!(record.exact_probabilistic.is_none());
}

/// Every actual observation has x=0; x crosses P during each recurring
/// mandatory wait. Reading those virtual positions would invent positive gain.
#[trace("FR-196-AC-30", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
#[test]
fn general_virtual_wait_clock_changes_do_not_create_predicate_observations() {
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_eval::simulation::model::PredicateReading;

    let world =
        forced_loser_source_with_predicate(false, "c.x >= rational(1, 2) ms", "<= rational(1, 4)");
    let system = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::new(&system, "M", &exec).unwrap_or_else(|error| std::panic::panic_any(error));
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Source");
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("original fraction predicate");
    };
    let binding = world.reference("c");
    let read = |state: &TimedState, ctx: &mut EvalContext<'_>| {
        timed
            .claim_readings(state, &[(predicate, Some(&binding))], ctx)
            .unwrap()
            .pop()
            .unwrap()
            .at(state.clocks(), ctx)
            .expect("fixture clock reading fits")
    };
    let origin = initial(&timed, &mut exec);
    assert!(matches!(read(&origin, &mut exec), PredicateReading::False));
    assert!(matches!(
        read(&wait(&timed, &origin, &ratio(1, 2), &mut exec), &mut exec),
        PredicateReading::True
    ));
    let mut actual = take(
        &timed,
        &wait(&timed, &origin, &ratio(1, 1), &mut exec),
        "a",
        &mut exec,
    );
    for _ in 0..3 {
        assert!(matches!(read(&actual, &mut exec), PredicateReading::False));
        assert!(matches!(
            read(&wait(&timed, &actual, &ratio(1, 2), &mut exec), &mut exec),
            PredicateReading::True
        ));
        actual = take(
            &timed,
            &wait(&timed, &actual, &ratio(1, 1), &mut exec),
            "c",
            &mut exec,
        );
    }
    // The source race cannot wait past `a`'s mandatory proposal at 1 ms, so
    // the later `b` behaviour is missing from it: the claim stops unavailable
    // instead of proving a value from the incomplete source.
    assert_free_race_source_unavailable(&world, "Source");
}
