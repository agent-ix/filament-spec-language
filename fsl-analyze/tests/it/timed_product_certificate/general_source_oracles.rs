// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-source General envelopes, separate from reset reductions.

use super::*;
use filament_semantic_value::fairness::FairnessKind;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelSystem, TimedState, TimedSystem};

fn every_claim(name: &str, predicate: &str, fairness: &str, comparison: &str) -> String {
    format!(
        "probabilistic {name} using inf on M over (c: M::Call) \
         under every scheduler {fairness} on origin {{ \
         long_run_fraction holds({predicate}) weighted by delay {comparison} }}\n"
    )
}

fn persistent_offset() -> World {
    let package = timed_world::document(
        &["x", "y"],
        &[
            ("setup", &["phase", "x"]),
            ("down", &["phase", "y"]),
            ("up", &["phase", "x"]),
        ],
    );
    let claims = every_claim("Lower", "c.phase = 1", "", ">= rational(1, 2)")
        + &every_claim("Upper", "c.phase = 1", "", "<= rational(1, 2)");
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

fn initial(timed: &TimedSystem<'_, '_>) -> TimedState {
    let [initial] = &timed.initial()[..] else {
        panic!("one original initial state");
    };
    assert!(initial.clocks().values().iter().all(Rational::is_zero));
    initial.clone()
}

fn wait(timed: &TimedSystem<'_, '_>, state: &TimedState, duration: &Rational) -> TimedState {
    timed
        .delay(state, duration)
        .expect("the source delay is decided")
        .expect("the source invariants admit this delay")
}

fn take(timed: &TimedSystem<'_, '_>, state: &TimedState, operation: &str) -> TimedState {
    let posts: Vec<_> = timed
        .steps(state)
        .expect("the source operations are decided")
        .into_iter()
        .filter(|(step, _)| step.operation().contains(&format!("Call/{operation}\"")))
        .map(|(_, post)| post)
        .collect();
    assert_eq!(
        posts.len(),
        1,
        "one deterministic {operation} post: {posts:#?}"
    );
    posts
        .into_iter()
        .next()
        .expect("the named original operation is enabled")
}

fn live_clocks(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
) -> Vec<(String, Vec<usize>, Rational)> {
    timed
        .places()
        .iter()
        .zip(state.clocks().values())
        .filter(|(place, _)| timed.live(place, state.discrete()))
        .map(|(place, value)| {
            (
                timed
                    .model()
                    .clock(place.clock())
                    .expect("source clock")
                    .name()
                    .to_owned(),
                place.slots().to_vec(),
                value.clone(),
            )
        })
        .collect()
}

fn assert_same_discrete(system: &ModelSystem<'_>, left: &TimedState, right: &TimedState) {
    let key = |state: &TimedState| {
        system
            .state_key(state.discrete(), IdentityLimits::default())
            .expect("canonical original source state")
            .0
    };
    assert_eq!(key(left), key(right));
}

fn general_proof(world: &World, name: &str, expected: &Rational) -> Value {
    // S1-S3, the initial model and the independent checker subject must all
    // admit before a missing numerical route can be the intended failure.
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("the original timed source admits");
    initial(&timed);
    world.checker();
    let record = settle(world, name);
    assert_eq!(proved_value(&record), *expected);
    let proof = document(&record);
    assert_general_metadata(&proof);
    assert!(
        accepted(world, name, &proof),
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
    assert_eq!(proof["realization"], json!({"kind":"corner-limit/v1"}));
}

fn general_refutation(world: &World, name: &str) -> Value {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("the original timed source admits");
    initial(&timed);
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
        &Cancel::new(),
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
            check(world, name, &proof),
            Ok(ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::ThresholdMissed,
                    ..
                }
            ))
        ),
        "the honest envelope must pass independent reconstruction and numerical checks"
    );
    proof
}

fn numerically_checked(world: &World, name: &str, proof: &Value) -> bool {
    matches!(
        check(world, name, proof),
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
    let timed = TimedSystem::new(&system, "M").expect("the two-clock source admits");
    let origin = initial(&timed);
    assert!(timed.steps(&origin).expect("origin steps").is_empty());
    assert!(timed
        .delay(&origin, &ratio(1, 1))
        .expect("strict setup bound")
        .is_none());
    for (delta, true_duration) in [(ratio(1, 4), ratio(3, 4)), (ratio(3, 4), ratio(1, 4))] {
        let started = take(&timed, &wait(&timed, &origin, &delta), "setup");
        assert_eq!(
            live_clocks(&timed, &started),
            vec![
                ("x".to_owned(), vec![], ratio(0, 1)),
                ("y".to_owned(), vec![], delta.clone()),
            ]
        );
        assert!(timed
            .steps(&started)
            .expect("before true boundary")
            .is_empty());
        let boundary = wait(&timed, &started, &true_duration);
        assert!(timed
            .delay(&boundary, &ratio(1, 10))
            .expect("true invariant")
            .is_none());
        let down = take(&timed, &boundary, "down");
        let boundary = wait(&timed, &down, &delta);
        assert!(timed
            .delay(&boundary, &ratio(1, 10))
            .expect("false invariant")
            .is_none());
        let up = take(&timed, &boundary, "up");
        assert_eq!(live_clocks(&timed, &up), live_clocks(&timed, &started));
        assert_same_discrete(&system, &up, &started);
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

/// This executes the constructor; its 9/2 ms age is live for the false
/// half millisecond, while the observed phase clock survives Grow at 1 ms.
#[trace("FSpec-FR-725-AC-19", "FR-204-AC-50")]
#[test]
fn fresh_grid_source_executes_one_then_half_millisecond_cycle() {
    let world = fresh_grid("4500 us");
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("the collection-clock source admits");
    let origin = initial(&timed);
    assert_eq!(
        live_clocks(&timed, &origin),
        vec![("x".to_owned(), vec![], ratio(0, 1))]
    );
    assert!(timed.steps(&origin).expect("before Grow").is_empty());
    let boundary = wait(&timed, &origin, &ratio(1, 1));
    assert!(timed
        .delay(&boundary, &ratio(1, 10))
        .expect("true invariant")
        .is_none());
    let grown = take(&timed, &boundary, "grow");
    let mut clocks = live_clocks(&timed, &grown);
    clocks.sort();
    assert_eq!(
        clocks,
        vec![
            ("ts.[slot].x".to_owned(), vec![0], ratio(9, 2)),
            ("x".to_owned(), vec![], ratio(1, 1)),
        ]
    );
    assert!(timed.steps(&grown).expect("before Finish").is_empty());
    let boundary = wait(&timed, &grown, &ratio(1, 2));
    assert!(timed
        .delay(&boundary, &ratio(1, 10))
        .expect("false invariant")
        .is_none());
    let finished = take(&timed, &boundary, "finish");
    assert_eq!(live_clocks(&timed, &finished), live_clocks(&timed, &origin));
    assert_same_discrete(&system, &finished, &origin);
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
        assert!(!accepted(&world, name, &altered));
        assert!(
            !accepted(&fresh_grid("4000 us"), name, &proof),
            "Fresh constants are original-source evidence"
        );
    }
}

#[trace("FSpec-FR-725-AC-21", "FR-204-AC-51")]
#[test]
fn fair_limit_source_keeps_b_c_excursions_and_the_strong_b_obligation() {
    let world = fair_limit();
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("Upper")
        .expect("checked claim");
    assert_eq!(claim.fairness.len(), 1);
    assert_eq!(claim.fairness[0].kind(), FairnessKind::Strong);
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("the fair timed source admits");
    let origin = initial(&timed);
    assert!(timed.steps(&origin).expect("before A/B").is_empty());
    let boundary = wait(&timed, &origin, &ratio(1, 1));
    assert_eq!(timed.steps(&boundary).expect("A and B").len(), 2);
    assert!(timed
        .delay(&boundary, &ratio(1, 10))
        .expect("true invariant")
        .is_none());
    let a = take(&timed, &boundary, "a");
    assert_same_discrete(&system, &a, &origin);
    assert_eq!(live_clocks(&timed, &a), live_clocks(&timed, &origin));
    let b = take(&timed, &boundary, "b");
    assert!(timed.steps(&b).expect("before C").is_empty());
    let boundary = wait(&timed, &b, &ratio(1, 1));
    assert_eq!(timed.steps(&boundary).expect("only C").len(), 1);
    assert!(timed
        .delay(&boundary, &ratio(1, 10))
        .expect("false invariant")
        .is_none());
    let c = take(&timed, &boundary, "c");
    assert_same_discrete(&system, &c, &origin);
    assert_eq!(live_clocks(&timed, &c), live_clocks(&timed, &origin));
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
