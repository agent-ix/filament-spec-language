// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-021 AQ-1 to AQ-7 (FR-153, FR-161's `each` loop): liveness under
//! symmetry, decided on the annotated quotient, end to end through
//! `check_model`, over ADR-021 §7.1's subject (`crate::reduction_world`,
//! three `Counter` objects whose `bump` advances `v` modulo 3) and
//! FR-153-AC-3's `Toggle` subject (`crate::toggle_world`).
//!
//! The cycle groups, witness sets and the strong refinement are asserted
//! on the quotients themselves by `model_check::quotient`'s unit tests;
//! here the verdicts, product counts, concretised loops and limits are.
//! Every counterexample is read back by re-executing its steps through
//! `ModelSystem`.
//!
//! FR-153-AC-4's unreduced comparison reads the unreduced engine's verdict:
//! a refutation is `Violated` both ways, and a proof is the unreduced
//! run's finding of no fair accepting cycle over the whole product, which
//! it returns as `Holds` with FR-339's component certificate. Strong
//! constraints are
//! decided unreduced by EN-1's SCC refinement. Every concretised lasso also
//! replays through FR-128.

use filament_exact::LimitKind;
use filament_exact::ScalarLimits;
use fsl_analyze::model_check::ModelCheckRefusal;
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::{Permutation, SymmetryClass, SymmetryGroup, TransitionSystem};
use fsl_replay::{
    AppliedReduction, IncompleteCause, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome,
    ModelStep, ModelTraceObservation, ModelTraceSettlement, ModelTraceValue, ProofCertificate,
    ReachedLimit, ReductionCause, ResultLabel, SettlementBasis, TemporalCounterexample,
    TerminalValue,
};
use fsl_route::reductions::{Reductions, SymmetryDeclaration};
use ix_trace_rs::trace;

use crate::counter::UNLIMITED;
use crate::flag_world::{Subject, World as Flags, KEYS as FLAGS};
use crate::reduction::CYCLE;
use crate::reduction_world::{
    atom, counter, counters, start, value, values, Clause, Shape, World, INFINITE,
};

const KEYS: [&str; 3] = ["a", "b", "c"];

/// §7.1's annotated subject, all versions 0, with one clause `formula`.
fn configs(formula: &str) -> World {
    World::new(
        Shape {
            symmetric: true,
            max: 2,
            link: false,
        },
        CYCLE,
        &[Clause {
            profile: INFINITE,
            formula,
        }],
        &[start([0, 0, 0])],
        &KEYS,
    )
}

fn keys(keys: &[&str]) -> Vec<String> {
    keys.iter().map(|key| (*key).to_owned()).collect()
}

/// The full class `[a, b, c]` of `counters`.
fn symmetric() -> Reductions {
    Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: counters(),
            classes: vec![keys(&KEYS)],
        }],
        ..Reductions::default()
    }
}

type Outcome = Result<ModelCheckOutcome, ModelCheckRefusal>;

fn same_success(left: Option<&ModelCheckOutcome>, right: Option<&ModelCheckOutcome>) -> bool {
    match (left, right) {
        (
            Some(ModelCheckOutcome::Holds {
                certificate: lc,
                stats: ls,
            }),
            Some(ModelCheckOutcome::Holds {
                certificate: rc,
                stats: rs,
            }),
        ) => lc == rc && ls == rs,
        (
            Some(ModelCheckOutcome::HoldsReduced {
                reductions: lr,
                stats: ls,
            }),
            Some(ModelCheckOutcome::HoldsReduced {
                reductions: rr,
                stats: rs,
            }),
        ) => lr == rr && ls == rs,
        (
            Some(ModelCheckOutcome::Violated {
                counterexample: lc,
                stats: ls,
            }),
            Some(ModelCheckOutcome::Violated {
                counterexample: rc,
                stats: rs,
            }),
        ) => lc == rc && ls == rs,
        (
            Some(ModelCheckOutcome::Reduction {
                cause: lc,
                stats: ls,
            }),
            Some(ModelCheckOutcome::Reduction {
                cause: rc,
                stats: rs,
            }),
        ) => lc == rc && ls == rs,
        _ => false,
    }
}

/// The run of `world`'s clause, its one atom read by `test`.
fn run(world: &World, test: fn(i64) -> Option<bool>, reductions: Reductions) -> Outcome {
    world.run(
        Some(0),
        vec![atom(test)],
        reductions,
        None,
        ModelCheckLimits::default(),
    )
}

fn violation(outcome: &Outcome) -> &TemporalCounterexample {
    match outcome {
        Ok(ModelCheckOutcome::Violated { counterexample, .. }) => counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}

/// The states of a lasso's loop, the entry first and last.
fn looped<'s>(
    counterexample: &TemporalCounterexample,
    states: &'s [ModelSimState],
) -> &'s [ModelSimState] {
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    &states[lasso.entry..]
}

/// The key each step of a counter loop moves.
fn moved(states: &[ModelSimState]) -> Vec<&'static str> {
    states
        .windows(2)
        .map(|pair| {
            KEYS.into_iter()
                .find(|key| value(&pair[0], key) != value(&pair[1], key))
                .expect("a step changes its receiver")
        })
        .collect()
}

/// The three-counter symmetry class used by the `each`-fairness quotient.
fn counter_group() -> SymmetryGroup {
    SymmetryGroup {
        classes: vec![SymmetryClass {
            population: counters(),
            keys: KEYS.iter().map(|key| (*key).to_owned()).collect(),
        }],
    }
}

/// A subject with the each-fairness clause used by the quotient integration
/// cases and the supplied initial counter states.
fn canonical_each_world(starts: &[[i64; 3]]) -> World {
    let starts: Vec<_> = starts.iter().copied().map(start).collect();
    World::new(
        Shape {
            symmetric: true,
            max: 2,
            link: false,
        },
        CYCLE,
        &[Clause {
            profile: INFINITE,
            formula: PROOF,
        }],
        &starts,
        &KEYS,
    )
}

fn canonical_each_proof(starts: &[[i64; 3]], reductions: Reductions) -> u64 {
    let world = canonical_each_world(starts);
    match run(&world, |v| Some(v == 2), reductions) {
        Ok(
            ModelCheckOutcome::HoldsReduced { stats, .. } | ModelCheckOutcome::Holds { stats, .. },
        ) => stats.product_states,
        other => panic!("expected an each-fairness symmetry quotient proof: {other:?}"),
    }
}

/// FR-152-AC-2 / FR-623-AC-1: running the real analyze quotient for the
/// each-fairness clause gives the same explored quotient for every key
/// permutation of the initial state.
#[trace("TC-569", "FR-152-AC-2")]
#[test]
fn canonicalise_is_permutation_invariant_on_each_fairness_quotient() {
    let all_starts = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let world = canonical_each_world(&all_starts);
    let system = world.system();
    let group = counter_group();
    let shuffles = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    for state in crate::reduction_proptest::reachable_states(&system, usize::MAX) {
        let canonical = system
            .canonicalise(&state, &group)
            .expect("state canonicalises")
            .0;
        let canonical_key = system
            .state_key(
                &canonical,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .expect("canonical key")
            .0;
        for shuffle in shuffles {
            let permuted = system
                .permute(
                    &state,
                    &Permutation::of(
                        &counters(),
                        KEYS.iter()
                            .zip(shuffle)
                            .map(|(from, to)| ((*from).to_owned(), KEYS[to].to_owned())),
                    ),
                )
                .expect("permutation applies");
            let canonical_permuted = system
                .canonicalise(&permuted, &group)
                .expect("permuted state canonicalises")
                .0;
            assert_eq!(
                system
                    .state_key(
                        &canonical_permuted,
                        filament_semantic_value::identity_limits::IdentityLimits::default()
                    )
                    .expect("permuted canonical key")
                    .0,
                canonical_key,
            );
        }
    }
    let reduced = canonical_each_proof(&all_starts, symmetric());
    let unreduced = canonical_each_proof(&all_starts, Reductions::default());
    assert!(
        reduced < unreduced,
        "quotient {reduced} should be smaller than {unreduced}"
    );
}

/// FR-152-AC-4 / FR-623-AC-1: canonicalizing an initial state twice gives the
/// same actual analyze quotient under the each-fairness clause.
#[trace("TC-569", "FR-152-AC-4")]
#[test]
fn canonicalise_is_idempotent_on_each_fairness_quotient() {
    let all_starts = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let world = canonical_each_world(&all_starts);
    let system = world.system();
    let group = counter_group();
    for state in crate::reduction_proptest::reachable_states(&system, usize::MAX) {
        let once = system
            .canonicalise(&state, &group)
            .expect("canonicalises")
            .0;
        let twice = system
            .canonicalise(&once, &group)
            .expect("canonicalises twice")
            .0;
        assert_eq!(
            system
                .state_key(
                    &once,
                    filament_semantic_value::identity_limits::IdentityLimits::default()
                )
                .expect("canonical key")
                .0,
            system
                .state_key(
                    &twice,
                    filament_semantic_value::identity_limits::IdentityLimits::default()
                )
                .expect("twice canonical key")
                .0,
        );
    }
    let state = system
        .try_initial()
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("initial state");
    let once = system
        .canonicalise(&state, &group)
        .expect("canonicalises")
        .0;
    let twice = system
        .canonicalise(&once, &group)
        .expect("canonicalises twice")
        .0;
    let values = |state: &ModelSimState| [value(state, "a"), value(state, "b"), value(state, "c")];
    assert_eq!(values(&once), values(&twice));
    let once_values = values(&once);
    let twice_values = values(&twice);
    let permutations = |values: [i64; 3]| {
        [
            [values[0], values[1], values[2]],
            [values[0], values[2], values[1]],
            [values[1], values[0], values[2]],
            [values[1], values[2], values[0]],
            [values[2], values[0], values[1]],
            [values[2], values[1], values[0]],
        ]
    };
    assert_eq!(
        canonical_each_proof(&permutations(once_values), symmetric()),
        canonical_each_proof(&permutations(twice_values), symmetric()),
    );
}

const PROOF: &str = "fair weak each M::Counter::bump; always eventually holds(x.v = 2)";
const REFUTATION: &str = "fair weak each M::Counter::bump; eventually always holds(x.v != 2)";

/// FR-153-AC-1: `always eventually holds(c.versionNumber = 2)` under `fair
/// weak each attemptUpdate`, reduced by `[[a, b, c]]`, runs one instance
/// (`c = a`, orbit `[a, b, c]`, stabiliser `[b, c]`) and finds no fair
/// accepting component on the annotated quotient: `HoldsReduced` over 30
/// product states. Repeating the run gives the equal outcome. Unreduced, the
/// engine explores all 135 product states of the three instances and finds
/// no fair accepting cycle either.
#[trace("TC-570", "FR-153-AC-1")]
#[test]
fn an_each_proof_on_the_annotated_quotient_holds_over_thirty_product_states() {
    let world = configs(PROOF);
    let outcome = run(&world, |v| Some(v == 2), symmetric());
    let Ok(ModelCheckOutcome::HoldsReduced { reductions, stats }) = &outcome else {
        panic!("expected a reduced proof, got {outcome:?}");
    };
    assert_eq!(stats.product_states, 30);
    let [AppliedReduction::Symmetry {
        orbit, stabiliser, ..
    }] = reductions.as_slice()
    else {
        panic!("one symmetry record: {reductions:?}");
    };
    assert_eq!(*orbit, keys(&KEYS));
    assert_eq!(stabiliser.len(), 1);
    assert_eq!(stabiliser[0].keys, keys(&["b", "c"]));
    assert!(same_success(
        outcome.as_ref().ok(),
        run(&world, |v| Some(v == 2), symmetric()).as_ref().ok()
    ));
    match run(&world, |v| Some(v == 2), Reductions::default()) {
        Ok(ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(_),
            stats,
        }) => assert_eq!(stats.product_states, 135),
        other => panic!("expected the unreduced run to find no fair cycle: {other:?}"),
    }
}

/// FR-153-AC-2, with FR-161's `each` loop (ADR-021 AQ-7): `eventually
/// always holds(c.versionNumber != 2)` under `fair weak each attemptUpdate`
/// is refuted on the annotated quotient, bound to `c = a`. The concretised
/// lasso has an empty stem and a loop from `(0,0,0)` back to `(0,0,0)` that
/// updates `a`, `b` and `c` and passes `a = 2`; it is a path of the
/// subject, and repeating the run gives the equal counterexample. FR-128
/// replays it, re-checking the `each` constraint over the loop, and
/// settles `reproduced-with-evaluated-witness` (FR-161-AC-3). The
/// unreduced run refutes the item too.
#[trace("TC-570", "FR-153-AC-2", "TC-586", "FR-161-AC-3")]
#[test]
fn an_each_refutation_concretises_to_a_loop_through_every_receiver() {
    let world = configs(REFUTATION);
    let outcome = run(&world, |v| Some(v != 2), symmetric());
    let counterexample = violation(&outcome);
    assert_eq!(
        counterexample
            .over_binding
            .as_ref()
            .map(|binding| binding.key.as_str()),
        Some("a")
    );
    assert_eq!(
        counterexample.lasso.as_ref().map(|lasso| lasso.entry),
        Some(0)
    );
    let states = world.positions(counterexample);
    let cycle = looped(counterexample, &states);
    assert_eq!(values(&cycle[0]), (0, 0, 0));
    assert_eq!(values(&cycle[cycle.len() - 1]), (0, 0, 0));
    let receivers = moved(cycle);
    for key in KEYS {
        assert!(
            receivers.contains(&key),
            "{key} is updated in {receivers:?}"
        );
    }
    assert!(cycle.iter().any(|state| value(state, "a") == 2));
    assert!(same_success(
        outcome.as_ref().ok(),
        run(&world, |v| Some(v != 2), symmetric()).as_ref().ok()
    ));
    // FR-161-AC-3: the concretised loop replays, its `each` identities
    // re-checked against the loop, and reproduces the violation.
    assert!(reproduced(&world.replay_clause(0, counterexample.clone())));
    violation(&run(&world, |v| Some(v != 2), Reductions::default()));
}

/// The full class `[a, b]` of `subject`'s population.
fn flagged(subject: Subject) -> Reductions {
    Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: subject.population(),
            classes: vec![keys(&FLAGS)],
        }],
        ..Reductions::default()
    }
}

/// The settlement replay gives a refutation's counterexample.
fn reproduced(settlement: &ModelTraceSettlement) -> bool {
    matches!(
        settlement.observation(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            ..
        }
    )
}

/// AC-3's claim over the bound watcher, matching the independent all-flags oracle.
const EVENTUALLY_FIRED: &str = "eventually holds(forall(t in M::toggles: t.fired))";
const ALL_HOLDERS: &str = "eventually holds(forall(h in M::holders: h.tok))";

const WEAK: &str = "fair weak each M::Toggle::flip; fair weak each M::Toggle::fire;";
const STRONG: &str = "fair weak each M::Toggle::flip; fair strong each M::Toggle::fire;";

/// FR-153-AC-3: over the `Toggle` subject under its full group, `fair weak
/// each flip` and `fair weak each fire` refute the claim with a loop that
/// flips `a` and `b` and never fires; each `fire` identity is disabled
/// somewhere in it, so weak `each` is met. Under `fair weak each flip` and
/// `fair strong each fire` the claim holds on the annotated quotient: the
/// component of that loop enables both `fire` identities and takes
/// neither, and its refinement leaves no fair accepting cycle (asserted on
/// the quotient by `quotient`'s unit test). The weak run is refuted
/// unreduced too.
#[trace("TC-571", "FR-153-AC-3")]
#[test]
fn strong_each_holds_where_weak_each_admits_a_loop_that_never_fires() {
    let toggle = Subject::Toggle;
    let flag = |state: &ModelSimState, key: &str, field: &str| toggle.flag(state, key, field);
    let weak = Flags::new(toggle, WEAK, EVENTUALLY_FIRED);
    let outcome = weak.run(flagged(toggle));
    let counterexample = violation(&outcome);
    let states = weak.positions(counterexample);
    let cycle = looped(counterexample, &states);
    assert!(cycle.len() > 1, "a loop with steps");
    for toggle in FLAGS {
        assert!(
            cycle.iter().all(|state| !flag(state, toggle, "fired")),
            "{toggle} never fires"
        );
        assert!(
            cycle
                .windows(2)
                .any(|pair| flag(&pair[0], toggle, "on") != flag(&pair[1], toggle, "on")),
            "{toggle} is flipped"
        );
        assert!(
            cycle.iter().any(|state| !flag(state, toggle, "on")),
            "fire({toggle}) is disabled in the loop"
        );
    }
    assert!(reproduced(&weak.replay(counterexample.clone())));
    violation(&weak.run(Reductions::default()));
    let strong = Flags::new(toggle, STRONG, EVENTUALLY_FIRED);
    let outcome = strong.run(flagged(toggle));
    assert!(
        matches!(outcome, Ok(ModelCheckOutcome::HoldsReduced { .. })),
        "{outcome:?}"
    );
    assert!(same_success(
        outcome.as_ref().ok(),
        strong.run(flagged(toggle)).as_ref().ok()
    ));
}

/// The unreduced run finds no fair accepting cycle in the whole product:
/// the verdict a reduced `HoldsReduced` agrees with (FR-153-AC-4).
fn no_fair_cycle(outcome: &Outcome) -> bool {
    matches!(
        outcome,
        Ok(ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(_),
            ..
        })
    )
}

/// FR-153-AC-4: each of AC-1 to AC-3's runs under symmetry gives the
/// verdict of the unreduced run of the same claim, and repeating it gives
/// the equal outcome. AC-1's proof and AC-3's strong proof find no fair
/// accepting cycle unreduced (EN-1 now refines strong `each` itself), AC-2's
/// and AC-3's weak refutations are `Violated` both ways.
#[trace("TC-571", "FR-153-AC-4")]
#[test]
fn every_reduced_verdict_agrees_with_the_unreduced_run() {
    let proof = configs(PROOF);
    let reduced = run(&proof, |v| Some(v == 2), symmetric());
    assert!(
        matches!(reduced, Ok(ModelCheckOutcome::HoldsReduced { .. })),
        "{reduced:?}"
    );
    assert!(same_success(
        reduced.as_ref().ok(),
        run(&proof, |v| Some(v == 2), symmetric()).as_ref().ok()
    ));
    let unreduced = run(&proof, |v| Some(v == 2), Reductions::default());
    assert!(no_fair_cycle(&unreduced), "{unreduced:?}");

    let refutation = configs(REFUTATION);
    let reduced = run(&refutation, |v| Some(v != 2), symmetric());
    violation(&reduced);
    assert!(same_success(
        reduced.as_ref().ok(),
        run(&refutation, |v| Some(v != 2), symmetric())
            .as_ref()
            .ok()
    ));
    violation(&run(&refutation, |v| Some(v != 2), Reductions::default()));

    let toggle = Subject::Toggle;
    let weak = Flags::new(toggle, WEAK, EVENTUALLY_FIRED);
    let reduced = weak.run(flagged(toggle));
    violation(&reduced);
    assert!(same_success(
        reduced.as_ref().ok(),
        weak.run(flagged(toggle)).as_ref().ok()
    ));
    violation(&weak.run(Reductions::default()));

    let strong = Flags::new(toggle, STRONG, EVENTUALLY_FIRED);
    let reduced = strong.run(flagged(toggle));
    assert!(
        matches!(reduced, Ok(ModelCheckOutcome::HoldsReduced { .. })),
        "{reduced:?}"
    );
    assert!(same_success(
        reduced.as_ref().ok(),
        strong.run(flagged(toggle)).as_ref().ok()
    ));
    let unreduced = strong.run(Reductions::default());
    assert!(no_fair_cycle(&unreduced), "{unreduced:?}");
}

/// FR-153 "ExplorationLimits": with the run's meter large enough for every expansion
/// but below the cost of AC-2's cycle groups and orbit closures, the run
/// explores the whole quotient product (18 states) and then stops
/// `Stopped(ResourceExhausted, …)` naming the evaluation meter (the meter
/// clause of FR-153-AC-4).
#[trace("TC-571", "FR-153-AC-4")]
#[test]
fn the_annotated_quotient_charges_the_run_meter() {
    let mut world = configs(REFUTATION);
    world.extra.meter = ScalarLimits {
        work_units: 100,
        ..UNLIMITED
    };
    match run(&world, |v| Some(v != 2), symmetric()) {
        Ok(ModelCheckOutcome::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            limit:
                Some(ReachedLimit {
                    limit:
                        ModelCheckLimit::EvaluationMeter {
                            counter: filament_exact::LimitKind::WorkUnits,
                        },
                    value: 100,
                }),
            stats,
        }) => assert_eq!(stats.product_states, 18),
        other => panic!("expected the meter to stop the run: {other:?}"),
    }
}

/// FR-161 "Length and limits": a `max_transitions` that admits the reduced
/// product's edges but not the concretised loop stops the run naming it.
#[trace("TC-586")]
#[test]
fn concretising_the_loop_counts_against_max_transitions() {
    let world = configs(REFUTATION);
    let explored = match run(&world, |v| Some(v != 2), symmetric()) {
        Ok(outcome) => outcome.stats().product_edges,
        Err(refusal) => panic!("the run refutes: {refusal}"),
    };
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_transitions = usize::try_from(explored).expect("small") + 1;
    match world.run(
        Some(0),
        vec![atom(|v| Some(v != 2))],
        symmetric(),
        None,
        limits,
    ) {
        Ok(ModelCheckOutcome::Stopped {
            limit:
                Some(ReachedLimit {
                    limit: ModelCheckLimit::MaxTransitions,
                    ..
                }),
            ..
        }) => {}
        other => panic!("expected max_transitions to stop the run: {other:?}"),
    }
}

/// FR-161 "Length and limits" (SR-12211 FND-007): every binding's
/// concretisation draws on the one `max_transitions` budget the products'
/// exploration also spends. Over four counters in the classes `[a, b]` and
/// `[c, d]`, AC-2's refutation runs two bindings, `a` (stabiliser `[c, d]`)
/// and `c` (stabiliser `[a, b]`), each concretising a lasso in its second
/// phase, each at least as long as the shortest, which the run returns. A
/// budget that leaves less than twice that length after exploration
/// stops the run naming `max_transitions`: a per-binding copy of the
/// budget would let both lassos through. A budget of exactly twice that
/// length refutes, so no step is charged twice.
#[trace("FR-161-AC-5")]
#[test]
fn every_binding_concretises_within_the_one_max_transitions_budget() {
    const FOUR: [&str; 4] = ["a", "b", "c", "d"];
    let world = World::new(
        Shape {
            symmetric: true,
            max: 2,
            link: false,
        },
        CYCLE,
        &[Clause {
            profile: INFINITE,
            formula: REFUTATION,
        }],
        &[FOUR.into_iter().map(|key| (key, counter(0))).collect()],
        &FOUR,
    );
    let pairs = Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: counters(),
            classes: vec![keys(&["a", "b"]), keys(&["c", "d"])],
        }],
        ..Reductions::default()
    };
    let run_with = |max_transitions: usize| {
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_transitions = max_transitions;
        world.run(
            Some(0),
            vec![atom(|v| Some(v != 2))],
            pairs.clone(),
            None,
            limits,
        )
    };
    let (explored, steps) = match run_with(usize::MAX) {
        Ok(ModelCheckOutcome::Violated {
            counterexample,
            stats,
        }) => (
            usize::try_from(stats.product_edges).expect("small"),
            counterexample.len(),
        ),
        other => panic!("the reduced run refutes: {other:?}"),
    };
    let max_transitions = explored + 2 * steps - 1;
    match run_with(max_transitions) {
        Ok(ModelCheckOutcome::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            limit:
                Some(ReachedLimit {
                    limit: ModelCheckLimit::MaxTransitions,
                    value,
                }),
            ..
        }) => assert_eq!(value, u64::try_from(max_transitions).expect("small")),
        other => panic!("expected max_transitions to stop the run: {other:?}"),
    }
    match run_with(explored + 2 * steps) {
        Ok(ModelCheckOutcome::Violated { counterexample, .. }) => {
            assert_eq!(counterexample.len(), steps);
        }
        other => panic!("exactly the two lassos' steps refute: {other:?}"),
    }
}

/// FR-126-AC-28: a later binding's ordinary run limit preserves an already
/// found reduced liveness refutation. The first quotient binding refutes;
/// `max_states` then stops the second binding before the full reduced run is
/// explored.
#[trace("FR-126-AC-28")]
#[test]
fn a_liveness_run_limit_preserves_a_reduced_refutation() {
    const FOUR: [&str; 4] = ["a", "b", "c", "d"];
    let world = World::new(
        Shape {
            symmetric: true,
            max: 2,
            link: false,
        },
        CYCLE,
        &[Clause {
            profile: INFINITE,
            formula: REFUTATION,
        }],
        &[FOUR.into_iter().map(|key| (key, counter(0))).collect()],
        &FOUR,
    );
    let pairs = Reductions {
        symmetry: vec![SymmetryDeclaration {
            population: counters(),
            classes: vec![keys(&["a", "b"]), keys(&["c", "d"])],
        }],
        ..Reductions::default()
    };
    let run_with = |max_states: usize| {
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = max_states;
        world.run(
            Some(0),
            vec![atom(|v| Some(v != 2))],
            pairs.clone(),
            None,
            limits,
        )
    };
    let total_states = match run_with(usize::MAX) {
        Ok(ModelCheckOutcome::Violated { stats, .. }) => {
            usize::try_from(stats.product_states).expect("small")
        }
        other => panic!("the reduced run refutes: {other:?}"),
    };
    let max_states = total_states.checked_sub(1).expect("both bindings explore");
    match run_with(max_states) {
        Ok(ModelCheckOutcome::Violated {
            counterexample,
            stats,
        }) => {
            assert_eq!(
                counterexample
                    .over_binding
                    .as_ref()
                    .map(|binding| binding.key.as_str()),
                Some("a")
            );
            assert_eq!(
                stats.product_states,
                u64::try_from(max_states).expect("small")
            );
        }
        other => panic!("a later run limit preserves the first refutation: {other:?}"),
    }
}

/// SR-12211 FND-001: bound over the toggles themselves, the one orbit
/// `[a, b]` runs under a trivial stabiliser. Strong `each` fire is still
/// decided on the annotated quotient, not as weak: the claim holds, as it
/// does under the full group.
#[trace("TC-571")]
#[test]
fn strong_each_under_a_trivial_stabiliser_is_decided_on_the_quotient() {
    let toggle = Subject::Toggle;
    let strong = Flags::over(toggle, "x: M::Toggle", STRONG, EVENTUALLY_FIRED);
    let outcome = strong.run(flagged(toggle));
    let Ok(ModelCheckOutcome::HoldsReduced { reductions, .. }) = &outcome else {
        panic!("expected a reduced proof, got {outcome:?}");
    };
    let [AppliedReduction::Symmetry {
        orbit, stabiliser, ..
    }] = reductions.as_slice()
    else {
        panic!("one symmetry record: {reductions:?}");
    };
    assert_eq!(*orbit, keys(&FLAGS));
    assert!(stabiliser.is_empty(), "the stabiliser of a is trivial");
    // Under weak `each` fire the flip-only loop is a fair refutation.
    let weak = Flags::over(toggle, "x: M::Toggle", WEAK, EVENTUALLY_FIRED);
    violation(&weak.run(flagged(toggle)));
}

/// FR-161-AC-1: ADR-021 §7.1 under `fair weak whole attemptUpdate`,
/// instance `c = a`: the canonical loop over the reduced graph is CX-5's
/// greedy walk `(0,0,0) -upd(b)-> (0,0,1) -upd(c)-> (0,0,2) -upd(c)->
/// (0,0,0)`, which concretises to `upd(b)` three times through `(0,1,0)`,
/// `(0,2,0)` and `(0,0,0)`, closing after one pass, and replays to
/// `reproduced-with-evaluated-witness`.
#[trace("TC-585", "FR-161-AC-1")]
#[test]
fn a_whole_loop_under_symmetry_concretises_in_one_pass() {
    let world = configs("fair weak whole M::Counter::bump; always eventually holds(x.v = 2)");
    let outcome = run(&world, |v| Some(v == 2), symmetric());
    let counterexample = violation(&outcome);
    assert_eq!(
        counterexample.lasso.as_ref().map(|lasso| lasso.entry),
        Some(0)
    );
    let states = world.positions(counterexample);
    let visited: Vec<(i64, i64, i64)> = states.iter().map(values).collect();
    assert_eq!(visited, [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 0)]);
    assert_eq!(moved(&states), ["b", "b", "b"]);
    assert!(reproduced(&world.replay_clause(0, counterexample.clone())));
}

/// FR-161-AC-2: over the `Token` subject (`a.tok` false, `b.tok` true,
/// full group), `eventually holds(forall x in holders: x.tok)` with no
/// fairness: the quotient is one state with a `pass(b)` self-loop whose `π`
/// is `(a b)`, so the concretised lasso has an empty stem and the loop
/// `pass(b)`, `pass(a)`: two passes of the quotient loop. It replays. The
/// AC's one initial state is not closed under `(a b)` (SYM-4 would settle
/// `SymmetryBroken`), so the subject also lists its image, which coalesces
/// into the same canonical state; the lasso starts from the AC's state.
#[trace("TC-585", "FR-161-AC-2")]
#[test]
fn a_loop_that_needs_two_passes_closes_at_the_concrete_entry() {
    let token = Subject::Token;
    let world = Flags::new(token, "", ALL_HOLDERS);
    let outcome = world.run(flagged(token));
    let counterexample = violation(&outcome);
    let Ok(ModelCheckOutcome::Violated { stats, .. }) = &outcome else {
        unreachable!("a violation");
    };
    assert_eq!(stats.product_states, 1, "one quotient state");
    assert_eq!(
        counterexample.lasso.as_ref().map(|lasso| lasso.entry),
        Some(0)
    );
    assert_eq!(counterexample.initial_state, 0, "b holds the token");
    let states = world.positions(counterexample);
    let holder = |state: &ModelSimState| {
        FLAGS
            .into_iter()
            .find(|key| token.flag(state, key, "tok"))
            .expect("one holder has the token")
    };
    let holders: Vec<&str> = states.iter().map(holder).collect();
    assert_eq!(holders, ["b", "a", "b"], "pass(b), then pass(a)");
    assert!(reproduced(&world.replay(counterexample.clone())));
}

/// FR-161-AC-5: the real quotient paths charge two work units per concrete
/// step and two transition units per lifted edge. The zero-lift run gives
/// the independent work baseline; the successful bound must exceed it by
/// exactly the amount the criterion names.
#[trace("TC-586", "FR-161-AC-5")]
#[test]
fn concretisation_charges_exact_transition_and_work_budgets() {
    fn meter(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            work_units,
            ..crate::counter::UNLIMITED
        }
    }

    fn with_budgets(
        world: &Flags,
        max_transitions: usize,
        work_units: u64,
    ) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_transitions = max_transitions;
        world.run_with_limits(flagged(Subject::Token), limits, meter(work_units))
    }

    fn minimum_work(
        world: &Flags,
        max_transitions: usize,
        accepts: impl Fn(&ModelCheckOutcome) -> bool,
    ) -> u64 {
        (0..=4096)
            .find(|work| {
                with_budgets(world, max_transitions, *work).is_ok_and(|outcome| accepts(&outcome))
            })
            .expect("the bounded run reaches the requested terminal")
    }

    // FR-161-AC-1: the concrete walk for the symmetric Counter loop is
    // three transitions and six work units, independent of quotient work.
    let counter_world =
        configs("fair weak whole M::Counter::bump; always eventually holds(x.v = 2)");
    let counter_outcome = counter_world
        .run_with_meter(
            Some(0),
            vec![atom(|v| Some(v == 2))],
            symmetric(),
            None,
            ModelCheckLimits::default(),
            meter(u64::MAX),
        )
        .expect("the reduced each loop concretises");
    let ModelCheckOutcome::Violated { .. } = &counter_outcome else {
        panic!("the reduced each loop refutes: {counter_outcome:?}");
    };
    let counter_result = Ok(counter_outcome);
    let counterexample = violation(&counter_result);
    assert_eq!(counterexample.len(), 3);
    assert_eq!(
        moved(&counter_world.positions(counterexample)),
        ["b", "b", "b"]
    );
    let world = Flags::new(Subject::Token, "", ALL_HOLDERS);
    let unrestricted = world.run(flagged(Subject::Token));
    let counterexample_len = violation(&unrestricted).len();
    let unrestricted = unrestricted.expect("the reduced run checks");
    assert_eq!(counterexample_len, 2);
    let ModelCheckOutcome::Violated { stats, .. } = &unrestricted else {
        panic!("the reduced token run refutes: {unrestricted:?}");
    };
    let explored = usize::try_from(stats.product_edges).expect("small");
    let full_transition_budget = explored + 2;

    let completion_work = minimum_work(&world, full_transition_budget, |outcome| {
        matches!(outcome, ModelCheckOutcome::Violated { .. })
    });

    let one_work_short = with_budgets(&world, full_transition_budget, completion_work - 1)
        .expect("meter exhaustion is a typed outcome");
    assert!(matches!(
        one_work_short,
        ModelCheckOutcome::Stopped {
            limit: Some(ReachedLimit {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: LimitKind::WorkUnits,
                },
                ..
            }),
            ..
        }
    ));
    let completed = with_budgets(&world, full_transition_budget, completion_work)
        .expect("the exact budget concretises");
    assert_eq!(violation(&Ok(completed)).len(), 2);

    // M is the exact budget that admits quotient exploration plus the two
    // concrete steps. M-1 can lift only one edge; M-2 leaves no lift budget.
    let m = full_transition_budget;
    let one_short = with_budgets(&world, m - 1, u64::MAX).expect("typed stop");
    assert!(
        matches!(&one_short, ModelCheckOutcome::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            limit: Some(ReachedLimit { limit: ModelCheckLimit::MaxTransitions, value }),
            ..
        } if *value == u64::try_from(m - 1).expect("small")),
        "expected the transition budget to stop at {}, got {one_short:?}",
        m - 1
    );
    let two_short = with_budgets(&world, m - 2, u64::MAX).expect("typed stop");
    assert!(matches!(
        two_short,
        ModelCheckOutcome::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            limit: Some(ReachedLimit {
                limit: ModelCheckLimit::MaxTransitions,
                ..
            }),
            ..
        }
    ));
}

/// The reduced-refutation settlement clause (QSL-1045 tracks its wording): it
/// says the counterexample equals the
/// unreduced one "byte for byte", and a `TemporalCounterexample` has no
/// encoded form here, so what is asserted is equality over every member).
/// ADR-021 §7.1's `fair weak whole` refutation from the symmetry run settles
/// through `settle_model_check` with its replay: `refuted`,
/// `decisive-counterexample`, a record equal to the unreduced run's, which
/// names no reduction, and the counterexample, three `upd(b)` steps from
/// `(0,0,0)`, equal to the unreduced run's counterexample. The symmetry run
/// is a reduced one: it stores fewer product states.
#[trace("TC-584")]
#[test]
fn a_symmetry_refutation_settles_as_the_unreduced_refutation_does() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let world = configs("fair weak whole M::Counter::bump; always eventually holds(x.v = 2)");
    let at_two = || vec![atom(|v| Some(v == 2))];
    let reduced = run(&world, |v| Some(v == 2), symmetric()).expect("checks");
    let unreduced = run(&world, |v| Some(v == 2), Reductions::default()).expect("checks");
    assert!(
        reduced.stats().product_states < unreduced.stats().product_states,
        "the symmetry run explores the quotient: {} against {}",
        reduced.stats().product_states,
        unreduced.stats().product_states
    );

    let record = world.settle_clause(0, at_two(), reduced, &mut output_owner);
    assert!(matches!(
        record.value.native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.label, ResultLabel::Refuted);
    assert_eq!(record.basis, SettlementBasis::DecisiveCounterexample);
    let counterexample = record
        .counterexample
        .as_ref()
        .expect("a retained counterexample");

    let plain = world.settle_clause(0, at_two(), unreduced, &mut output_owner);
    assert!(matches!(plain.value.native_value(), TerminalValue::Refuted));
    // The exploration counts are the quotient's own (asserted smaller
    // above); every other member names no reduction.
    assert_ne!(record.exploration, plain.exploration);
    assert!(record.canonical_refusal.is_none());
    assert!(plain.canonical_refusal.is_none());
    assert_eq!(record.label, plain.label);
    assert_eq!(record.basis, plain.basis);
    assert_eq!(record.execution, plain.execution);
    assert_eq!(record.truth, plain.truth);
    assert_eq!(record.method, plain.method);
    assert_eq!(record.depth, plain.depth);
    assert_eq!(record.limits, plain.limits);
    assert_eq!(record.limit_reached, plain.limit_reached);
    assert_eq!(record.counterexample, plain.counterexample);
    assert_eq!(record.hints, plain.hints);
    assert!(record.warnings.is_empty());
    assert!(plain.warnings.is_empty());
    assert!(record.load_buffering_diagnostics.is_none());
    assert!(plain.load_buffering_diagnostics.is_none());
    assert_eq!(
        record
            .verdict_cancellation()
            .map(|snapshot| snapshot.cause()),
        plain
            .verdict_cancellation()
            .map(|snapshot| snapshot.cause())
    );
    assert_eq!(record.memory_bound, plain.memory_bound);
    assert_eq!(record.instance_bound, plain.instance_bound);
    assert_eq!(record.checker, plain.checker);
    assert_eq!(Some(counterexample), plain.counterexample.as_ref());

    let states = world.positions(counterexample);
    assert_eq!(values(&states[0]), (0, 0, 0));
    assert_eq!(moved(&states), ["b", "b", "b"]);
}

/// The counterexample's members, every one: a new member (a canonical
/// state, a permutation, a reduction name) stops this from compiling.
fn carries_only_concrete_members(counterexample: &TemporalCounterexample) {
    let TemporalCounterexample {
        initial_state: _,
        prefix,
        over_binding: _,
        fairness: _,
        kind: _,
        lasso: _,
        blocked,
        refinement,
        final_delay,
        closure_stutters: _,
    } = counterexample;
    for ModelStep {
        transition: _,
        post_state: _,
        delay,
    } in prefix
    {
        assert!(delay.is_none());
    }
    assert!(blocked.is_empty() && refinement.is_none() && final_delay.is_none());
}

/// The concretised-counterexample clause (QSL-1045 tracks its wording): its
/// serialize/decode round trip and
/// "byte-equal" have nothing to run against, because `TemporalCounterexample`
/// has no encoded form here; what is asserted is equality over every member
/// and that the witness envelope carries it to a replay, tracked as QSL-1045).
/// The ring's partial-order counterexample replays, and agrees with the
/// unreduced run's on every member but the step list (the reduced path is
/// longer), ending in a state with the same `q.v`; the counting subject's constrained
/// counterexample equals the unconstrained run's, in a world where the same
/// constraint demonstrably cuts the search (`always holds(x.v <= 2)` settles
/// `ConstraintReached{12}` over 20 stored states, where the unconstrained
/// run is violated). AC-1's, AC-2's and AC-3's concretised counterexamples
/// replay, and each step's recorded post-state is the state key of a concrete
/// successor of its transition. Every one is a `TemporalCounterexample`
/// whose members hold no canonical state, permutation or reduction name.
/// Concretising AC-1 twice gives equal counterexamples.
#[trace("TC-586")]
#[test]
fn every_counterexample_is_concrete_and_replays_as_an_unreduced_one_does() {
    use crate::por_world::ring;
    use crate::reduction::{constraint, count, infinite};

    let reproduced_any = |settlement: &ModelTraceSettlement| {
        matches!(
            settlement.observation(),
            ModelTraceObservation::Reproduced { .. }
        )
    };

    // The ring under partial-order reduction.
    let fixture = ring(&["always holds(x.v < 2)"]);
    let outcome = fixture
        .run(
            Some(0),
            crate::partial_order::below_two(),
            crate::partial_order::reduced(),
        )
        .expect("checks");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    carries_only_concrete_members(counterexample);
    assert_eq!(counterexample.prefix.len(), 6);
    assert_eq!(fixture.positions(counterexample).len(), 7);
    let plain = fixture
        .run(
            Some(0),
            crate::partial_order::below_two(),
            Reductions::default(),
        )
        .expect("checks");
    let ModelCheckOutcome::Violated {
        counterexample: plain,
        ..
    } = &plain
    else {
        panic!("the unreduced run is violated too, got {plain:?}");
    };
    assert_eq!(
        (
            counterexample.initial_state,
            &counterexample.over_binding,
            &counterexample.fairness,
            &counterexample.kind,
            counterexample.lasso.as_ref(),
            &counterexample.blocked,
            &counterexample.refinement
        ),
        (
            plain.initial_state,
            &plain.over_binding,
            &plain.fairness,
            &plain.kind,
            plain.lasso.as_ref(),
            &plain.blocked,
            &plain.refinement
        )
    );
    let last = |cx: &TemporalCounterexample| {
        let states = fixture.positions(cx);
        crate::por_world::ring_state(states.last().expect("a final state"))
    };
    assert_eq!(last(counterexample).1, 2, "q.v reaches 2");
    assert_eq!(last(counterexample).1, last(plain).1);
    assert!(reproduced_any(
        &fixture.replay(Some(0), counterexample.as_ref().clone())
    ));

    // The constrained counterexample.
    let counting = count(&[
        infinite("always holds(x.v <= 1)"),
        infinite("always holds(x.v <= 2)"),
    ]);
    let low = || vec![atom(|v| Some(v <= 1))];
    let cut = counting
        .run(
            Some(1),
            vec![atom(|v| Some(v <= 2))],
            constraint("Low"),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checks");
    assert_eq!(cut.stats().product_states, 20);
    assert!(
        matches!(
            cut,
            ModelCheckOutcome::Reduction {
                cause: ReductionCause::ConstraintReached {
                    boundary_states: 12
                },
                ..
            }
        ),
        "the constraint `Low` is active in this world: {cut:?}"
    );
    let constrained = counting
        .run(
            Some(0),
            low(),
            constraint("Low"),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checks");
    let unconstrained = counting
        .run(
            Some(0),
            low(),
            Reductions::default(),
            None,
            ModelCheckLimits::default(),
        )
        .expect("checks");
    let (
        ModelCheckOutcome::Violated {
            counterexample: constrained,
            ..
        },
        ModelCheckOutcome::Violated {
            counterexample: unconstrained,
            ..
        },
    ) = (&constrained, &unconstrained)
    else {
        panic!("both runs are violated");
    };
    carries_only_concrete_members(constrained);
    assert_eq!(constrained, unconstrained);
    let path: Vec<_> = counting.positions(constrained).iter().map(values).collect();
    assert_eq!(path, [(0, 0, 0), (1, 0, 0), (2, 0, 0)]);
    assert!(reproduced_any(
        &counting.replay_clause(0, constrained.as_ref().clone())
    ));

    // AC-1, twice.
    let whole = configs("fair weak whole M::Counter::bump; always eventually holds(x.v = 2)");
    let at_two = |v| Some(v == 2);
    let first = run(&whole, at_two, symmetric());
    let second = run(&whole, at_two, symmetric());
    let (first, second) = (violation(&first), violation(&second));
    assert_eq!(
        first, second,
        "concretising twice gives equal counterexamples"
    );
    carries_only_concrete_members(first);
    assert_eq!(whole.positions(first).len(), 4);
    assert!(reproduced(&whole.replay_clause(0, first.clone())));

    // AC-2.
    let token = Subject::Token;
    let tokens = Flags::new(token, "", ALL_HOLDERS);
    let outcome = tokens.run(flagged(token));
    let counterexample = violation(&outcome);
    carries_only_concrete_members(counterexample);
    assert_eq!(tokens.positions(counterexample).len(), 3);
    assert!(reproduced(&tokens.replay(counterexample.clone())));

    // AC-3.
    let each = configs(REFUTATION);
    let not_two = |v| Some(v != 2);
    let outcome = run(&each, not_two, symmetric());
    let counterexample = violation(&outcome);
    carries_only_concrete_members(counterexample);
    assert!(reproduced(&each.replay_clause(0, counterexample.clone())));
}
