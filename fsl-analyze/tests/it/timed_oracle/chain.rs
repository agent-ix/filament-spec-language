// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-922-AC-6 and FR-922-AC-7: the checker rebuilds a refuting chain of an
//! expected-elapsed claim from the stated delays, solves its value itself and
//! refuses a chain that does not replay.
//!
//! Hand values, from FR-922 and the retry loop of `models::retry_loop`: one
//! attempt delay `t` in (1, 2) ms, a half chance of delivery and a half chance
//! of a reset, so the expected elapsed time is `E = t + E/2 = 2t`. `t = 49/25`
//! gives `98/25` ms, above 3.9 ms; `t = 3/2` gives 3 ms, below it.

use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_analyze::exact_probabilistic::{ExactProbLimits, ProductRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::TimedSystem;
use fsl_foundation::RequestIndex;
use fsl_package::ObligationIdentity;
use fsl_replay::{
    read_value_bounds_probability_proof_document, write_probability_certificate, ChainRefusal,
    ProbabilityCertificateDocument, ProbabilityDocumentError, ProbabilityObjective, TimedChain,
    TimedChainBranch, TimedChainState, TimedProbabilityForm, TimedProbabilityObjective,
};
use fsl_replay::{IncompleteCause, ModelCheckLimit, TerminalValue};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;

use super::models::{self, every};

use crate::timed_world::World;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn copy_chain_state(state: &TimedChainState) -> TimedChainState {
    TimedChainState {
        state: state.state.clone(),
        delay: state.delay.fixture_copy(),
        action: state.action.clone(),
        branches: state
            .branches
            .iter()
            .map(|branch| TimedChainBranch {
                target: branch.target,
                probability: branch.probability.fixture_copy(),
            })
            .collect(),
        goal: state.goal,
    }
}

fn copy_chain(chain: &TimedChain) -> TimedChain {
    TimedChain {
        initial: chain.initial,
        value: chain.value.fixture_copy(),
        states: chain.states.iter().map(copy_chain_state).collect(),
    }
}

fn claim(bound: &str) -> String {
    every(
        "Late",
        &format!("expected elapsed until holds(c.late) {bound}"),
    )
}

/// The two-state chain of the retry loop for the attempt delay `delay`: the
/// attempt state loops to itself on a loss and reaches the goal on delivery.
fn chain_of(world: &World, delay: &Rational, value: Rational) -> TimedChain {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let start = timed
        .initial(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let delayed = timed
        .delay(&start, delay, &mut crate::route::TestRoot::new().exec())
        .expect("reads")
        .expect("admitted");
    let start_key = timed
        .state_key(&start, &crate::route::TestRoot::new().exec())
        .expect("key")
        .hex();
    let goal_key = timed
        .steps(&delayed, &mut crate::route::TestRoot::new().exec())
        .expect("steps")
        .into_iter()
        .map(|(_, post)| {
            timed
                .state_key(&post, &crate::route::TestRoot::new().exec())
                .expect("key")
                .hex()
        })
        .find(|key| *key != start_key)
        .expect("a delivering draw");
    TimedChain {
        initial: 0,
        value,
        states: vec![
            TimedChainState {
                state: start_key,
                delay: delay.fixture_copy(),
                action: r#"{"node":"ix://test/timed/Call/attempt","package":"test/timed"}"#
                    .to_owned(),
                branches: vec![
                    TimedChainBranch {
                        target: 0,
                        probability: ratio(1, 2),
                    },
                    TimedChainBranch {
                        target: 1,
                        probability: ratio(1, 2),
                    },
                ],
                goal: false,
            },
            TimedChainState {
                state: goal_key,
                delay: ratio(0, 1),
                action: String::new(),
                branches: Vec::new(),
                goal: true,
            },
        ],
    }
}

fn verdict(
    world: &World,
    optimization: ProbabilityObjective,
    chain: TimedChain,
) -> Result<Rational, ProbabilityDocumentError> {
    verdict_edited(world, optimization, chain, |_| {})
}

fn declared_delay_world(law: &str, bound: &str) -> World {
    declared_delay_source(law, &claim(bound))
}

fn declared_delay_source(law: &str, declaration: &str) -> World {
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("step", &["phase", "late"])]),
        models::PROFILES,
        &format!(
            "{}pre Step using v on M::Call::step {{ self.phase = 0 }}\n\
             post Done using v on M::Call::step {{ self.phase = 1 and self.late = true }}\n\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
             {law}\n{}",
            crate::timed_world::DENSE,
            declaration
        ),
    )
}

fn one_step_chain(world: &World, delay: Rational) -> TimedChain {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec()).unwrap();
    let start = timed
        .initial(&crate::route::TestRoot::new().exec())
        .unwrap()
        .remove(0);
    let delayed = timed
        .delay(&start, &delay, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .unwrap();
    let post = timed
        .steps(&delayed, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .remove(0)
        .1;
    TimedChain {
        initial: 0,
        value: delay.fixture_copy(),
        states: vec![
            TimedChainState {
                state: timed
                    .state_key(&start, &crate::route::TestRoot::new().exec())
                    .unwrap()
                    .hex(),
                delay,
                action: r#"{"node":"ix://test/timed/Call/step","package":"test/timed"}"#.to_owned(),
                branches: vec![TimedChainBranch {
                    target: 1,
                    probability: ratio(1, 1),
                }],
                goal: false,
            },
            TimedChainState {
                state: timed
                    .state_key(&post, &crate::route::TestRoot::new().exec())
                    .unwrap()
                    .hex(),
                delay: ratio(0, 1),
                action: String::new(),
                branches: Vec::new(),
                goal: true,
            },
        ],
    }
}

#[trace("FR-922-AC-15")]
#[test]
fn qsl4565_given_numeric_values_preserve_the_delay_law() {
    for (law, bound, expected) in [
        (
            "delay M::Call::step ~ discrete { 2 ms: 1 };",
            ">= 2 ms",
            ratio(2, 1),
        ),
        (
            "delay M::Call::step ~ discrete { 1 ms: 1, 3 ms: 3 };",
            ">= 2.5 ms",
            ratio(5, 2),
        ),
    ] {
        let world = declared_delay_world(law, bound);
        let cancel = Cancel::new();
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let limits = ExactProbLimits::default();
        let item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
            root.exec(),
            limits.max_state_edge_visits,
        );
        let built = fsl_analyze::exact_probabilistic::build_product(
            ProductRequest {
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim: crate::claims::claim_ref(world.package.checker_record(), "Late"),
                limits,
            },
            &item,
            &cancel,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        )
        .unwrap();
        let fsl_analyze::exact_probabilistic::ProbBuild::Built(product) = built else {
            panic!("the declared-delay value control has a complete product");
        };
        let targets = product
            .labels
            .iter()
            .map(|labels| labels[0])
            .collect::<Vec<_>>();
        let numeric = fsl_analyze::exact_probabilistic::decide_expected_reward(
            &product,
            &targets,
            fsl_analyze::exact_probabilistic::ELAPSED_REWARD,
            fsl_analyze::exact_probabilistic::UnboundedObjective::Min,
            &limits,
            &item,
        );
        assert!(numeric.is_ok(), "declared-delay value solver: {numeric:?}");
        let numeric = numeric.unwrap();
        for (_, _, initial) in &product.initial {
            assert!(matches!(
                &numeric.values[initial.index()],
                fsl_analyze::exact_probabilistic::ExtRational::Finite(value) if **value == expected
            ));
        }
        // QSL-4600 separately tracks this MeanTime fixture's existing
        // settlement failure, reproduced at v0.3.0 after the correct solve.
    }
}

#[trace("FR-922-AC-15", "FR-922-AC-16")]
#[test]
fn qsl4565_given_expected_elapsed_value_settlement_preserves_its_law() {
    for (law, bound, expected) in [
        (
            "delay M::Call::step ~ discrete { 2 ms: 1 };",
            ">= 2 ms",
            ratio(2, 1),
        ),
        (
            "delay M::Call::step ~ discrete { 1 ms: 1, 3 ms: 3 };",
            ">= 2.5 ms",
            ratio(5, 2),
        ),
    ] {
        let world = declared_delay_world(law, bound);
        let answer = routes::exact(&world, "Late");
        assert!(
            matches!(answer.verdict, Verdict::Proved(Some(ref value)) if *value == expected),
            "{answer:?}"
        );
    }
}

/// A Given-delay subject whose one `step` is rebuilt from its parts, so a test
/// changes the guard, the effect or the time invariant, or races a second
/// Given operation (`other`, which only sets `retried`).
struct GivenVariant<'a> {
    guard: &'a str,
    effect: &'a str,
    writes: &'a [&'a str],
    invariant: bool,
    other: bool,
    law: &'a str,
    bound: &'a str,
}

impl<'a> GivenVariant<'a> {
    fn new(law: &'a str, bound: &'a str) -> Self {
        Self {
            guard: "self.phase = 0",
            effect: "self.phase = 1 and self.late = true",
            writes: &["phase", "late"],
            invariant: true,
            other: false,
            law,
            bound,
        }
    }

    fn world(&self) -> World {
        let mut operations = vec![("step", self.writes)];
        let mut other = String::new();
        if self.other {
            operations.push(("other", &["retried"][..]));
            other = "pre Other using v on M::Call::other { self.phase = 0 }\n\
                     post Poked using v on M::Call::other { self.retried = true }\n\
                     delay M::Call::other ~ discrete { 1 ms: 1 };\n"
                .to_owned();
        }
        let invariant = if self.invariant {
            "time invariant Wait when { self.phase = 0 } { self.x <= 3 ms }\n"
        } else {
            ""
        };
        crate::timed_world::world(
            &crate::timed_world::document(&["x"], &operations),
            models::PROFILES,
            &format!(
                "{}pre Step using v on M::Call::step {{ {} }}\n\
                 post Done using v on M::Call::step {{ {} }}\n\
                 {invariant}{other}{}\n{}",
                crate::timed_world::DENSE,
                self.guard,
                self.effect,
                self.law,
                claim(self.bound)
            ),
        )
    }
}

fn given_value_is_proved(world: &World, expected: &Rational) {
    let (answer, record) = routes::exact_with_record(world, "Late");
    assert!(
        matches!(answer.verdict, Verdict::Proved(Some(ref value)) if value == expected),
        "{answer:?}"
    );
    let terminal = record.terminal().expect("a terminal record");
    assert_eq!(
        terminal.value().certification(),
        Some(fsl_replay::Certification::Certified)
    );
    assert!(terminal.exact_certificate().is_some(), "{terminal:?}");
    let document = terminal
        .exact_certificate_document()
        .expect("the accepted document is retained");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Late");
    let identity = fsl_analyze::analyze::claim_identity(claim).expect("an identity");
    let replayed = world.checker().check_document_as(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        document,
        fsl_replay::CertificateRole::Claim,
        limits(),
        &Cancel::new(),
    );
    assert!(
        matches!(
            replayed,
            Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(_))
        ),
        "{replayed:?}"
    );
}

fn assert_not_yet(answer: &routes::Answer) {
    assert!(
        matches!(answer.verdict, Verdict::Declined(ref cause) if cause == "unsupported:not-yet-implemented"),
        "{answer:?}"
    );
}

/// The Given settlement is certified, retains its exact certificate and
/// document, and the retained bytes are accepted by a fresh checker replay.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_expected_elapsed_settlement_is_certified_and_replays() {
    for (law, bound, expected) in [
        (
            "delay M::Call::step ~ discrete { 2 ms: 1 };",
            ">= 2 ms",
            ratio(2, 1),
        ),
        (
            "delay M::Call::step ~ discrete { 1 ms: 1, 3 ms: 3 };",
            ">= 2.5 ms",
            ratio(5, 2),
        ),
    ] {
        given_value_is_proved(&declared_delay_world(law, bound), &expected);
    }
}

/// An atom (5 ms) the invariant excludes is conditioned away and the rest
/// renormalize: 1 ms and 3 ms at one half each give 2 ms, where the raw
/// weights would give 1.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_law_atom_outside_the_window_renormalizes() {
    let variant = GivenVariant::new(
        "delay M::Call::step ~ discrete { 1 ms: 1, 3 ms: 1, 5 ms: 2 };",
        ">= 2 ms",
    );
    given_value_is_proved(&variant.world(), &ratio(2, 1));
}

/// A reset sends both atoms to one post key at different costs; both costs
/// stay in the one distribution, and one altered value is rejected.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_atoms_with_one_post_key_keep_their_costs() {
    let mut variant = GivenVariant::new(
        "delay M::Call::step ~ discrete { 1 ms: 1, 3 ms: 3 };",
        ">= 2.5 ms",
    );
    variant.effect = "self.phase = 1 and self.late = true and self.x = 0 ms";
    variant.writes = &["phase", "late", "x"];
    let world = variant.world();
    given_value_is_proved(&world, &ratio(5, 2));
    let answer = routes::exact_certificate_tampered(&world, "Late", |certificate| {
        certificate
            .values
            .iter_mut()
            .find(|entry| entry.value == ratio(5, 2))
            .expect("the initial state carries the expected elapsed time")
            .value = ratio(3, 1);
    });
    let Verdict::Broken(rejection) = &answer.verdict else {
        panic!("{answer:?}");
    };
    assert!(
        rejection.contains("CertificateRejected") && rejection.contains("InequalityFails"),
        "{answer:?}"
    );
}

/// No atom fires at the initial clock (the guard opens at 2 ms, the one atom
/// is 1 ms), so the continuation after a unit delay is not rebuilt: the
/// finite document and a value-free one both settle as typed not-yet, and
/// neither is accepted as infinite.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_state_with_no_firing_atom_is_unsupported() {
    let mut variant = GivenVariant::new("delay M::Call::step ~ discrete { 1 ms: 1 };", ">= 2 ms");
    variant.guard = "self.phase = 0 and self.x >= 2 ms";
    let world = variant.world();
    assert_not_yet(&routes::exact(&world, "Late"));
    let value_free = routes::exact_certificate_tampered(&world, "Late", |certificate| {
        certificate.values.clear();
    });
    assert_not_yet(&value_free);
}

/// Two Given operations racing at one state are not rebuilt.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_state_with_several_racers_is_unsupported() {
    let mut variant = GivenVariant::new("delay M::Call::step ~ discrete { 2 ms: 1 };", ">= 2 ms");
    variant.other = true;
    assert_not_yet(&routes::exact(&variant.world(), "Late"));
}

/// A quiescent Given state (no time invariant) is not rebuilt.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_quiescent_state_is_unsupported() {
    let mut variant = GivenVariant::new("delay M::Call::step ~ discrete { 2 ms: 1 };", ">= 2 ms");
    variant.invariant = false;
    assert_not_yet(&routes::exact(&variant.world(), "Late"));
}

/// A canonical Minimum `expected elapsed` document of `world`'s `Late` claim
/// with no targets, values, ranking or chain: the shape the checker used to
/// read as a value-free infinite time when its graph had lost a continuation.
fn value_free_minimum_document(world: &World, scale: u64) -> (ObligationIdentity, Vec<u8>) {
    let system = world.system();
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Late");
    let identity = fsl_analyze::analyze::claim_identity(claim).expect("an identity");
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let route = world
        .checker()
        .timed_certificate_route(claim.claim(), limits(), &Cancel::new())
        .expect("the table admits the claim");
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: identity.clone(),
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Minimum,
        timed: Some(TimedProbabilityObjective {
            route,
            unit: timed.source().unit_node().clone(),
            scale,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: None,
        }),
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let bytes = write_probability_certificate(&document, limits(), &Cancel::new())
        .map_err(|error| panic!("the document writes: {error:?}"))
        .expect("written");
    (identity, bytes)
}

fn replay_document(
    world: &World,
    identity: &ObligationIdentity,
    bytes: &[u8],
    limits: fsl_replay::ProbabilityDocumentLimits,
) -> Result<fsl_replay::ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    world.checker().check_document_as(
        world.package.checked().probabilistic_model().claims(),
        identity,
        bytes,
        fsl_replay::CertificateRole::Claim,
        limits,
        &Cancel::new(),
    )
}

/// The checker alone, on the canonical value-free Minimum document of the
/// no-firing-atom subject (guard `x >= 2 ms`, sole 1 ms atom): it is
/// `Unsupported` and never reads as an infinite time. The same document over a
/// subject whose atom fires reaches the checker's target comparison instead.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_no_firing_atom_value_free_document_is_unsupported() {
    let mut variant = GivenVariant::new("delay M::Call::step ~ discrete { 1 ms: 1 };", ">= 2 ms");
    variant.guard = "self.phase = 0 and self.x >= 2 ms";
    let world = variant.world();
    let (identity, bytes) = value_free_minimum_document(&world, 1);
    let replayed = replay_document(&world, &identity, &bytes, limits());
    assert!(
        matches!(replayed, Err(ProbabilityDocumentError::Unsupported)),
        "{replayed:?}"
    );
    let firing = declared_delay_world("delay M::Call::step ~ discrete { 2 ms: 1 };", ">= 2 ms");
    let (identity, bytes) = value_free_minimum_document(&firing, 1);
    let replayed = replay_document(&firing, &identity, &bytes, limits());
    assert!(
        matches!(replayed, Err(ProbabilityDocumentError::ObjectiveMismatch)),
        "{replayed:?}"
    );
}

/// The least value of `bound` in `1..` at which `passes` holds, found by
/// doubling then bisection; `passes` is monotone in its argument.
fn least_passing(passes: impl Fn(u64) -> bool) -> u64 {
    let mut high = 1_u64;
    while !passes(high) {
        high = high.checked_mul(2).expect("some bound passes");
    }
    let mut low = high / 2;
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if passes(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

/// The checker alone replays the producer's multi-atom Given document, first
/// at the normal limits and then under the least storage ceiling it
/// passes: one byte less stops with the typed limit. The ceiling is exact, so
/// the race's storage reservations are held by this test.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_race_charges_storage_in_the_checker() {
    let world = declared_delay_world(
        "delay M::Call::step ~ discrete { 1 ms: 1, 2 ms: 1, 3 ms: 2 };",
        ">= 2 ms",
    );
    let (answer, record) = routes::exact_with_record(&world, "Late");
    assert!(
        matches!(answer.verdict, Verdict::Proved(Some(ref value)) if *value == ratio(9, 4)),
        "{answer:?}"
    );
    let terminal = record.terminal().expect("a terminal record");
    let bytes = terminal
        .exact_certificate_document()
        .expect("the accepted document is retained")
        .to_vec();
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Late");
    let identity = fsl_analyze::analyze::claim_identity(claim).expect("an identity");
    let accepted = |limits| {
        matches!(
            replay_document(&world, &identity, &bytes, limits),
            Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(_))
        )
    };
    assert!(accepted(limits()), "the normal limits accept the document");

    // The checker's storage account is cumulative over reading the document
    // and rebuilding the graph, and reading the full document above takes more
    // than the rebuild does. A value-free Minimum document over the same
    // subject reads almost nothing, so its ceilings stop inside the rebuild,
    // where the race reserves its buffered posts, goal vector and edges.
    let (identity, empty) = value_free_minimum_document(&world, 1);
    let rebuilt = |storage_bytes: u64| {
        let mut tight = limits();
        tight.storage_bytes = storage_bytes;
        replay_document(&world, &identity, &empty, tight)
    };
    assert!(
        matches!(
            rebuilt(limits().storage_bytes),
            Err(ProbabilityDocumentError::ObjectiveMismatch)
        ),
        "the rebuilt targets are compared at the normal limits"
    );
    let least_storage = least_passing(|storage| {
        !matches!(
            rebuilt(storage),
            Err(ProbabilityDocumentError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                    && record.setting == Some("certificate_check.max_working_bytes")
                    && record.bound == Some(storage)
        )
    });
    let stopped = rebuilt(least_storage - 1);
    assert!(
        matches!(
            &stopped,
            Err(ProbabilityDocumentError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                    && record.setting == Some("certificate_check.max_working_bytes")
                    && record.bound == Some(least_storage - 1)
                    && record.needed.is_some_and(|needed|
                        needed.unit == fsl_foundation::stop_record::StopUnit::Bytes)
        ),
        "{stopped:?}"
    );
}

/// The Given law's least expected elapsed time is 2 ms, so a bound of 3 ms
/// does not hold and settles with no proof and no refuting chain.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_expected_elapsed_bound_above_the_value_is_not_proved() {
    let world = declared_delay_world("delay M::Call::step ~ discrete { 2 ms: 1 };", ">= 3 ms");
    let answer = routes::exact(&world, "Late");
    assert!(
        matches!(answer.verdict, Verdict::Declined(ref cause) if cause == "unsupported:not-yet-implemented"),
        "{answer:?}"
    );
}

/// The checker solves the Given graph itself: one altered value breaks its
/// one-step equation and the claim is not proved.
#[trace("FR-922-AC-16")]
#[test]
fn qsl4600_given_expected_elapsed_altered_value_is_rejected() {
    let world = declared_delay_world("delay M::Call::step ~ discrete { 2 ms: 1 };", ">= 2 ms");
    let answer = routes::exact_certificate_tampered(&world, "Late", |certificate| {
        certificate
            .values
            .iter_mut()
            .find(|entry| entry.value == ratio(2, 1))
            .expect("the initial state carries the expected elapsed time")
            .value = ratio(3, 1);
    });
    let Verdict::Broken(rejection) = &answer.verdict else {
        panic!("{answer:?}");
    };
    assert!(
        rejection.contains("CertificateRejected") && rejection.contains("InequalityFails"),
        "{answer:?}"
    );
}

#[trace("FR-922-AC-15", "FR-920-AC-16")]
#[test]
fn qsl4565_given_elapsed_comparison_preserves_atom_probabilities() {
    for (law, bound, expected) in [
        (
            "delay M::Call::step ~ discrete { 2 ms: 1 };",
            ">= 0.9",
            ratio(1, 1),
        ),
        (
            "delay M::Call::step ~ discrete { 1 ms: 1, 3 ms: 3 };",
            "<= rational(1,4)",
            ratio(1, 4),
        ),
    ] {
        let declaration = every("Late", &format!(
            "probability {bound} [ elapsed from holds(not c.late) until holds(c.late) within 10 ms <= 2 ms ]"
        ));
        let world = declared_delay_source(law, &declaration);
        let answer = routes::exact(&world, "Late");
        assert!(
            matches!(answer.verdict, Verdict::Proved(Some(ref value)) if *value == expected),
            "{answer:?}"
        );
    }
}

#[trace("FR-922-AC-15")]
#[test]
fn qsl4565_chosen_delay_chains_refuse_declared_laws() {
    for (law, bound, chosen, scale) in [
        (
            "delay M::Call::step ~ discrete { 2 ms: 1 };",
            ">= 2 ms",
            0,
            1,
        ),
        (
            "delay M::Call::step ~ discrete { 1 ms: 1, 3 ms: 3 };",
            ">= 2.5 ms",
            1,
            2,
        ),
    ] {
        let world = declared_delay_world(law, bound);
        let chain = one_step_chain(&world, ratio(chosen, 1));
        let refused = verdict_edited(&world, ProbabilityObjective::Minimum, chain, |document| {
            document.timed.as_mut().unwrap().scale = scale;
        });
        assert!(
            matches!(refused, Err(ProbabilityDocumentError::Unsupported)),
            "{refused:?}"
        );
    }
    let free = declared_delay_world("", ">= 2 ms");
    let value = verdict_edited(
        &free,
        ProbabilityObjective::Minimum,
        one_step_chain(&free, ratio(0, 1)),
        |document| {
            document.timed.as_mut().unwrap().scale = 1;
        },
    )
    .expect("zero is an admitted scheduler delay on the free subject");
    assert_eq!(value, ratio(0, 1));
}

#[trace("FR-922-AC-15")]
#[test]
fn qsl4565_given_source_does_not_search_for_a_chosen_delay_refutation() {
    let world = declared_delay_world("delay M::Call::step ~ discrete { 2 ms: 1 };", ">= 3 ms");
    let calls = std::rc::Rc::new(std::cell::Cell::new(0));
    let observed = calls.clone();
    let answer = routes::exact_chain_tampered(&world, "Late", move |_| {
        observed.set(observed.get() + 1);
    });
    assert_eq!(
        calls.get(),
        0,
        "Given delays cannot become scheduler choices"
    );
    assert!(
        matches!(answer.verdict, Verdict::Declined(ref cause) if cause == "unsupported:not-yet-implemented"),
        "{answer:?}"
    );
}

/// [`verdict`] over a document `edit` has altered after it was built.
fn verdict_edited(
    world: &World,
    optimization: ProbabilityObjective,
    chain: TimedChain,
    edit: impl FnOnce(&mut ProbabilityCertificateDocument),
) -> Result<Rational, ProbabilityDocumentError> {
    let (identity, bytes) = chain_document(world, optimization, chain, edit);
    world.checker().check_timed_chain_refutation(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        &bytes,
        limits(),
        &Cancel::new(),
        None,
    )
}

/// The identity of `Late` and the written refutation document stating
/// `chain`, altered by `edit`.
fn chain_document(
    world: &World,
    optimization: ProbabilityObjective,
    chain: TimedChain,
    edit: impl FnOnce(&mut ProbabilityCertificateDocument),
) -> (ObligationIdentity, Vec<u8>) {
    let system = world.system();
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Late");
    let identity = fsl_analyze::analyze::claim_identity(claim).expect("an identity");
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let route = world
        .checker()
        .timed_certificate_route(claim.claim(), limits(), &Cancel::new())
        .expect("the table admits the claim");
    let mut document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: identity.clone(),
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization,
        timed: Some(TimedProbabilityObjective {
            route,
            unit: timed.source().unit_node().clone(),
            // The plain LCD: 3.9 ms has denominator 10.
            scale: 10,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: Some(chain),
        }),
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    edit(&mut document);
    let bytes = write_probability_certificate(&document, limits(), &Cancel::new())
        .map_err(|error| panic!("the document writes: {error:?}"))
        .expect("written");
    (identity, bytes)
}

fn refused(result: Result<Rational, ProbabilityDocumentError>) -> ChainRefusal {
    match result {
        Err(ProbabilityDocumentError::Chain(cause)) => cause,
        other => panic!("expected a chain refusal, got {other:?}"),
    }
}

#[trace("FR-922-AC-6")]
#[test]
fn the_retry_loop_chain_at_49_over_25_refutes_at_most_3_9() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let chain = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    let value = verdict(&world, ProbabilityObjective::Maximum, chain).expect("replays");
    assert_eq!(value, ratio(98, 25));
}

#[trace("FR-922-AC-7")]
#[test]
fn a_stated_value_that_differs_from_the_solved_one_is_refused() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    for stated in [ratio(39, 10), ratio(4, 1)] {
        let chain = chain_of(&world, &ratio(49, 25), stated);
        let cause = refused(verdict(&world, ProbabilityObjective::Maximum, chain));
        assert_eq!(cause, ChainRefusal::ValueDiffers);
    }
}

#[trace("FR-922-AC-6")]
#[test]
fn a_chain_whose_value_stays_within_the_bound_does_not_refute_it() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let chain = chain_of(&world, &ratio(3, 2), ratio(3, 1));
    let cause = refused(verdict(&world, ProbabilityObjective::Maximum, chain));
    assert_eq!(cause, ChainRefusal::DoesNotRefute);
}

/// The crossing is strict: `t = 39/20` ms gives `E = 2t = 39/10`, exactly the
/// bound 3.9, which an upper bound `<= 3.9` still holds.
#[trace("FR-922-AC-6")]
#[test]
fn a_chain_whose_value_equals_the_upper_bound_does_not_refute_it() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let chain = chain_of(&world, &ratio(39, 20), ratio(39, 10));
    let cause = refused(verdict(&world, ProbabilityObjective::Maximum, chain));
    assert_eq!(cause, ChainRefusal::DoesNotRefute);
}

/// `t = 21/20` ms gives `E = 21/10`, exactly the bound of `>= 2.1`, which it
/// still holds.
#[trace("FR-922-AC-6")]
#[test]
fn a_chain_whose_value_equals_the_lower_bound_does_not_refute_it() {
    let world = models::retry_loop(&claim(">= 2.1 ms"));
    let chain = chain_of(&world, &ratio(21, 20), ratio(21, 10));
    let cause = refused(verdict(&world, ProbabilityObjective::Minimum, chain));
    assert_eq!(cause, ChainRefusal::DoesNotRefute);
}

/// `t = 51/50` ms gives `E = 51/25 = 2.04`, strictly below 2.1: refuted.
#[trace("FR-922-AC-6")]
#[test]
fn a_chain_strictly_below_the_lower_bound_refutes_it() {
    let world = models::retry_loop(&claim(">= 2.1 ms"));
    let chain = chain_of(&world, &ratio(51, 50), ratio(51, 25));
    let value = verdict(&world, ProbabilityObjective::Minimum, chain).expect("replays");
    assert_eq!(value, ratio(51, 25));
}

/// A chain over a `>=` bound whose value lies above it does not refute it.
#[trace("FR-922-AC-6")]
#[test]
fn a_chain_above_the_lower_bound_does_not_refute_it() {
    let world = models::retry_loop(&claim(">= 2.1 ms"));
    let chain = chain_of(&world, &ratio(3, 2), ratio(3, 1));
    let cause = refused(verdict(&world, ProbabilityObjective::Minimum, chain));
    assert_eq!(cause, ChainRefusal::DoesNotRefute);
}

/// Each alteration of a sound chain, with the cause the checker names.
type Alteration = (&'static str, fn(&mut TimedChain), ChainRefusal);

fn alterations() -> [Alteration; 5] {
    [
        (
            "a goal flag flipped",
            |chain| chain.states[1].goal = false,
            ChainRefusal::GoalDiffers,
        ),
        (
            "an action the state does not enable",
            |chain| chain.states[0].action = "not-an-operation".to_owned(),
            ChainRefusal::ActionNotEnabled,
        ),
        (
            "both branches redirected to the goal",
            |chain| {
                chain.states[0].branches[0].target = 1;
                chain.states[0].branches[1].target = 1;
            },
            ChainRefusal::BranchesDiffer,
        ),
        (
            "two states with one key",
            |chain| chain.states[1].state = chain.states[0].state.clone(),
            ChainRefusal::Malformed,
        ),
        (
            "a state no branch reaches",
            |chain| {
                let mut extra = copy_chain_state(&chain.states[1]);
                extra.state = "ff".to_owned();
                chain.states.push(extra);
            },
            ChainRefusal::Malformed,
        ),
    ]
}

#[trace("FR-922-AC-7")]
#[test]
fn each_alteration_of_a_sound_chain_is_refused_by_its_cause() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    // The control: the unaltered chain replays and refutes.
    let sound = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    assert!(matches!(
        verdict(&world, ProbabilityObjective::Maximum, copy_chain(&sound)),
        Ok(actual) if actual == ratio(98, 25)
    ));
    for (name, alter, cause) in alterations() {
        let mut chain = copy_chain(&sound);
        alter(&mut chain);
        assert_eq!(
            refused(verdict(&world, ProbabilityObjective::Maximum, chain)),
            cause,
            "{name}"
        );
    }
}

/// A refutation states its chain and nothing else: a policy is refused as
/// extra evidence, and the same document without it replays.
#[trace("FR-922-AC-7")]
#[test]
fn a_policy_beside_a_chain_is_refused_as_extra_evidence() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let chain = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    assert!(matches!(
        verdict_edited(&world, ProbabilityObjective::Maximum, copy_chain(&chain), |_| {}),
        Ok(actual) if actual == ratio(98, 25)
    ));
    // Failure rows cannot be written without an event, and an event is its
    // own `ObjectiveMismatch`, so the policy is the reachable extra evidence.
    let with_policy = verdict_edited(&world, ProbabilityObjective::Maximum, chain, |document| {
        document.policy = Some(Vec::new())
    });
    assert_eq!(refused(with_policy), ChainRefusal::ExtraEvidence);
}

#[trace("FR-922-AC-7")]
#[test]
fn a_delay_the_invariant_forbids_fails_the_replay() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let chain = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    let mut outside = copy_chain(&chain);
    // At 2 ms the strict invariant `x < 2 ms` no longer holds.
    outside.states[0].delay = ratio(2, 1);
    outside.value = ratio(4, 1);
    let cause = refused(verdict(&world, ProbabilityObjective::Maximum, outside));
    assert_eq!(cause, ChainRefusal::DelayNotAdmitted);
}

#[trace("FR-922-AC-7")]
#[test]
fn a_chain_state_that_differs_from_the_replayed_state_is_refused() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let mut chain = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    chain.states[1].state = chain.states[0].state.clone();
    chain.states[1].state.push_str("00");
    let cause = refused(verdict(&world, ProbabilityObjective::Maximum, chain));
    assert!(
        matches!(
            cause,
            ChainRefusal::BranchesDiffer | ChainRefusal::StateDiffers
        ),
        "{cause:?}"
    );
}

#[trace("FR-922-AC-7")]
#[test]
fn a_branch_probability_that_differs_from_the_draw_is_refused() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let mut chain = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    chain.states[0].branches[0].probability = ratio(1, 4);
    chain.states[0].branches[1].probability = ratio(3, 4);
    let cause = refused(verdict(&world, ProbabilityObjective::Maximum, chain));
    assert_eq!(cause, ChainRefusal::BranchesDiffer);
}

#[trace("FR-922-AC-7")]
#[test]
fn a_chain_over_the_state_limit_settles_limit_reached() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let mut chain = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    let goal = copy_chain_state(&chain.states[1]);
    // Past the shared document limits' state count.
    for index in 0..=limits().states {
        let mut extra = copy_chain_state(&goal);
        extra.state = format!("{index:x}");
        chain.states.push(extra);
    }
    let cause = refused(verdict(&world, ProbabilityObjective::Maximum, chain));
    assert_eq!(cause, ChainRefusal::LimitReached);
}

/// Both chain entries take only the claim list the subject's system was
/// built from: an equal list checked separately is another list, refused
/// before the chain is read.
#[trace("FR-1051-AC-24")]
#[test]
fn a_foreign_claim_list_is_refused_by_both_chain_entries() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let foreign = models::retry_loop(&claim("<= 3.9 ms"));
    let chain = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    let (identity, bytes) = chain_document(&world, ProbabilityObjective::Maximum, chain, |_| {});
    let claims = foreign.package.checked().probabilistic_model().claims();
    let checker = world.checker();
    assert!(matches!(
        checker.check_timed_chain_refutation(
            claims,
            &identity,
            &bytes,
            limits(),
            &Cancel::new(),
            None,
        ),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
    assert!(matches!(
        checker.reproduce_timed_chain_refutation(
            claims,
            &identity,
            &bytes,
            limits(),
            &Cancel::new(),
            None,
        ),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
    let own = world.package.checked().probabilistic_model().claims();
    checker
        .reproduce_timed_chain_refutation(own, &identity, &bytes, limits(), &Cancel::new(), None)
        .expect("the subject's own claim list reproduces the chain");
}

#[trace("FR-922-AC-7")]
#[test]
fn a_chain_document_is_not_a_value_certificate() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let system = world.system();
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Late");
    let identity = fsl_analyze::analyze::claim_identity(claim).expect("an identity");
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let route = world
        .checker()
        .timed_certificate_route(claim.claim(), limits(), &Cancel::new())
        .expect("admitted");
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: identity.clone(),
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Maximum,
        timed: Some(TimedProbabilityObjective {
            route,
            unit: timed.source().unit_node().clone(),
            scale: 10,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: Some(chain_of(&world, &ratio(49, 25), ratio(98, 25))),
        }),
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let bytes = write_probability_certificate(&document, limits(), &Cancel::new()).expect("writes");
    let result = world.checker().check_document(
        world.package.checked().probabilistic_model().claims(),
        &identity,
        &bytes,
        limits(),
        &Cancel::new(),
    );
    assert!(
        matches!(result, Err(ProbabilityDocumentError::ObjectiveMismatch)),
        "{result:?}"
    );
}

fn limits() -> fsl_replay::ProbabilityDocumentLimits {
    fsl_replay::ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 16_000_000,
        states: 128,
        edges: 1024,
        scalar_bits: 128,
        state_edge_visits: ExactProbLimits::default().max_state_edge_visits,
    }
}

// --- The analyzer's verdict over a refuting chain (FR-922-AC-6, AC-7) --------

use super::routes::{self, Verdict};

fn refuted(verdict: &Verdict) -> bool {
    matches!(verdict, Verdict::Refuted(_))
}

fn proved(verdict: &Verdict) -> bool {
    matches!(verdict, Verdict::Proved(_))
}

/// The H4 retry loop over every scheduler: one attempt delay `t` in (1, 2) ms,
/// a half chance of delivery, so a run's expected time is `2t` ms (infimum 2,
/// supremum 4, neither attained). `t = 49/25` gives 98/25 ms, above 3.9 ms.
#[trace("FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_at_most_3_9_refuted_with_chain() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let answer = routes::exact(&world, "Late");
    assert!(refuted(&answer.verdict), "{answer:?}");
}

/// The mirror: `t = 21/20` gives 2.1 ms exactly, so `t = 1.02` gives 2.04 ms,
/// below 2.1 ms.
#[trace("FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_at_least_2_1_refuted_with_chain() {
    let world = models::retry_loop(&claim(">= 2.1 ms"));
    let answer = routes::exact(&world, "Late");
    assert!(refuted(&answer.verdict), "{answer:?}");
}

/// The supremum 4 ms and the infimum 2 ms are not attained, so no chain
/// crosses them and the value route decides.
#[trace("FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_at_the_unattained_bounds_is_not_refuted_by_a_chain() {
    for bound in ["<= 4 ms", ">= 2 ms"] {
        let world = models::retry_loop(&claim(bound));
        let answer = routes::exact(&world, "Late");
        assert!(proved(&answer.verdict), "{bound}: {answer:?}");
    }
}

/// FR-922-AC-7 through the analyzer: a stated value of 3.9 or 4, or a delay of
/// 2 ms that the strict invariant forbids, never settles `refuted`.
#[trace("FR-922-AC-7")]
#[test]
fn row_h4_retry_loop_tampered_chain_value_refused() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    for stated in [ratio(39, 10), ratio(4, 1)] {
        let label = format!("{stated:?}");
        let answer = routes::exact_chain_tampered(&world, "Late", move |chain| {
            chain.value = stated.fixture_copy();
        });
        assert!(
            matches!(answer.verdict, Verdict::Broken(_)),
            "{label}: {answer:?}"
        );
    }
}

#[trace("FR-922-AC-7")]
#[test]
fn row_h4_retry_loop_delay_outside_the_invariant_fails_replay() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let answer = routes::exact_chain_tampered(&world, "Late", |chain| {
        chain.states[0].delay = ratio(2, 1);
        chain.value = ratio(4, 1);
    });
    assert!(matches!(answer.verdict, Verdict::Broken(_)), "{answer:?}");
}

/// FR-922-AC-5 subject B (`forced_third`): `first` runs at `t1` in (0, 1) ms,
/// `third` at `T` in (1, t1 + 1), so every run's elapsed time is `T` in
/// (1, 2) ms: infimum 1, supremum 2, neither attained. A run is a
/// one-branch chain with no cycle.
fn subject_b(bound: &str) -> World {
    models::forced_third("self.x < 1 ms", "self.x < 1 ms", &claim(bound))
}

/// A run of value `T` in (1, 2) beats "at most 1" and "at least 2".
#[trace("FR-922-AC-5", "FR-922-AC-6")]
#[test]
fn row_3469_h3_at_most_1_and_at_least_2_refuted_by_any_run() {
    for bound in ["<= 1 ms", ">= 2 ms"] {
        let answer = routes::exact(&subject_b(bound), "Late");
        assert!(refuted(&answer.verdict), "{bound}: {answer:?}");
    }
}

/// Inside (1, 2): `T = 1.9` exceeds 1.5 and `T = 1.1` is below it.
#[trace("FR-922-AC-6")]
#[test]
fn row_3469_h3_inside_the_open_interval_refuted_with_vector() {
    for bound in ["<= 1.5 ms", ">= 1.5 ms"] {
        let answer = routes::exact(&subject_b(bound), "Late");
        assert!(refuted(&answer.verdict), "{bound}: {answer:?}");
    }
}

#[trace("FR-922-AC-7")]
#[test]
fn row_3469_h3_tampered_stated_value_refused() {
    let answer = routes::exact_chain_tampered(&subject_b("<= 1.5 ms"), "Late", |chain| {
        chain.value = fixture_add(&chain.value, &ratio(1, 100));
    });
    assert!(matches!(answer.verdict, Verdict::Broken(_)), "{answer:?}");
}

/// Every alteration of the producer's own chain, made before the checker
/// reads it, settles `Broken` and never `refuted` (FR-922-AC-7).
#[trace("FR-922-AC-7")]
#[test]
fn row_h4_retry_loop_every_altered_chain_is_broken_never_refuted() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    // The control: the unaltered chain settles refuted.
    let control = routes::exact(&world, "Late");
    assert!(refuted(&control.verdict), "{control:?}");
    for (name, alter, _) in alterations() {
        let answer = routes::exact_chain_tampered(&world, "Late", alter);
        assert!(!refuted(&answer.verdict), "{name}: {answer:?}");
        assert!(
            matches!(answer.verdict, Verdict::Broken(_)),
            "{name}: {answer:?}"
        );
    }
}

/// The chain the producer states for the retry loop, against the table worked
/// by hand from the model: the first delay `1/N` on the grid whose value
/// crosses 3.9 is `t = 63/32` (`N = 32`; at `N = 16` the best delay 31/16 gives
/// 3.875), so `E = 2t = 63/16`. The `attempt` state loses with probability 1/2
/// back to itself (state 0) and delivers with 1/2 to the goal (state 1). The
/// checker's own recomputation accepts exactly this table
/// (`the_retry_loop_chain_at_49_over_25_refutes_at_most_3_9` states the same
/// shape at `t = 49/25`).
#[trace("FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_producer_branches_match_the_hand_table() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let seen = std::rc::Rc::new(std::cell::RefCell::new(None));
    let capture = std::rc::Rc::clone(&seen);
    let answer = routes::exact_chain_tampered(&world, "Late", move |chain| {
        *capture.borrow_mut() = Some(copy_chain(chain));
    });
    assert!(refuted(&answer.verdict), "{answer:?}");
    let chain = seen
        .borrow_mut()
        .take()
        .expect("the producer stated a chain");
    assert_eq!(chain.initial, 0);
    assert_eq!(chain.value, ratio(63, 16));
    assert_eq!(chain.states.len(), 2);
    let attempt = &chain.states[0];
    assert!(!attempt.goal);
    assert_eq!(attempt.delay, ratio(63, 32));
    assert_eq!(
        attempt.action,
        r#"{"node":"ix://test/timed/Call/attempt","package":"test/timed"}"#
    );
    let mut table: Vec<(u32, Rational)> = attempt
        .branches
        .iter()
        .map(|branch| (branch.target, branch.probability.fixture_copy()))
        .collect();
    table.sort_by_key(|(target, _)| *target);
    assert_eq!(table, vec![(0, ratio(1, 2)), (1, ratio(1, 2))]);
    let goal = &chain.states[1];
    assert!(goal.goal && goal.branches.is_empty() && goal.action.is_empty());
}

/// A chain longer than the checker's state bound reaches the checker's
/// search limit, which settles `incomplete` naming `max_states`.
#[trace("FR-922-AC-7")]
#[test]
fn row_h4_retry_loop_chain_over_the_checker_state_bound_settles_incomplete() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let mut limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    limits.model.limits.max_states = 8;
    let answer = routes::exact_chain_tampered_under(&world, "Late", limits, |chain| {
        let goal = copy_chain_state(&chain.states[1]);
        for index in 0..9 {
            let mut extra = copy_chain_state(&goal);
            extra.state = format!("{index:x}");
            chain.states.push(extra);
        }
    });
    assert!(
        matches!(&answer.verdict, Verdict::Declined(text)
        if text.starts_with("incomplete:Stopped ")
            && text.contains(
                r#"cause: SearchLimit, setting: Some("exact_prob.max_states"), bound: Some(8),"#
            )),
        "{answer:?}"
    );
}

/// The supremum of the retry loop is 4 ms, not attained, so some scheduler's
/// run is above 3.999 ms and `<= 3.999 ms` does not hold. Hand: with every
/// delay `t = 19999/10000` the expected time is `2t = 19999/5000 = 3.9998`.
/// The threshold is no clock constant, so the region unit stays 1 ms and the
/// product is as small as the one of `<= 4 ms`.
#[trace("FR-922-AC-5", "FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_at_most_3_999_is_refuted_by_a_chain() {
    let world = models::retry_loop(&claim("<= 3.999 ms"));
    let answer = routes::exact(&world, "Late");
    assert!(refuted(&answer.verdict), "{answer:?}");
}

/// The infimum 2 ms is not attained either: `t = 2501/2500` gives
/// `2t = 2501/1250 = 2.0008 < 2.001`, so `>= 2.001 ms` does not hold.
#[trace("FR-922-AC-5", "FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_at_least_2_001_is_refuted_by_a_chain() {
    let world = models::retry_loop(&claim(">= 2.001 ms"));
    let answer = routes::exact(&world, "Late");
    assert!(refuted(&answer.verdict), "{answer:?}");
}

/// The expected-time threshold decides the verdict and never the region unit:
/// `<= 4 ms` is proved (every run is below 4) and `<= 3.999 ms` refuted, over
/// the same subject, each within the default limits.
#[trace("FR-922-AC-5")]
#[test]
fn row_h4_retry_loop_four_and_three_nine_nine_nine_differ_by_value_only() {
    let at_four = routes::exact(&models::retry_loop(&claim("<= 4 ms")), "Late");
    let below = routes::exact(&models::retry_loop(&claim("<= 3.999 ms")), "Late");
    assert!(proved(&at_four.verdict), "{at_four:?}");
    assert!(refuted(&below.verdict), "{below:?}");
}

/// The terminal value the retry loop's `Late` claim settles to under `limits`.
fn settled_under(bound: &str, limits: ExactProbLimits) -> TerminalValue {
    let world = models::retry_loop(&claim(bound));
    let request = ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim: crate::claims::claim_ref(world.package.checker_record(), "Late"),
        limits,
    };
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let analysis_request = request;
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
    match record.settlement {
        fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) => terminal.into_value(),
        other => panic!("a terminal record: {other:?}"),
    }
}

/// The typed outcome of a refuting-chain search stopped by its iteration limit.
fn iteration_limit(value: u64) -> TerminalValue {
    TerminalValue::Incomplete(IncompleteCause::Stopped {
        stop: Box::new(ModelCheckLimit::ExactProbMaxIterations.stop_record(value, None)),
    })
}

/// A refuting-chain search stopped by `exact_prob.max_iterations` leaves
/// `<= 3.9 ms` undecided: the record is `incomplete` naming that setting.
#[trace("FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_search_over_the_iteration_limit_settles_incomplete() {
    let limits = ExactProbLimits {
        max_iterations: 100,
        ..Default::default()
    };
    assert!(matches!(
        settled_under("<= 3.9 ms", limits),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::ExactProbMaxIterations.setting())
                && stop.bound == Some(100)
    ));
}

/// A claim whose largest constant is a million milliseconds has a delay list
/// of a million entries. The search reaches the iteration limit
/// before building it, so `>= 1000000 ms` (hand: every run is below 4 ms, so
/// the bound fails) stops at `max_iterations = 1000` with the typed limit.
#[trace("FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_a_huge_horizon_stops_at_the_iteration_limit() {
    let limits = ExactProbLimits {
        max_iterations: 1000,
        ..Default::default()
    };
    assert!(matches!(
        settled_under(">= 1000000 ms", limits),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::ExactProbMaxIterations.setting())
                && stop.bound == Some(1000)
    ));
}

/// A horizon past `i64` (the grid would run `0..=i64::MAX`) stops at the same
/// iteration limit and never builds the list.
#[trace("FR-922-AC-6")]
#[test]
fn row_h4_retry_loop_an_overflowing_horizon_stops_at_the_iteration_limit() {
    let limits = ExactProbLimits {
        max_iterations: 1000,
        ..Default::default()
    };
    assert!(matches!(
        settled_under(">= 9223372036854775807 ms", limits),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::ExactProbMaxIterations.setting())
                && stop.bound == Some(1000)
    ));
}

/// The boundary phase offers delays within `1/M` of a whole unit and the
/// halves, never within `1/M` of 1/2. In `half_loop` every delay `t` is in
/// (0, 1/2) and E = 2t in (0, 1), the supremum 1 ms unattained; hand: `t =
/// 4999/10000` gives E = 4999/5000 = 0.9998 > 0.999, so `<= 0.999 ms` is
/// refuted in dense time. The search cannot offer that delay, and the answer
/// ends `unsupported:not-yet-implemented` (the typed answer of a found-nothing
/// search, as before this change): neither proved nor refuted.
#[trace("FR-922-AC-6")]
#[test]
fn row_half_loop_unattained_bound_off_a_whole_unit_stays_not_yet_implemented() {
    let world = models::half_loop(&claim("<= 0.999 ms"));
    let answer = routes::exact(&world, "Late");
    assert!(
        matches!(&answer.verdict, Verdict::Declined(text) if text == "unsupported:not-yet-implemented"),
        "{answer:?}"
    );
}

/// The witness analysis refutes `claim` with.
fn refuting_witness(world: &World, claim: &str) -> fsl_replay::ProbabilisticCounterexample {
    let captured = std::cell::RefCell::new(None);
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = fsl_analyze::analyze::exact_probabilistic_item_witness_tampered(
        RequestIndex::new(0),
        ProductRequest {
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim: crate::claims::claim_ref(world.package.checker_record(), claim),
            limits: ExactProbLimits {
                max_clock_cap: 2,
                ..Default::default()
            },
        },
        |witness| {
            assert!(witness.paths.is_empty(), "a subsystem witness has no paths");
            let system = world.system();
            let copy_reference = |reference: &filament_exact::ObjectReference| {
                let bounds = fixture_bounds();
                let storage = fixture_storage();
                let universe = filament_exact::UniverseId::construct(
                    reference.universe().root_type().clone(),
                    bounds,
                    storage,
                )
                .expect("fixture universe fits");
                let object_type = reference
                    .object_type()
                    .checked_copy(bounds, storage)
                    .expect("fixture object type fits");
                let object = filament_exact::ObjectId::construct(
                    reference.object().as_str().to_owned(),
                    bounds,
                    storage,
                )
                .expect("fixture object identity fits");
                filament_exact::ObjectReference::construct(
                    universe,
                    object_type,
                    object,
                    bounds,
                    storage,
                )
                .expect("fixture binding fits")
            };
            let scheduler = witness
                .scheduler
                .iter()
                .map(|(state, choice)| {
                    use fsl_replay::ProbabilisticSchedulerChoice;
                    let choice = match choice {
                        ProbabilisticSchedulerChoice::Deterministic(action) => {
                            ProbabilisticSchedulerChoice::Deterministic(action.clone())
                        }
                        ProbabilisticSchedulerChoice::Randomized(distribution) => {
                            ProbabilisticSchedulerChoice::Randomized(
                                distribution
                                    .iter()
                                    .map(|(action, weight)| (action.clone(), weight.fixture_copy()))
                                    .collect(),
                            )
                        }
                    };
                    (state.clone(), choice)
                })
                .collect();
            *captured.borrow_mut() = Some(fsl_replay::ProbabilisticCounterexample {
                item: witness.item.clone(),
                binding: witness.binding.as_ref().map(copy_reference),
                instance: witness.instance.as_ref().map(copy_reference),
                initial: system
                    .clone_state_within(
                        &witness.initial,
                        Default::default(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("fixture state fits"),
                initial_key: witness.initial_key.clone(),
                scheduler,
                paths: Vec::new(),
                subsystem: witness.subsystem.clone(),
            });
        },
        output_limits.value,
    );
    let mut admission = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![item],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut admission,
    )
    .expect("the declared analysis output allowance admits this request")
    .remove(0);
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("the claim settles: {record:#?}"));
    assert!(
        matches!(terminal.value(), TerminalValue::Refuted),
        "{:?}",
        terminal.value()
    );
    captured.into_inner().expect("a refutation has a witness")
}

/// FR-922-AC-15: a mean-policy subsystem replays under free delays but not
/// against a subject whose delays are declared laws. The same witness, with
/// its identity, binding, initial state and `lower` admission intact, is
/// reproduced (so it is `lower`) on the free subject and refused by the delay-class gate of the
/// mean-policy replay on the declared-law subject: the refusal is the plain
/// `Refused`, not a certificate rejection, a limit or a graph error that a
/// later check would give.
#[trace("FR-922-AC-15")]
#[test]
fn qsl4565_a_mean_policy_subsystem_does_not_replay_on_a_declared_law_subject() {
    use fsl_replay::{ProbabilityWitnessError, ProbabilityWitnessReplay};
    // The one operation is never enabled, so the cap-two no-operation oracle
    // applies on both subjects; only the declared law differs.
    let subject = |law: &str| {
        crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("step", &["phase"])]),
            models::PROFILES,
            &format!(
                "{}pre Step using v on M::Call::step {{ false }}\n\
                 post Done using v on M::Call::step {{ true }}\n{law}\n{}",
                crate::timed_world::DENSE,
                every(
                    "MeanTime",
                    "expected elapsed until holds(c.x >= 1 ms) <= 3 ms"
                )
            ),
        )
    };
    let free = subject("");
    let given = subject("delay M::Call::step ~ discrete { 1 ms: 1 };");
    let mut witness = refuting_witness(&free, "MeanTime");
    let exact = ExactProbLimits::default();
    let replay = |world: &World, witness: &fsl_replay::ProbabilisticCounterexample| {
        world
            .checker()
            .replay_witness(&witness.item, witness, &exact, &Cancel::new())
    };
    assert!(
        matches!(
            replay(&free, &witness),
            Ok(ProbabilityWitnessReplay::Reproduced(_))
        ),
        "free control"
    );
    // The identity of a claim names its delay law, so the declared-law
    // subject owns another identity. Carry the same evidence to it under that
    // identity, in the witness and in the document, leaving every other member
    // (binding, initial state, `lower` side, route, scale and values) as it
    // was: only the delay class differs from the control.
    let given_identity = fsl_analyze::analyze::claim_identity(crate::claims::claim_ref(
        given.package.checker_record(),
        "MeanTime",
    ))
    .expect("the declared-law claim has an identity");
    let mut carried: serde_json::Value =
        serde_json::from_slice(witness.subsystem.as_ref().unwrap().as_bytes()).unwrap();
    let base = read_value_bounds_probability_proof_document(
        witness.subsystem.as_ref().unwrap().as_bytes(),
        limits(),
        &Cancel::new(),
    )
    .expect("the control subsystem is a value-bounds document");
    assert_eq!(base.document.document().identity, witness.item);
    carried["identity"] = serde_json::json!({
        "model": given_identity.model().map(|model| model.as_str()),
        "node_id": fsl_foundation::node_wire::node_key_to_json(given_identity.node(), fixture_bounds(), fixture_storage()).expect("fixture identity fits"),
        "ordinal": given_identity.ordinal(),
    });
    witness.item = given_identity;
    witness.subsystem = Some(Box::new(
        fsl_replay::subsystem_from_bytes(
            &serde_json::to_vec(&carried).unwrap(),
            limits(),
            &Cancel::new(),
        )
        .expect("the carried subsystem is admitted"),
    ));
    let refused = replay(&given, &witness);
    assert!(
        matches!(refused, Err(ProbabilityWitnessError::Refused)),
        "{refused:?}"
    );
}

/// The same claim over the free subject is refuted by a replayed chain, the
/// route FR-922-AC-15 keeps for free delays.
#[trace("FR-922-AC-15")]
#[test]
fn qsl4600_free_expected_elapsed_bound_above_the_value_is_refuted_by_chain() {
    let world = declared_delay_world("", ">= 3 ms");
    let answer = routes::exact(&world, "Late");
    assert!(matches!(answer.verdict, Verdict::Refuted(_)), "{answer:?}");
}
