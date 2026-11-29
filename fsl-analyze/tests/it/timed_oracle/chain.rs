// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-922-AC-6 and FR-922-AC-7: the checker rebuilds a refuting chain of an
//! expected-elapsed claim from the stated delays, solves its value itself and
//! refuses a chain that does not replay.
//!
//! Hand values, from FR-922 and the retry loop of `models::retry_loop`: one
//! attempt delay `t` in (1, 2) ms, a half chance of delivery and a half chance
//! of a reset, so the expected elapsed time is `E = t + E/2 = 2t`. `t = 49/25`
//! gives `98/25` ms, above 3.9 ms; `t = 3/2` gives 3 ms, below it.

use filament_exact::{Cancel, Integer, Rational};
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay::{
    check_timed_chain_refutation, write_probability_certificate, ChainRefusal,
    ProbabilityCertificateDocument, ProbabilityDocumentError, ProbabilityObjective, TimedChain,
    TimedChainBranch, TimedChainState, TimedProbabilityForm, TimedProbabilityObjective,
};
use ix_trace_rs::trace;

use super::models::{self, every};

use crate::timed_world::World;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).expect("nonzero")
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
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let start = timed.initial().remove(0);
    let delayed = timed
        .delay(&start, delay)
        .expect("reads")
        .expect("admitted");
    let start_key = timed.state_key(&start).expect("key").hex();
    let goal_key = timed
        .steps(&delayed)
        .expect("steps")
        .into_iter()
        .map(|(_, post)| timed.state_key(&post).expect("key").hex())
        .find(|key| *key != start_key)
        .expect("a delivering draw");
    TimedChain {
        initial: 0,
        value,
        states: vec![
            TimedChainState {
                state: start_key,
                delay: delay.clone(),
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
    let system = world.system();
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("Late")
        .expect("the claim checks");
    let identity = fsl_replay::probabilistic_claim_identity(claim).expect("an identity");
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let route = fsl_replay::probability_certificate::timed_certificate_route(
        &system,
        claim,
        limits(),
        &Cancel::new(),
    )
    .expect("the table admits the claim");
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: identity.clone(),
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization,
        timed: Some(TimedProbabilityObjective {
            route,
            unit: timed.source().unit_node.clone(),
            // The plain LCD: 3.9 ms has denominator 10.
            scale: 10,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: Some(chain),
        }),
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let bytes = write_probability_certificate(&document, limits(), &Cancel::new())
        .map_err(|error| panic!("the document writes: {error:?}"))
        .expect("written");
    check_timed_chain_refutation(
        &system,
        world.package.graph().probabilistic_model().claims(),
        &identity,
        &bytes,
        limits(),
        &Cancel::new(),
        None,
    )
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

#[trace("FR-922-AC-7")]
#[test]
fn a_delay_the_invariant_forbids_fails_the_replay() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let chain = chain_of(&world, &ratio(49, 25), ratio(98, 25));
    let mut outside = chain.clone();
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
    let goal = chain.states[1].clone();
    // Past the shared document limits' state count.
    for index in 0..=limits().states {
        let mut extra = goal.clone();
        extra.state = format!("{index:x}");
        chain.states.push(extra);
    }
    let cause = refused(verdict(&world, ProbabilityObjective::Maximum, chain));
    assert_eq!(cause, ChainRefusal::LimitReached);
}

#[trace("FR-922-AC-7")]
#[test]
fn a_chain_document_is_not_a_value_certificate() {
    let world = models::retry_loop(&claim("<= 3.9 ms"));
    let system = world.system();
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("Late")
        .expect("the claim checks");
    let identity = fsl_replay::probabilistic_claim_identity(claim).expect("an identity");
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let route = fsl_replay::probability_certificate::timed_certificate_route(
        &system,
        claim,
        limits(),
        &Cancel::new(),
    )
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
            unit: timed.source().unit_node.clone(),
            scale: 10,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: Some(chain_of(&world, &ratio(49, 25), ratio(98, 25))),
        }),
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let bytes = write_probability_certificate(&document, limits(), &Cancel::new()).expect("writes");
    let result = fsl_replay::check_probability_certificate_document(
        &system,
        world.package.graph().probabilistic_model().claims(),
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
        accounting: fsl_replay::AccountingLimits::default().0,
    }
}
