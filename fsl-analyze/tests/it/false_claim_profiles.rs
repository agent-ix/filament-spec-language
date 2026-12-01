// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 false-claim corpus entries for the remaining EN-5 proof profiles
//! of the Routes table (QSL-3550): R-2 to R-10. Each test names a model whose
//! true value is derived by hand in its doc (the reference covers none of
//! these routes in full), proves a true neighbour claim, writes that
//! self-consistent certificate for a false claim over the same product
//! (only the claim's name and bound are changed), and asserts that the
//! in-process check entry rejects it with the semantic rule
//! `ThresholdMissed`, a bound the certificate's initial value misses, and
//! that analysis never settles the false claim `proved`.

use crate::prob_world::{self, Model, World};
use crate::probability_forgery_support::{
    accepted, check, never_proved, proof, rejected_rule, retarget,
};
use fsl_replay::ProbabilityCertificateRule;
use ix_trace_rs::trace;

const PROFILE: &str = "filament.probability-objective/";

/// `truth` is proved under `profile` and its certificate accepted; that
/// certificate written for `falsity` is rejected `ThresholdMissed`, and
/// analysis never proves `falsity`.
fn forged_from_the_true_neighbour(
    world: &World,
    profile: &str,
    truth: &str,
    falsity: &str,
    bounds: (&str, &str),
) {
    let document = proof(world, truth);
    assert_eq!(
        document["objective"]["profile"],
        format!("{PROFILE}{profile}/v1"),
        "{truth} is certified under the route's profile"
    );
    assert!(accepted(&check(world, truth, &document)), "{truth}");
    let forged = retarget(&document, &[(truth, falsity), bounds]);
    assert_ne!(forged["identity"], document["identity"]);
    let checked = check(world, falsity, &forged);
    assert_eq!(
        rejected_rule(&checked),
        Some(ProbabilityCertificateRule::ThresholdMissed),
        "{falsity}: {checked:?}"
    );
    assert!(never_proved(world, falsity), "{falsity} is never proved");
}

/// `model` with the claims `extra` appended to its declarations.
fn with_claims(mut model: Model, extra: &str) -> Model {
    model.body.push_str(extra);
    model
}

/// R-2, `state-predicate/v1`: `holds(m.attempts <= 2) until holds(m.delivered)`
/// over every scheduler on the `Link`.
///
/// Hand derivation: `attempts <= 2` always holds, so the until is "delivered
/// eventually". A send is lost with 1/10 (`a`) or 1/5 (`b`) and the link
/// stops after two sends, so the least mass over schedulers is `1 - (1/5)^2
/// = 24/25 = 0.96`: at least 0.95 holds and at least 0.97 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r2_a_state_predicate_until_above_its_hand_minimum_is_rejected_threshold_missed() {
    let world = World::new(&prob_world::link(
        "probabilistic TrueUntil using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.95 [ holds(m.attempts <= 2) until holds(m.delivered) ] }\n\
         probabilistic FalseUntil using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.97 [ holds(m.attempts <= 2) until holds(m.delivered) ] }\n",
    ));
    forged_from_the_true_neighbour(
        &world,
        "state-predicate",
        "TrueUntil",
        "FalseUntil",
        ("19/20", "97/100"),
    );
}

/// R-3, `expected-reward/v1`: the expected `cost` accumulated on the `Link`
/// under `Even` until delivered or two attempts.
///
/// Hand derivation: the first send costs 1; with probability `1/2 * 1/10 +
/// 1/2 * 1/5 = 3/20` it is lost, and then a second send costs 1 more, after
/// which the link stops. The expected cost is `1 + 3/20 = 23/20`: at most
/// 6/5 holds and at most 11/10 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r3_an_expected_cost_below_its_hand_value_is_rejected_threshold_missed() {
    let world = World::new(&prob_world::link(
        "probabilistic TrueCost using inf on M over (m: M::Msg) under Even on origin { expected accumulate cost until holds(m.delivered or m.attempts = 2) <= rational(6, 5) }\n\
         probabilistic FalseCost using inf on M over (m: M::Msg) under Even on origin { expected accumulate cost until holds(m.delivered or m.attempts = 2) <= rational(11, 10) }\n",
    ));
    forged_from_the_true_neighbour(
        &world,
        "expected-reward",
        "TrueCost",
        "FalseCost",
        ("6/5", "11/10"),
    );
}

/// R-4, `dtmc-expected-reward/v1`: the cyclic reward model, `step` costing 1
/// from phase 0 and ending the cost at phase 1 with probability 1/2 each.
///
/// Hand derivation: from phase 0 only `step` is enabled; it reaches phase 1
/// with 1/2 and otherwise stays, so the steps taken are geometric with mean
/// 2, each costing 1 (the cost of `after`, 100, is paid only after the
/// target and is not accumulated): the expected cost is 2. At most 5/2 holds
/// and at most 3/2 is false (the tests use those two bounds; the value 2 is
/// below the first and above the second).
#[trace("FR-1051-AC-16")]
#[test]
fn r4_a_cyclic_expected_cost_below_its_hand_value_is_rejected_threshold_missed() {
    let model =
        crate::cyclic_reward_certificate::model("1", 0, "x.phase = 1", "<= rational(5,2)", true);
    let model = with_claims(
        model,
        "probabilistic FalseCost using inf on M over (x: M::Item) under Even on origin { expected accumulate cost until holds(x.phase = 1) <= rational(3,2) }\n",
    );
    forged_from_the_true_neighbour(
        &World::new(&model),
        "dtmc-expected-reward",
        "Cost",
        "FalseCost",
        ("5/2", "3/2"),
    );
}

/// The cyclic state model with its single action `a` (`with_b` false) or its
/// two, `a` and `b` (`with_b` true), and the claims `claims`.
fn cyclic_world(with_b: bool, claims: &str) -> World {
    World::new(&crate::cyclic_state_certificate::model(with_b, claims))
}

fn claims_over(event: &str, truth: &str, falsity: &str) -> String {
    crate::cyclic_state_certificate::claim("Holding", truth, event)
        + &crate::cyclic_state_certificate::claim("Failing", falsity, event)
}

/// R-5, `cyclic-dtmc-eventual/v1`: from phase 0 the only action `a` stays
/// with 1/2, goes to the 1-3 cycle with 1/5 and to the terminal phase 2 with
/// 3/10; phase 2 is reached eventually.
///
/// Hand derivation: the probability of reaching phase 2 is
/// `(3/10) / (1 - 1/2) = 3/5` (the cycle never reaches 2): at least 3/5
/// holds and at least 7/10 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r5_a_cyclic_eventual_above_its_hand_value_is_rejected_threshold_missed() {
    let event = "eventually holds(x.phase = 2)";
    let world = cyclic_world(
        false,
        &claims_over(event, ">= rational(3,5)", ">= rational(7,10)"),
    );
    forged_from_the_true_neighbour(
        &world,
        "cyclic-dtmc-eventual",
        "Holding",
        "Failing",
        ("3/5", "7/10"),
    );
}

/// R-6, `cyclic-mdp-eventual/v1`: the same model with the second action `b`
/// at phase 0, which stays with 1/2, goes to the cycle with 2/5 and to
/// phase 2 with 1/10.
///
/// Hand derivation: the mass of reaching phase 2 is `3/5` under `a` and
/// `(1/10) / (1/2) = 1/5` under `b`, and a scheduler can only choose between
/// them at phase 0 (the cycle cannot reach 2), so the least mass over every
/// scheduler is 1/5: at least 1/5 holds and at least 1/4 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r6_a_cyclic_mdp_eventual_above_its_hand_minimum_is_rejected_threshold_missed() {
    let event = "eventually holds(x.phase = 2)";
    let world = cyclic_world(
        true,
        &claims_over(event, ">= rational(1,5)", ">= rational(1,4)"),
    );
    forged_from_the_true_neighbour(
        &world,
        "cyclic-mdp-eventual",
        "Holding",
        "Failing",
        ("1/5", "1/4"),
    );
}

/// R-7, `cyclic-dtmc-state-predicate/v1`: the R-5 model with the claim
/// `holds(x.phase <= 3) until holds(x.phase = 2)`.
///
/// Hand derivation: `phase <= 3` always holds, so the until is the
/// eventually of R-5: `3/5`. At least 3/5 holds and at least 7/10 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r7_a_cyclic_state_predicate_above_its_hand_value_is_rejected_threshold_missed() {
    let world = cyclic_world(
        false,
        &claims_over(
            crate::cyclic_state_certificate::UNTIL,
            ">= rational(3,5)",
            ">= rational(7,10)",
        ),
    );
    forged_from_the_true_neighbour(
        &world,
        "cyclic-dtmc-state-predicate",
        "Holding",
        "Failing",
        ("3/5", "7/10"),
    );
}

/// R-8, `cyclic-mdp-state-predicate/v1`: the R-6 model with the claim
/// `always holds(x.phase <= 1 or x.phase = 3)`.
///
/// Hand derivation: the always fails on reaching phase 2 and holds forever
/// on staying at 0 (`<= 1`) or entering the 1-3 cycle. Staying at 0 forever
/// has probability 0, so the mass is the chance of entering the cycle before
/// phase 2: `(1/5) / (1/2) = 2/5` under `a` and `(2/5) / (1/2) = 4/5` under
/// `b`. The least over every scheduler is 2/5: at least 2/5 holds and at
/// least 1/2 is false.
#[trace("FR-1051-AC-16")]
#[test]
fn r8_a_cyclic_mdp_always_above_its_hand_minimum_is_rejected_threshold_missed() {
    let world = cyclic_world(
        true,
        &claims_over(
            crate::cyclic_state_certificate::ALWAYS,
            ">= rational(2,5)",
            ">= rational(1,2)",
        ),
    );
    forged_from_the_true_neighbour(
        &world,
        "cyclic-mdp-state-predicate",
        "Holding",
        "Failing",
        ("2/5", "1/2"),
    );
}

/// R-9, `cyclic-mdp-expected-reward/v1`: at phase 0 `a` moves to phase 1
/// costing 1, and `b` costs 2 and moves to phase 1 with 1/2, else stays.
///
/// Hand derivation: the cost to phase 1 is 1 under `a` and `2 * 2 = 4` under
/// `b` (geometric steps with mean 2); a scheduler cannot take the 100-cost
/// `after` before phase 1. The greatest expected cost over every scheduler
/// is 4: at most 9/2 holds and at most 7/2 is false (the value 4 is below the
/// first and above the second).
#[trace("FR-1051-AC-16")]
#[test]
fn r9_a_cyclic_mdp_expected_cost_below_its_hand_maximum_is_rejected_threshold_missed() {
    let model =
        crate::cyclic_mdp_reward_certificate::model(0, "x.phase = 1", "<= rational(9,2)", false);
    let model = with_claims(
        model,
        "probabilistic FalseCost using inf on M over (x: M::Item) under every scheduler on origin { expected accumulate cost until holds(x.phase = 1) <= rational(7,2) }\n",
    );
    forged_from_the_true_neighbour(
        &World::new(&model),
        "cyclic-mdp-expected-reward",
        "Cost",
        "FalseCost",
        ("9/2", "7/2"),
    );
}

/// R-10, `bounded-fair-eventual/v1`: delivery within two steps on the `Link`
/// over every scheduler that is weakly fair to `send_a` and strongly fair to
/// each `send_b`.
///
/// Hand derivation: every run ends within two sends (delivered, or two
/// attempts, both terminal), so fairness, which constrains only infinite
/// runs, excludes no scheduler. The least delivery mass is `1 - (1/5)^2 =
/// 24/25`, taking `send_b` twice: at least 0.95 holds and at least 0.97 is
/// false.
#[trace("FR-1051-AC-16")]
#[test]
fn r10_a_bounded_fair_eventual_above_its_hand_minimum_is_rejected_threshold_missed() {
    let world = World::new(&prob_world::link(
        "probabilistic TrueFair using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a fair strong each Msg::send_b on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n\
         probabilistic FalseFair using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a fair strong each Msg::send_b on origin { probability >= 0.97 [ eventually[0,2] holds(m.delivered) ] }\n",
    ));
    forged_from_the_true_neighbour(
        &world,
        "bounded-fair-eventual",
        "TrueFair",
        "FalseFair",
        ("19/20", "97/100"),
    );
}
