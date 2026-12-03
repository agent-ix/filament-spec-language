// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete reward and delay readings of the two-step Send corpus model.

use super::*;

/// Send at 2 ms costs 1, reply at 12 ms costs 3. The same actual steps
/// supply incoming accumulate rewards and outgoing fraction weights.
fn rewarded(name: &'static str, form: &str, payoff: Payoff, bound: Bound, value: Rational) -> Row {
    fixed_row(
        name,
        2,
        Some(10),
        &(String::from(
            "reward cost on M::Call::send = 1;\n\
                       reward cost on M::Call::reply = 3;\n",
        ) + &pair("Q", form)
            + &phases()),
        claim("Q", payoff, bound, value.clone(), value).also_sampled("QS"),
    )
}

fn accumulate(bound: i64) -> Row {
    let form = format!(
        "probability >= 0.5 [accumulate cost from holds(c.phase = 0) \
         until holds(c.phase = 2) within 12 ms <= {bound}]"
    );
    rewarded(
        "3447-accumulate",
        &form,
        Payoff::AccumulateAtMost("P0", "P2", "cost", 12, bound),
        AtLeast(half()),
        if bound == 4 { one() } else { zero() },
    )
}

/// Starting the time window at the first P1 position (2 ms) instead of
/// activation (0 ms) would wrongly include the reply at 12 ms.
fn censored_accumulate() -> Row {
    rewarded(
        "3447-accumulate-censored",
        "probability >= 0.5 [accumulate cost from holds(c.phase = 1) \
         until holds(c.phase = 2) within 11 ms <= 5]",
        Payoff::AccumulateAtMost("P1", "P2", "cost", 11, 5),
        AtLeast(half()),
        zero(),
    )
}

fn reward_fraction(comparison: &str, bound: Rational) -> Row {
    // The window contains positions 0 and 2, whose outgoing costs are
    // respectively 1 and 3. The reply's landing at 12 is outside it.
    rewarded(
        "3447-reward-fraction",
        &format!(
            "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= {comparison}"
        ),
        Payoff::RewardFraction("P1", "cost", 5),
        AtMost(bound),
        ratio(3, 4),
    )
}

fn delay_fraction(comparison: &str, bound: Rational) -> Row {
    // Phase 0 occupies [0,2); phase 1 occupies [2,5] in this window.
    // Counting positions instead would give 1/2, not 3/5.
    rewarded(
        "3447-delay-fraction",
        &format!("mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by delay) <= {comparison}"),
        Payoff::DelayFraction("P1", 5),
        AtMost(bound),
        ratio(3, 5),
    )
}

#[trace("FSpec-FR-407-AC-23", "FSpec-FR-421-AC-16", "FSpec-FR-421-AC-17")]
#[test]
fn row_3447_accumulate_concrete_rewards_hand() {
    // Both sides catch loss of a reward or charging the activating position.
    assert_hand(&accumulate(4));
    assert_hand(&accumulate(3));
    assert_hand(&censored_accumulate());
}

#[trace("FSpec-FR-407-AC-23", "FSpec-FR-421-AC-16", "FSpec-FR-421-AC-17")]
#[test]
fn row_3447_accumulate_concrete_rewards_routes() {
    assert_routes(&accumulate(4));
    assert_routes(&accumulate(3));
    assert_routes(&censored_accumulate());
}

#[trace("FSpec-FR-407-AC-22")]
#[test]
fn row_3447_reward_fraction_concrete_rewards_hand() {
    assert_hand(&reward_fraction("0.25", ratio(1, 4)));
}

#[trace("FSpec-FR-407-AC-22", "FSpec-FR-421-AC-15", "FR-254-AC-5")]
#[test]
fn row_3447_reward_fraction_concrete_rewards_routes() {
    assert_routes(&reward_fraction("0.25", ratio(1, 4)));
    // A true boundary also requires the exact proof to state 3/4;
    // the false side alone carries no numerical proof value.
    assert_routes(&reward_fraction("0.75", ratio(3, 4)).exact_route());
}

#[trace("FSpec-FR-407-AC-20", "FSpec-FR-725-AC-23")]
#[test]
fn row_3447_delay_fraction_concrete_stamps_hand() {
    assert_hand(&delay_fraction("0.5", half()));
}

#[trace("FSpec-FR-407-AC-20", "FSpec-FR-725-AC-23", "FR-204-AC-59")]
#[test]
fn row_3447_delay_fraction_concrete_stamps_routes() {
    assert_routes(&delay_fraction("0.5", half()));
    assert_routes(&delay_fraction("0.6", ratio(3, 5)).exact_route());
}
