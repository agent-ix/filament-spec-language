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
        claim("Q", payoff, bound, value.fixture_copy(), value).also_sampled("QS"),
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

// --- QSL-3491: hand rows over a free subject ---------------------------------

/// The free two-step subject of QSL-3324's workload pair: `a` runs at `t` in
/// [0, 1] ms and `b` exactly 2 ms later, so the positions are 0 (phase 0), `t`
/// (phase 1, step `a`, reward 1), `t + 2` (phase 2, step `b`, reward 3) and an
/// idle tail in phase 2. Each claim is `(name, form)` under workload `W`.
fn free_two_step(name: &'static str, forms: &[(&str, &str)], claims: Vec<Claim>) -> Row {
    let mut text = String::from(
        "reward cost on M::Call::a = 1;\n\
         reward cost on M::Call::b = 3;\n",
    );
    for (claim, form) in forms {
        text += &under("W", claim, form);
    }
    text += &phases();
    Row {
        name,
        world: models::workload_pair(false, &text),
        space: Space::new(3, Lock::Frozen),
        claims,
    }
}

/// `accumulate cost` from phase 0 to phase 2. Within 2 ms phase 2 is reached
/// only for `t = 0` (stamp 2): then the measure is 1 + 3 = 4 and the
/// indicator of `<= 4` is 1. For `t > 0` the stamp `t + 2` is past the window,
/// the measure is censored (above every bound) and the indicator is 0.
/// Extrema 0 and 1.
fn free_accumulate_window_two() -> Row {
    let form = "probability >= 0.5 [accumulate cost from holds(c.phase = 0) \
                until holds(c.phase = 2) within 2 ms <= 4]";
    free_two_step(
        "3447-free-accumulate-2ms",
        &[("Q", form)],
        vec![claim(
            "Q",
            Payoff::AccumulateAtMost("P0", "P2", "cost", 2, 4),
            AtLeast(half()),
            zero(),
            one(),
        )],
    )
}

/// Within 3 ms phase 2 is reached for every `t <= 1`, the measure is
/// 1 + 3 = 4 always: `<= 4` has indicator 1 on every behaviour and `<= 3`
/// indicator 0.
fn free_accumulate_window_three() -> Row {
    let form = |bound: i64| {
        format!(
            "[accumulate cost from holds(c.phase = 0) \
             until holds(c.phase = 2) within 3 ms <= {bound}]"
        )
    };
    free_two_step(
        "3447-free-accumulate-3ms",
        &[
            ("Four", &format!("probability >= 0.5 {}", form(4))),
            ("Three", &format!("probability <= 0.5 {}", form(3))),
        ],
        vec![
            claim(
                "Four",
                Payoff::AccumulateAtMost("P0", "P2", "cost", 3, 4),
                AtLeast(half()),
                one(),
                one(),
            ),
            claim(
                "Three",
                Payoff::AccumulateAtMost("P0", "P2", "cost", 3, 3),
                AtMost(half()),
                zero(),
                zero(),
            ),
        ],
    )
}

/// `fraction holds(phase = 1) over [0, 0 ms] weighted by cost`. The window
/// holds the positions stamped 0. For `t = 0` they are position 0 (the step
/// leaving it costs 1) and position 1 (the step leaving it costs 3, phase 1
/// holds): 3 / (1 + 3) = 3/4, at least 1/2. For `t > 0` only position 0 is in
/// it: 0 / 1 = 0. Extrema 0 and 1.
fn free_reward_fraction() -> Row {
    let form = "probability >= 0.5 [fraction holds(c.phase = 1) over [0, 0 ms] \
                weighted by cost >= rational(1, 2)]";
    free_two_step(
        "3447-free-reward-fraction",
        &[("Q", form)],
        vec![claim(
            "Q",
            Payoff::ValueAtLeast(Box::new(Payoff::RewardFraction("P1", "cost", 0)), half()),
            AtLeast(half()),
            zero(),
            one(),
        )],
    )
}

/// `fraction holds(phase = 1) over [0, 2 ms] weighted by delay`. Phase 1
/// holds on [t, t + 2], so within [0, 2] it holds for 2 - t of the 2 ms: the
/// value is (2 - t) / 2, 1 at `t = 0` and 1/2 at `t = 1`, and it is at least
/// 3/4 exactly for `t <= 1/2`. Extrema of the indicator 0 and 1. (Weighting
/// the positions of the window instead gives 1/3 at `t = 0`, 1 of the 3
/// positions.) A free subject with a delay-weighted fraction has no digital
/// route: the region process is unfinished.
fn free_delay_fraction() -> Row {
    let form = "probability >= 0.5 [fraction holds(c.phase = 1) over [0, 2 ms] \
                weighted by delay >= rational(3, 4)]";
    free_two_step(
        "3447-free-delay-fraction",
        &[("Q", form)],
        vec![claim(
            "Q",
            Payoff::ValueAtLeast(Box::new(Payoff::DelayFraction("P1", 2)), ratio(3, 4)),
            AtLeast(half()),
            zero(),
            one(),
        )
        .exact_expects(Expect::RegionUnavailable(
            RegionCause::DelayWeightedFraction,
        ))],
    )
}

#[trace("FSpec-FR-407-AC-23")]
#[test]
fn row_3491_free_accumulate_hand() {
    assert_hand(&free_accumulate_window_two());
    assert_hand(&free_accumulate_window_three());
}

#[trace("FSpec-FR-407-AC-23")]
#[test]
fn row_3491_free_accumulate_routes() {
    assert_routes(&free_accumulate_window_two().exact_route());
    assert_routes(&free_accumulate_window_three().exact_route());
}

#[trace("FSpec-FR-407-AC-22")]
#[test]
fn row_3491_free_reward_fraction_hand() {
    assert_hand(&free_reward_fraction());
}

#[trace("FSpec-FR-407-AC-22")]
#[test]
fn row_3491_free_reward_fraction_routes() {
    assert_routes(&free_reward_fraction().exact_route());
}

#[trace("FSpec-FR-407-AC-19")]
#[test]
fn row_3491_free_delay_fraction_hand() {
    assert_hand(&free_delay_fraction());
}

#[trace("FSpec-FR-421-AC-11")]
#[test]
fn row_3491_free_delay_fraction_routes() {
    assert_routes(&free_delay_fraction().exact_route());
}

// --- QSL-3491: a fraction over a time-lock (FR-407-AC-27) ---------------------

/// `go` runs at 1/2 ms and time stops at 1 ms (`x <= 1 ms` in phase 1). Over
/// `[0, 2 ms]` the lock at 1 comes before the window completes, so the
/// fraction counts 0, weighted by delay or not (FR-407-AC-27), where reading
/// the two recorded positions would give 1/2. Over `[0, 1 ms]` the lock is
/// reached as the window completes: positions 0 and 1/2, phase 1 at one of
/// two: 1/2.
fn locked_fraction() -> Row {
    let text = under(
        "One",
        "Unweighted",
        "mean of (fraction holds(c.phase = 1) over [0, 2 ms]) <= 0.5",
    ) + &under(
        "One",
        "Weighted",
        "mean of (fraction holds(c.phase = 1) over [0, 2 ms] weighted by delay) <= 0.5",
    ) + &under(
        "One",
        "Complete",
        "mean of (fraction holds(c.phase = 1) over [0, 1 ms]) <= 0.5",
    ) + &phases();
    let mut space = Space::new(1, Lock::Frozen);
    space.delays = Some(vec![ratio(1, 2)]);
    space.fixed = vec![("go", ratio(1, 2))];
    Row {
        name: "3491-locked-fraction",
        world: models::lock_after_a_step(&text),
        space,
        claims: vec![
            claim(
                "Unweighted",
                Payoff::Fraction("P1", 2),
                AtMost(half()),
                zero(),
                zero(),
            )
            .exact_expects(Expect::RegionUnavailable(
                RegionCause::UnweightedTimeFraction,
            )),
            claim(
                "Weighted",
                Payoff::DelayFraction("P1", 2),
                AtMost(half()),
                zero(),
                zero(),
            ),
            claim(
                "Complete",
                Payoff::Fraction("P1", 1),
                AtMost(half()),
                half(),
                half(),
            )
            .exact_expects(Expect::RegionUnavailable(
                RegionCause::UnweightedTimeFraction,
            )),
        ],
    }
}

#[trace("FSpec-FR-407-AC-27")]
#[test]
fn row_3491_locked_fraction_hand() {
    assert_hand(&locked_fraction());
}

#[trace("FSpec-FR-407-AC-27")]
#[test]
fn row_3491_locked_fraction_routes() {
    assert_routes(&locked_fraction().exact_route());
}

// --- QSL-3491: long-run fractions (FR-407-AC-31) -----------------------------

/// A run that reaches a time-lock reads 0 even where `P` holds there
/// (FR-407-AC-31): after `go` at 1/2 ms phase 1 holds at the lock at 1 ms,
/// and the long-run fraction is 0.
fn locked_long_run() -> Row {
    let form = "long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 10)";
    let mut space = Space::new(1, Lock::Frozen);
    space.delays = Some(vec![ratio(1, 2)]);
    space.fixed = vec![("go", ratio(1, 2))];
    Row {
        name: "3491-locked-long-run",
        world: models::lock_after_a_step(&(under("One", "Locked", form) + &phases())),
        space,
        claims: vec![claim(
            "Locked",
            Payoff::LongRunDelayFraction("P1"),
            AtLeast(ratio(1, 10)),
            zero(),
            zero(),
        )],
    }
}

/// A constant-true quiescent idle tail reads 1 and a constant-false one 0
/// (FR-407-AC-31), whatever the finite prefix: `send` at 2 ms leaves phase 1
/// forever.
fn idle_tail_long_run() -> Row {
    let text = under(
        "Even",
        "True",
        "long_run_fraction holds(c.phase = 1) weighted by delay >= rational(1, 2)",
    ) + &under(
        "Even",
        "False",
        "long_run_fraction holds(c.phase = 0) weighted by delay >= rational(1, 2)",
    ) + &phases();
    fixed_row(
        "3491-idle-tail-long-run",
        2,
        None,
        &text,
        claim(
            "True",
            Payoff::LongRunDelayFraction("P1"),
            AtLeast(half()),
            one(),
            one(),
        ),
    )
    .with_claim(claim(
        "False",
        Payoff::LongRunDelayFraction("P0"),
        AtLeast(half()),
        zero(),
        zero(),
    ))
}

#[trace("FSpec-FR-407-AC-31")]
#[test]
fn row_3491_long_run_hand() {
    assert_hand(&locked_long_run());
    assert_hand(&idle_tail_long_run());
}

#[trace("FSpec-FR-407-AC-31")]
#[test]
fn row_3491_long_run_routes() {
    assert_routes(&locked_long_run().exact_route());
    assert_routes(&idle_tail_long_run().exact_route());
}

// --- QSL-3491: `expected accumulate` (FR-407) ---------------------------------

/// `expected accumulate cost until holds(phase = 2)`. Every behaviour of the
/// free two-step subject reaches phase 2 after the steps `a` (reward 1) and
/// `b` (reward 3): the sum is 1 + 3 = 4 for every `t`, so the expectation is 4
/// under every scheduler. `<= 4` holds and `<= 3` does not. The FSpec
/// admission table has a digital row for this form over a free subject, but
/// the exact route does not read it over a timed subject yet and stops
/// `unsupported:not-yet-implemented`; the row asserts that stop, not a value.
fn expected_accumulate() -> Row {
    let form = |bound: i64| format!("expected accumulate cost until holds(c.phase = 2) <= {bound}");
    free_two_step(
        "3491-expected-accumulate",
        &[("Holds", &form(4)), ("Fails", &form(3))],
        vec![
            claim(
                "Holds",
                Payoff::ExpectedAccumulate("P0", "P2", "cost"),
                AtMost(whole(4)),
                whole(4),
                whole(4),
            )
            .exact_expects(Expect::Declines("unsupported:not-yet-implemented")),
            claim(
                "Fails",
                Payoff::ExpectedAccumulate("P0", "P2", "cost"),
                AtMost(whole(3)),
                whole(4),
                whole(4),
            )
            .exact_expects(Expect::Declines("unsupported:not-yet-implemented")),
        ],
    )
}

#[trace("FSpec-FR-407-AC-23")]
#[test]
fn row_3491_expected_accumulate_hand() {
    assert_hand(&expected_accumulate());
}

#[trace("FSpec-FR-407-AC-23")]
#[test]
fn row_3491_expected_accumulate_routes() {
    assert_routes(&expected_accumulate().exact_route());
}
