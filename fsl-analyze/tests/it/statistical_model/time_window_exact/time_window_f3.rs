// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3683 F3: hand-derived D1 and D2 measures over a timed subject.

use super::*;

fn send(claim: &str) -> crate::timed_world::World {
    window_world(2, Some(10), COSTS, claim)
}

#[trace("TC-709", "FR-204-AC-44")]
#[test]
fn d1a_step_horizon_includes_the_endpoint_position() {
    let (word, value) = exact_settled(&send(
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]",
    ));
    assert_eq!((word.as_str(), value), ("proved", Some(ratio(1, 1))));
}

#[trace("TC-709", "FR-204-AC-44")]
#[test]
fn d1b_step_horizon_censors_before_the_until_predicate() {
    let (word, value) = exact_settled(&send(
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 1 ms <= 2]",
    ));
    assert_eq!((word.as_str(), value), ("refuted", Some(ratio(0, 1))));
}

#[trace("TC-709", "FR-204-AC-44")]
#[test]
fn d1c_step_horizon_fraction_uses_the_position_weights() {
    let (word, value) = exact_settled(&send(
        "mean of (fraction holds(c.phase = 1) over [0, 12 ms] weighted by cost) <= 0.25",
    ));
    assert_eq!((word.as_str(), value), ("refuted", Some(ratio(3, 4))));
}

#[trace("TC-709", "FR-204-AC-45")]
#[test]
fn d2a_timed_quantile_conditions_on_activation() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms) <= 2",
    ));
    assert_eq!((word.as_str(), value), ("proved", Some(ratio(1, 1))));
}

#[trace("TC-709", "FR-204-AC-45")]
#[test]
fn d2b_timed_quantile_treats_censoring_as_infinite() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) <= 5",
    ));
    assert_eq!((word.as_str(), value), ("refuted", Some(ratio(0, 1))));
}

#[trace("TC-709", "FR-204-AC-45")]
#[test]
fn d2c_timed_quantile_is_vacuous_without_activation() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (steps from holds(c.phase = 3) until holds(c.phase = 2) within 12 ms) <= 2",
    ));
    assert_eq!((word.as_str(), value), ("proved", None));
}

#[trace("TC-709", "FR-204-AC-45")]
#[test]
fn d2d_timed_accumulate_quantile_uses_the_weighted_amount() {
    let (word, value) = exact_settled(&send(
        "quantile 0.5 of (accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms) <= 4",
    ));
    assert_eq!((word.as_str(), value), ("proved", Some(ratio(1, 1))));
}
