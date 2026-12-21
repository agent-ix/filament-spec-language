// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204-AC-38: the checker replays a timed witness path from the delays it
//! states, so a delay the post-keys do not hold is no evidence.
//!
//! `first` takes `phase` to 1 and resets `x`; `third` then takes it to 2 and
//! sets `late`. Nothing is drawn, so every claim below that a run can break is
//! refuted by one path.

use filament_exact::Rational;
use fsl_analyze::analyze::AnalyzeRecord;
use fsl_replay::ProbabilisticCounterexample;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use super::{is_refuted, ratio, settle, settle_witness_tampered, PROFILES};
use crate::timed_world::{self, World};

/// The subject whose `first` has the guard `first` and whose `third` has the
/// guard `third`, with one claim `Claim`.
fn two_steps(first: &str, third: &str, claim: &str) -> World {
    two_steps_with(first, third, "", claim)
}

/// [`two_steps`] with the time invariants `invariants`.
fn two_steps_with(first: &str, third: &str, invariants: &str, claim: &str) -> World {
    let body = format!(
        "{}\
         pre First using v on M::Call::first {{ self.phase = 0 and {first} }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Third using v on M::Call::third {{ self.phase = 1 and {third} }}\n\
         post ThirdDone using v on M::Call::third {{ self.phase = 2 and self.late = true }}\n\
         {invariants}\
         probabilistic Claim using ev on M over (c: M::Call) under every scheduler on origin \
         {{ {claim} }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(
            &["x", "y"],
            &[("first", &["phase", "x"]), ("third", &["phase", "late"])],
        ),
        PROFILES,
        &body,
    )
}

const REACH: &str = "probability <= 0.5 [ eventually[0 ms, 4 ms] holds(c.late) ]";

/// Strict guards: no delay of a run that reaches `late` is a whole number of
/// milliseconds for `first`, and the region route builds the claim.
fn strict() -> World {
    two_steps(
        "self.x > 0 ms and self.x < 1 ms",
        "self.x < 1 ms and self.y > 1 ms",
        REACH,
    )
}

/// Closed guards on digital clocks.
fn closed() -> World {
    two_steps("self.x >= 1 ms", "self.x >= 1 ms", REACH)
}

fn delays(record: &AnalyzeRecord) -> Vec<Rational> {
    record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness")
        .evidence()
        .paths
        .iter()
        .flat_map(|path| path.steps.iter().map(|step| step.elapsed.fixture_copy()))
        .filter(|elapsed| *elapsed != ratio(0, 1))
        .collect()
}

/// Rewrite the first positive delay of every path.
fn first_delay(witness: &mut ProbabilisticCounterexample, to: &dyn Fn(&Rational) -> Rational) {
    for path in &mut witness.paths {
        let step = path
            .steps
            .iter_mut()
            .find(|step| step.elapsed != ratio(0, 1))
            .expect("the path waits");
        step.elapsed = to(&step.elapsed);
    }
}

fn assert_no_evidence(record: &AnalyzeRecord) {
    assert!(!is_refuted(record), "{record:#?}");
    assert!(record.probabilistic_counterexample.is_none(), "{record:#?}");
}

/// The honest region witness waits for delays off the grid of whole
/// milliseconds, each inside its post-key's region, and replays.
#[trace("FR-204-AC-38")]
#[test]
fn a_region_witness_with_an_off_grid_midpoint_delay_replays() {
    let record = settle(&strict(), "Claim");
    assert!(is_refuted(&record), "{record:#?}");
    let delays = delays(&record);
    assert!(
        delays
            .iter()
            .any(|delay| delay.denominator() != ratio(1, 1).denominator()),
        "{delays:?}"
    );
}

/// `first` needs `x < 1 ms`: a first delay of one and a half milliseconds
/// leaves the region its post-key names, and a delay of zero never entered it.
/// The graph prices post-keys alone, so every one of these reaches the run.
#[trace("FR-204-AC-38")]
#[test]
fn a_realised_delay_that_leaves_its_region_fails_replay() {
    let world = strict();
    for stated in [ratio(3, 2), ratio(0, 1), ratio(-1, 2)] {
        let record = settle_witness_tampered(&world, "Claim", move |witness| {
            first_delay(witness, &|_| stated.fixture_copy());
        });
        assert_no_evidence(&record);
    }
}

/// On digital clocks a stated delay off by a millionth is no value the
/// post-key holds, and one off by a whole millisecond is another value.
#[trace("FR-204-AC-38")]
#[test]
fn a_tampered_stated_delay_is_refused_on_digital_clocks() {
    let world = closed();
    let honest = settle(&world, "Claim");
    assert!(is_refuted(&honest), "{honest:#?}");
    for added in [ratio(1, 1_000_000), ratio(1, 1)] {
        let record = settle_witness_tampered(&world, "Claim", move |witness| {
            first_delay(witness, &|delay| fixture_add(delay, &added));
        });
        assert_no_evidence(&record);
    }
}

/// The measure starts after `first`, so the region path runs with an inactive
/// measure clock before it. `third` may follow after any positive delay, so
/// the measure can be below 3 ms on every run and the claim is refuted; with no
/// delay after activation the guard of `third` does not hold.
#[trace("FR-204-AC-38")]
#[test]
fn an_elapsed_region_witness_replays_through_an_inactive_clock() {
    let world = two_steps_with(
        "self.x > 0 ms",
        "self.x > 0 ms",
        "time invariant Early when { self.phase = 0 } { self.y <= 1 ms }\n\
         time invariant Late when { self.phase = 1 } { self.y <= 3 ms }\n",
        "quantile 0.5 of (elapsed from holds(c.phase = 1) until holds(c.late) within 4 ms) \
         >= 3 ms",
    );
    let record = settle(&world, "Claim");
    assert!(is_refuted(&record), "{record:#?}");
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness");
    // `first` waits before the measure is active.
    assert!(witness.evidence().paths.iter().all(|path| path
        .steps
        .first()
        .is_some_and(|step| step.elapsed != ratio(0, 1))));
    let tampered = settle_witness_tampered(&world, "Claim", |witness| {
        for path in &mut witness.paths {
            let last = path
                .steps
                .iter_mut()
                .rev()
                .find(|step| step.elapsed != ratio(0, 1))
                .expect("the path waits");
            last.elapsed = ratio(0, 1);
        }
    });
    assert_no_evidence(&tampered);
}
