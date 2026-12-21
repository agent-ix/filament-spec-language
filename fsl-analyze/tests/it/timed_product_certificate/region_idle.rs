// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3443: the region product has the idle tail of a quiescent state, so a
//! stutter position can fall in any later region (FR-921, FR-922).
//!
//! Every value here is read off the dense pointwise semantics by hand. The
//! positions are the start, the post-state of `step`, and the stutters of an
//! idle tail. A quiescent state may idle and put a stutter at any later
//! instant, or never put one.

use fsl_analyze::analyze::AnalyzeRecord;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{ProofBasis, TerminalValue};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use super::{settle, settle_witness_tampered, PROFILES};
use crate::timed_world::{self, World};

fn outcome(record: &AnalyzeRecord) -> String {
    match record.terminal().map(|terminal| terminal.value()) {
        Some(TerminalValue::Proved {
            basis: ProofBasis::ExactValue { value, .. },
            ..
        }) => format!("proved {}", value.value().fixture_to_string()),
        Some(TerminalValue::Refuted) => "refuted".to_owned(),
        Some(value) => format!("{value:?}"),
        None => format!("{record:?}"),
    }
}

/// `step` sets `late` and leaves the subject quiescent. It must run by 1 ms.
const FORCED: (&str, &str) = (
    "self.x > 0 ms",
    "time invariant Wait when { not self.late } { self.x <= 1 ms }\n",
);
/// `step` may run strictly between 0 and 1 ms, or never.
const UNFORCED: (&str, &str) = ("self.x > 0 ms and self.x < 1 ms", "");

/// The subject whose `step` has the guard and invariant `subject`, claiming
/// `probability <bound> [ <formula> ]` for each of `claims`.
fn one_step(subject: (&str, &str), claims: &[(String, String, &str)]) -> World {
    let (guard, invariant) = subject;
    let claims = claims
        .iter()
        .map(|(name, bound, formula)| {
            format!(
                "probabilistic {name} using ev on M over (c: M::Call) under every scheduler \
                 on origin {{ probability {bound} [ {formula} ] }}\n"
            )
        })
        .collect::<String>();
    let body = format!(
        "{}\
         pre Step using v on M::Call::step {{ {guard} and not self.late }}\n\
         post Stepped using v on M::Call::step {{ self.late = true }}\n\
         {invariant}\
         {claims}",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("step", &["late", "x"])]),
        PROFILES,
        &body,
    )
}

/// One formula over a subject, with its dense extrema.
struct Dense {
    formula: &'static str,
    minimum: u8,
    maximum: u8,
}

const fn dense(formula: &'static str, minimum: u8, maximum: u8) -> Dense {
    Dense {
        formula,
        minimum,
        maximum,
    }
}

/// `Low` claims `probability >= 0.001` and `High` `probability <= 0.999`. No
/// draw is made, so each extremum is 0 or 1: a minimum of 0 refutes `Low` and
/// a minimum of 1 proves it with that value; a maximum of 1 refutes `High` and
/// a maximum of 0 proves it with that value.
fn assert_extrema(subject: (&str, &str), rows: &[Dense]) {
    let claims = rows
        .iter()
        .enumerate()
        .flat_map(|(index, row)| {
            [
                (format!("Low{index}"), ">= 0.001".to_owned(), row.formula),
                (format!("High{index}"), "<= 0.999".to_owned(), row.formula),
            ]
        })
        .collect::<Vec<_>>();
    let world = one_step(subject, &claims);
    let mut observed = Vec::new();
    let mut expected = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        observed.push((
            row.formula,
            outcome(&settle(&world, &format!("Low{index}"))),
            outcome(&settle(&world, &format!("High{index}"))),
        ));
        expected.push((
            row.formula,
            if row.minimum == 1 {
                "proved 1/1"
            } else {
                "refuted"
            }
            .to_owned(),
            if row.maximum == 0 {
                "proved 0/1"
            } else {
                "refuted"
            }
            .to_owned(),
        ));
    }
    assert_eq!(observed, expected);
}

/// Nothing sets `retried`, so every behaviour, before and after `step`, leaves
/// the claim that waits to see it in [1, 2] ms at 0.
#[test]
fn a_quiescent_undecided_region_state_is_certified() {
    assert_extrema(
        ("self.x > 1 ms", ""),
        &[dense("eventually[1 ms, 2 ms] holds(c.retried)", 0, 0)],
    );
}

/// `step` before 1 ms leaves the subject quiescent with `late` true, and an
/// idle position in [2, 3] ms then reads it: the minimum is 0. Never taking
/// `step`, or observing nothing, gives the maximum 1.
#[test]
fn an_idle_position_in_a_later_region_decides_the_window() {
    assert_extrema(
        ("self.x < 1 ms", ""),
        &[dense("always[2 ms, 3 ms] holds(not c.late)", 0, 1)],
    );
}

/// `late` is true from `step`, by 1 ms, so every position in a window from
/// 2 ms reads it true. A scheduler chooses whether there is such a position:
/// `eventually` and `until` need one, and `always` holds without one.
#[test]
fn the_forced_subject_reads_idle_positions_in_its_window() {
    assert_extrema(
        FORCED,
        &[
            dense("always[2 ms, 3 ms] holds(not c.late)", 0, 1),
            dense("always[2 ms, 3 ms] holds(false)", 0, 1),
            dense("eventually[2 ms, 3 ms] holds(c.late)", 0, 1),
            dense("eventually[2 ms, 3 ms] holds(true)", 0, 1),
            dense("holds(true) until[2 ms, 3 ms] holds(c.late)", 0, 1),
            dense("always[2 ms, 3 ms] holds(c.late)", 1, 1),
            dense("eventually[2 ms, 3 ms] holds(not c.late)", 0, 0),
        ],
    );
}

/// With `step` optional, `late` at a position from 2 ms is the scheduler's
/// choice, and so is having a position there.
#[test]
fn the_unforced_subject_reads_idle_positions_in_its_window() {
    assert_extrema(
        UNFORCED,
        &[
            dense("always[2 ms, 3 ms] holds(c.late)", 0, 1),
            dense("always[2 ms, 3 ms] holds(false)", 0, 1),
            dense("eventually[2 ms, 3 ms] holds(c.late)", 0, 1),
            dense("eventually[2 ms, 3 ms] holds(not c.late)", 0, 1),
            dense("eventually[2 ms, 3 ms] holds(true)", 0, 1),
            dense("holds(true) until[2 ms, 3 ms] holds(c.late)", 0, 1),
        ],
    );
}

/// Windows that end at, start at or are the region point 3 ms (the exact
/// route refuses a half-open window, `TimedFormShape`, so the open end is not
/// pinned here). `late` is true from `step`, by 1 ms. One stutter at the point
/// is a position of a closed window ending there and of the punctual window,
/// and a scheduler may put none there: `eventually` needs one and `always`
/// holds without one.
#[test]
fn a_window_ending_at_a_region_point_is_decided() {
    assert_extrema(
        FORCED,
        &[
            dense("always[2 ms, 3 ms] holds(not c.late)", 0, 1),
            dense("eventually[3 ms, 3 ms] holds(c.late)", 0, 1),
            dense("always[3 ms, 3 ms] holds(c.late)", 1, 1),
            dense("eventually[3 ms, 4 ms] holds(c.late)", 0, 1),
            dense("eventually[3 ms, 3 ms] holds(not c.late)", 0, 0),
        ],
    );
}

/// The verdicts of the ticket's own claims, as it states them: with a minimum
/// of 0 and a maximum of 1, each threshold of one half is refuted.
#[test]
fn the_tickets_claims_are_refuted() {
    let claim = |name: &str, bound: &str, formula: &'static str| {
        (name.to_owned(), bound.to_owned(), formula)
    };
    let forced = [
        claim("A", ">= 0.5", "always[2 ms, 3 ms] holds(not c.late)"),
        claim("B", ">= 0.5", "always[2 ms, 3 ms] holds(false)"),
        claim("C", "<= 0.5", "eventually[2 ms, 3 ms] holds(c.late)"),
        claim("D", "<= 0.5", "eventually[2 ms, 3 ms] holds(true)"),
        claim("E", "<= 0.5", "holds(true) until[2 ms, 3 ms] holds(c.late)"),
    ];
    let unforced = [
        claim("A", ">= 0.5", "always[2 ms, 3 ms] holds(c.late)"),
        claim("B", ">= 0.5", "always[2 ms, 3 ms] holds(false)"),
        claim("C", "<= 0.5", "eventually[2 ms, 3 ms] holds(c.late)"),
        claim("D", "<= 0.5", "eventually[2 ms, 3 ms] holds(not c.late)"),
        claim("E", "<= 0.5", "eventually[2 ms, 3 ms] holds(true)"),
        claim("F", "<= 0.5", "holds(true) until[2 ms, 3 ms] holds(c.late)"),
    ];
    for (subject, claims) in [(FORCED, &forced[..]), (UNFORCED, &unforced[..])] {
        let world = one_step(subject, claims);
        let observed = claims
            .iter()
            .map(|(name, _, formula)| (*formula, outcome(&settle(&world, name))))
            .collect::<Vec<_>>();
        let expected = claims
            .iter()
            .map(|(_, _, formula)| (*formula, "refuted".to_owned()))
            .collect::<Vec<_>>();
        assert_eq!(observed, expected);
    }
}

/// FR-196-AC-22: the producer and the checker read one rule for which claims
/// are plain deadline monitors. A claim the producer takes as plain must get
/// the checker's plain-LCD scale and tail rule, and one it does not must keep
/// the grid walk; a one-sided change makes the certificate rejected, which
/// settles `Inconclusive` instead of a verdict. A plain window, an `until` and
/// a window opening later, each on both sides. The nested `always[0, 4]
/// eventually[2, 2] late` is read by FR-196's window monitor on both sides.
/// By hand (FSpec FR-416): position 0 at 0 ms needs a position at exactly
/// 2 ms with `late`; a scheduler that puts no stutter there gives 0, and one
/// that runs `step` at `t` in (0, 1) and stutters at 2, `t + 2`, 4, `t + 4`
/// and 6 ms gives 1. Minimum 0 and maximum 1: `>= 0.001` and `<= 0.999` are
/// both refuted.
#[trace("FR-196-AC-22", "FR-204-AC-21")]
#[test]
fn plain_and_non_plain_claims_are_certified_by_the_matching_checker_rule() {
    let formulas = [
        "eventually[0 ms, 3 ms] holds(c.late)",
        "always[0 ms, 3 ms] holds(not c.late)",
        "holds(not c.late) until[0 ms, 3 ms] holds(c.late)",
        "eventually[1 ms, 2 ms] holds(c.late)",
        "always[2 ms, 3 ms] holds(not c.late)",
    ];
    let nested = "always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(c.late)";
    let claims = formulas
        .iter()
        .enumerate()
        .flat_map(|(index, formula)| {
            [
                (format!("Low{index}"), ">= 0.001".to_owned(), *formula),
                (format!("High{index}"), "<= 0.999".to_owned(), *formula),
            ]
        })
        .chain([
            ("LowNested".to_owned(), ">= 0.001".to_owned(), nested),
            ("HighNested".to_owned(), "<= 0.999".to_owned(), nested),
        ])
        .collect::<Vec<_>>();
    let world = one_step(UNFORCED, &claims);
    for (index, formula) in formulas.iter().enumerate() {
        for side in ["Low", "High"] {
            let settled = outcome(&settle(&world, &format!("{side}{index}")));
            assert!(
                settled == "refuted" || settled.starts_with("proved "),
                "{side} {formula}: {settled}"
            );
        }
    }
    for side in ["Low", "High"] {
        let settled = outcome(&settle(&world, &format!("{side}Nested")));
        assert_eq!(settled, "refuted", "{side} {nested}");
    }
}

/// The witness of `High` rewritten as the one-step path through the idle
/// tail: the scheduler takes `EnterIdleTail` at the initial state, whose
/// post-key is the initial key at `tail` `"idle-entry"`.
fn through_the_tail(
    system: &ModelSystem<'_>,
    witness: &mut fsl_replay::ProbabilisticCounterexample,
) {
    let mut key: serde_json::Value =
        serde_json::from_slice(witness.initial_key.as_bytes()).expect("a key");
    key[4][1][6] = serde_json::json!("idle-entry");
    let post_key = fsl_replay::ProbabilityProductKey::from_canonical_bytes(
        serde_json::to_vec(&key).expect("bytes"),
    );
    let mut step = super::witness_run::copy_step(system, &witness.paths[0].steps[0]);
    step.choice = fsl_replay::ProductAction::EnterIdleTail;
    step.post = witness.initial.clone();
    step.post_key = post_key;
    step.elapsed = fixture_rational(0_i64, 1_i64);
    witness.scheduler = vec![(
        witness.initial_key.clone(),
        fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
            fsl_replay::ProductAction::EnterIdleTail,
        ),
    )];
    witness.paths = vec![fsl_replay::ProbabilityWitnessPath { steps: vec![step] }];
}

/// FR-196-AC-22, FR-202 "Region bounded-window replay": the maximum of a plain
/// `always` over a quiescent strict subject is 1. A witness whose one path is
/// the idle-tail entry from the quiescent initial state refutes `<= 0.5`: the
/// reader accepts `EnterIdleTail` there and values its decided entry state.
#[trace("FR-196-AC-22")]
#[test]
fn a_refutation_through_the_idle_tail_replays() {
    let claims = [(
        "High".to_owned(),
        "<= 0.5".to_owned(),
        "always[0 ms, 3 ms] holds(not c.late)",
    )];
    let world = one_step(UNFORCED, &claims);
    let system = world.system();
    let record =
        settle_witness_tampered(&world, "High", |witness| through_the_tail(&system, witness));
    assert_eq!(outcome(&record), "refuted");
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness");
    assert!(witness.evidence().paths.iter().any(|path| path
        .steps
        .iter()
        .any(|step| matches!(step.choice, fsl_replay::ProductAction::EnterIdleTail))));
}

/// The same path with the entry's post-key not at `"idle-entry"` is not an
/// idle-tail step and is refused: the claim is not reported refuted by it.
#[trace("FR-196-AC-22")]
#[test]
fn a_tail_step_that_does_not_reach_the_idle_entry_key_is_refused() {
    let claims = [(
        "High".to_owned(),
        "<= 0.5".to_owned(),
        "always[0 ms, 3 ms] holds(not c.late)",
    )];
    let world = one_step(UNFORCED, &claims);
    let system = world.system();
    let record = settle_witness_tampered(&world, "High", |witness| {
        through_the_tail(&system, witness);
        witness.paths[0].steps[0].post_key = witness.initial_key.clone();
    });
    assert_ne!(
        record
            .probabilistic_counterexample
            .as_ref()
            .map(|witness| witness.evidence().paths.len()),
        Some(1),
        "{}",
        outcome(&record)
    );
}

/// A window that starts at 0 and has an open end is a window formula, not a
/// plain deadline (FR-204 "Form shapes"), on the checker as on the producer.
/// Hand rows over the unforced subject, whose `step` runs strictly between 0
/// and 1 ms or never: `step` at 1/2 ms sets `late` at a position inside
/// `[0, 1)` and inside `(0, 1)`, so the maximum is 1; never taking `step`
/// leaves `late` false at every position, so the minimum is 0. Before the
/// checker read the closed ends of a plain window it settled these claims
/// without a certificate.
#[trace("FR-204-AC-21")]
#[test]
fn an_open_window_starting_at_zero_is_decided_over_the_window_monitor() {
    assert_extrema(
        UNFORCED,
        &[
            dense("eventually[0 ms, 1 ms) holds(c.late)", 0, 1),
            dense("eventually(0 ms, 1 ms) holds(c.late)", 0, 1),
        ],
    );
}
