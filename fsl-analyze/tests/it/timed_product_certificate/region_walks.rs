// SPDX-License-Identifier: AGPL-3.0-or-later
//! Nested temporal formulas over strict two-clock region walks (QSL-3470).

use fsl_analyze::analyze::AnalyzeRecord;
use fsl_replay::{ProofBasis, TerminalValue};
use ix_trace_rs::trace;

use super::{settle, PROFILES};
use crate::timed_world::{self, World};

fn outcome(record: &AnalyzeRecord) -> String {
    match record.terminal().map(|terminal| terminal.value()) {
        Some(TerminalValue::Proved {
            basis: ProofBasis::ExactValue { value, .. },
            ..
        }) => format!(
            "proved {}/{}",
            value.value().numerator().as_big(),
            value.value().denominator().as_big()
        ),
        Some(TerminalValue::Proved { .. }) => "proved".to_owned(),
        Some(TerminalValue::Refuted) => "refuted".to_owned(),
        Some(TerminalValue::Failed) => format!("failed: {:?}", record.settlement),
        Some(value) => format!("{value:?}"),
        None => format!("no terminal: {:?}", record.settlement),
    }
}

fn strict_two_clock_subject(claims: &str) -> World {
    let body = format!(
        "{}\
         pre First using v on M::Call::first {{ self.phase = 0 and self.x > 0 ms }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Third using v on M::Call::third {{ self.phase = 1 and self.x < 1 ms and self.y > 1 ms }}\n\
         post ThirdDone using v on M::Call::third {{ self.phase = 2 and self.late = true }}\n\
         time invariant Zeroth when {{ self.phase = 0 }} {{ self.y < 1 ms }}\n\
         time invariant Oneth when {{ self.phase = 1 }} {{ self.x < 1 ms }}\n\
         {claims}",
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

fn time_lock_outcomes(invariant: &str) -> [String; 2] {
    let claims = [("Early", "0 ms, 2 ms"), ("Later", "2 ms, 3 ms")]
        .map(|(name, window)| {
            format!(
                "probabilistic {name} using ev on M over (c: M::Call) under every scheduler \
                 on origin {{ probability >= 0.5 [ always[{window}] holds(not c.late) ] }}\n"
            )
        })
        .concat();
    let body = format!(
        "{}\
         pre Step using v on M::Call::step {{ self.late and not self.late }}\n\
         post Stepped using v on M::Call::step {{ self.late = true }}\n\
         time invariant Stop when {{ true }} {{ {invariant} }}\n\
         {claims}",
        timed_world::DENSE,
    );
    let world = timed_world::world(
        &timed_world::document(&["x"], &[("step", &["late"])]),
        PROFILES,
        &body,
    );
    ["Early", "Later"].map(|claim| outcome(&settle(&world, claim)))
}

/// The origin deadline uses its admitted digital route; later windows use the
/// region route and read a finite time-lock as true for this `always`.
#[trace("FR-921-AC-5", "FR-924-AC-5")]
#[test]
fn always_at_a_time_lock_settles_proved_on_digital_and_region_routes() {
    let observed = ["self.x <= 1 ms", "self.x < 1 ms"].map(time_lock_outcomes);
    assert_eq!(
        observed,
        [
            ["proved 1/1".to_owned(), "proved 1/1".to_owned()],
            ["proved 1/1".to_owned(), "proved 1/1".to_owned()],
        ],
        "the route admission table keeps later windows off digital clocks",
    );
}

/// The region route computes the dense infimum and supremum on the two-clock
/// strict subject. Their values are 1 and 2, neither attained: the endpoint
/// claims fail, and a lower bound of 1.5 fails for the minimizing scheduler.
#[trace("TC-2491", "FR-922-AC-5")]
#[test]
fn expected_elapsed_over_two_clock_regions() {
    let claims = [
        ("High", "<= 2 ms"),
        ("Low", ">= 1 ms"),
        ("AtSupremum", ">= 2 ms"),
        ("AtInfimum", "<= 1 ms"),
        ("Under", "<= 1.5 ms"),
        ("Over", ">= 1.5 ms"),
    ]
    .map(|(name, bound)| {
        format!(
            "probabilistic {name} using inf on M over (c: M::Call) under every scheduler \
                 on origin {{ expected elapsed until holds(c.late) {bound} }}\n"
        )
    })
    .concat();
    let world = strict_two_clock_subject(&claims);
    let observed = ["High", "Low", "AtSupremum", "AtInfimum", "Under", "Over"]
        .map(|claim| outcome(&settle(&world, claim)));
    assert_eq!(
        observed,
        [
            "proved 2/1".to_owned(),
            "proved 1/1".to_owned(),
            "refuted".to_owned(),
            "refuted".to_owned(),
            "refuted".to_owned(),
            "refuted".to_owned(),
        ],
        "the dense infimum 1 ms and supremum 2 ms are both unattained",
    );
}

/// By hand (FSpec FR-416): on every strict two-clock behaviour `third` runs
/// at some `t` in (1, 2) ms (the invariant `x < 1 ms` forces it while its
/// guard holds) and sets `late`, which stays true. At the position of
/// `third`, every position at the same instant has `late`, so
/// `always[0 ms, 0 ms] late` holds there and `eventually[0 ms, 4 ms]` of it
/// holds: the value is 1 on every behaviour. The window monitor reads it on
/// both sides: `>= 0.001` is proved 1 and `<= 0.999` refuted.
#[trace("TC-2491", "FR-922-AC-4", "FR-204-AC-21")]
#[test]
fn nested_formula_over_two_clock_regions() {
    let claims = "probabilistic Min using ev on M over (c: M::Call) under every scheduler \
                  on origin { probability >= 0.001 [ eventually[0 ms, 4 ms] \
                  always[0 ms, 0 ms] holds(c.late) ] }\n\
                  probabilistic Max using ev on M over (c: M::Call) under every scheduler \
                  on origin { probability <= 0.999 [ eventually[0 ms, 4 ms] \
                  always[0 ms, 0 ms] holds(c.late) ] }\n";
    let world = strict_two_clock_subject(claims);
    let observed = ["Min", "Max"].map(|claim| outcome(&settle(&world, claim)));
    assert_eq!(
        observed,
        ["proved 1/1".to_owned(), "refuted".to_owned()],
        "the nested minimum and complementary maximum have their hand values",
    );
}
