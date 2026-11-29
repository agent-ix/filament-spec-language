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

/// On every strict two-clock behavior `late` is reached in (1, 2) ms and
/// remains true; the nested region minimum is therefore exactly one.
#[trace("TC-2491", "FR-922-AC-4")]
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
        "the nested minimum and complementary maximum have their expected settlements",
    );
}
