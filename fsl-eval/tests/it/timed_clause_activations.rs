// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original timed-clause activation selection over transient lasso copies.

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::Meter;
use fsl_eval::temporal::{
    evaluate_timed_clause, AtomReading, CaptureReading, LetterStop, TemporalLetters,
    TemporalOutcome, TemporalPosition, TimedTrace,
};
use ix_trace_rs::trace;

use super::{ms, timed_on, SCALAR_LIMITS_UNLIMITED};

/// Level is zero initially and one throughout the final-state tail. Captures
/// read that original level at activation, and atoms compare it with the
/// fixed value rather than replacing the past with the activating state.
struct TailLetters {
    captured: Option<bool>,
    fixed: Vec<u64>,
    captured_clause: bool,
}

impl TemporalLetters for TailLetters {
    fn atom(
        &mut self,
        _atom: FormulaNodeId,
        position: TemporalPosition,
        _meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let expected = if self.captured_clause {
            self.captured
                .expect("each capture is fixed before body evaluation")
        } else {
            true
        };
        Ok(if (position.index() > 0) == expected {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        _meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        Ok(if position.index() > 0 {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        _meter: &mut Meter,
    ) -> Result<CaptureReading, LetterStop> {
        self.fixed.push(position.index());
        self.captured = Some(position.index() > 0);
        Ok(CaptureReading::Fixed)
    }

    fn select_activation(&mut self, position: TemporalPosition) -> Result<(), LetterStop> {
        assert_eq!(self.fixed.last(), Some(&position.index()));
        Ok(())
    }

    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        self.captured_clause
    }
}

/// The first activating final state has no two-unit-old witness. A settled
/// copy does have one; replacing the transient activation by that copy loses
/// the violation, both with and without an original finite capture.
#[trace("FR-1012-AC-17")]
#[test]
fn timed_each_reads_transient_tail_activations_before_the_settled_copy() {
    for captured_clause in [false, true] {
        for (window, violated) in [("[2 ms, 3 ms]", true), ("[0 ms, 3 ms]", false)] {
            let body = if captured_clause {
                format!("capture n: Int[0, 9] = q.level; once{window} holds(c.level = n)")
            } else {
                format!("once{window} holds(c.level = 1)")
            };
            let fixture = timed_on("on each (q: M::Counter) when (q.level = 1)", &body);
            let trace = TimedTrace::lasso(vec![ms(0), ms(1)], 1, ms(1))
                .expect("time-divergent final-state stutter");
            let mut letters = TailLetters {
                captured: None,
                fixed: Vec::new(),
                captured_clause,
            };
            let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
            let outcome = evaluate_timed_clause(
                &fixture.clause,
                &trace,
                &mut letters,
                &mut meter,
                |_, _, _, _| panic!("the native level readings are all defined"),
            )
            .expect("the original timed clause evaluates");
            if violated {
                assert!(
                    matches!(outcome, TemporalOutcome::Violated { at } if at.index() == 1),
                    "{outcome:?}"
                );
            } else {
                assert!(matches!(outcome, TemporalOutcome::Holds), "{outcome:?}");
                if captured_clause {
                    assert_eq!(letters.fixed.first(), Some(&1));
                    assert!(
                        letters.fixed.len() > 2,
                        "all transient activations are read"
                    );
                }
            }
        }
    }
}
