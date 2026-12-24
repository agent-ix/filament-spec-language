// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand-valued dense-time oracle cases for timed analysis regressions.

use filament_exact::Rational;
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{
    evaluate_timed_at, AtomReading, LetterStop, TemporalLetters, TemporalOutcome, TemporalPosition,
    TimedTrace,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use crate::timed_world::{self, World};

mod admission;
mod chain;
mod clock_predicate;
mod clock_readers;
mod falsifier;
#[path = "../support/timed_hand_models.rs"]
pub(crate) mod models;
mod probability;
mod routes;
mod temporal;

const TIMED: &str = "profile tt = \"filament.temporal.timed/v1\";\n";
const CLAIM: &str = "temporal Dense using tt over (c: M::Call) clock \"model-time\" on origin {\n\
    eventually[0 ms, 4 ms] holds(c.late)\n\
}\n";

fn exact(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

struct GridLetters {
    late: Vec<bool>,
}

impl TemporalLetters for GridLetters {
    fn reads_captures(&self, _atom: filament_checked::model::temporal::FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        _atom: filament_checked::model::temporal::FormulaNodeId,
        position: TemporalPosition,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let index = usize::try_from(position.index()).expect("small test position");
        Ok(if self.late[index] {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn activation(
        &mut self,
        _position: TemporalPosition,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        Ok(AtomReading::True)
    }
}

fn world() -> World {
    timed_world::world(
        &timed_world::document(&[], &[]),
        TIMED,
        &format!("{}{CLAIM}", timed_world::DENSE),
    )
}

fn evaluate(world: &World, stamps: Vec<Rational>, late: Vec<bool>) -> TemporalOutcome {
    assert_eq!(stamps.len(), late.len());
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let trace = TimedTrace::through(stamps, exact(4, 1), &exec)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    let clause = world.package.checked().temporal_clauses()[0].clause();
    evaluate_timed_at(
        &clause,
        &trace,
        TemporalPosition::new(0),
        &mut GridLetters { late },
        &mut exec,
    )
    .unwrap_or_else(|error| std::panic::panic_any(error))
}

/// A dense falsifier probes several rational grids and compares each reading
/// with the hand value; expected answers never come from an analysis route.
#[trace("FR-234-AC-4", "FSpec-FR-416-AC-4")]
#[test]
fn bounded_eventually_matches_hand_values_on_multiple_rational_grids() {
    let world = world();
    for divisions in [2_i64, 3, 4, 5, 8] {
        let stamps: Vec<_> = (0..=4 * divisions).map(|at| exact(at, divisions)).collect();
        let late = vec![false; stamps.len()];
        assert!(
            matches!(
                evaluate(&world, stamps.iter().map(FixtureCheckedCopy::fixture_copy).collect(), late),
                TemporalOutcome::Violated { at } if at == TemporalPosition::new(0)
            ),
            "an all-false trace must falsify eventually on a {divisions}-part grid"
        );

        let mut late = vec![false; stamps.len()];
        late[usize::try_from(divisions).expect("positive grid")] = true;
        assert!(
            matches!(evaluate(&world, stamps, late), TemporalOutcome::Holds),
            "a hand-placed true letter at 1 ms must satisfy eventually on a {divisions}-part grid"
        );
    }
}

/// Equal-stamp positions retain step order; inserting a repeated false step
/// does not change the hand-computed value at the origin.
#[trace("FR-234-AC-4", "FSpec-FR-416-AC-4")]
#[test]
fn equal_stamp_step_order_is_stutter_invariant_for_the_timed_value() {
    let world = world();
    assert!(matches!(
        evaluate(
            &world,
            vec![exact(0, 1), exact(1, 1), exact(1, 1), exact(3, 1)],
            vec![false, false, true, false],
        ),
        TemporalOutcome::Holds
    ));
    assert!(matches!(
        evaluate(
            &world,
            vec![
                exact(0, 1),
                exact(1, 1),
                exact(1, 1),
                exact(1, 1),
                exact(3, 1),
            ],
            vec![false, false, false, true, false],
        ),
        TemporalOutcome::Holds
    ));
}
