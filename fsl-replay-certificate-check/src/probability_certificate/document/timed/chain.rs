// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own solver for a refuting finite Markov chain (FR-922
//! "Behavior", FR-921).
//!
//! A refutation of an expected-elapsed claim states a finite chain: each state
//! has an exact rational delay and branches with exact rational
//! probabilities. The checker solves the chain's expected elapsed time to the
//! goal itself, by exact Gaussian elimination, and never reads a value from
//! the producer. Nothing here calls into the producer's code.

use crate::probability_certificate::{ChainRefusal, ProbabilityCheck, ProbabilityDocumentError};
use filament_exact::Rational;
use ix_trace_rs::implements;

/// One state of a stated chain.
#[derive(Debug)]
pub(super) struct ChainState {
    /// The exact delay taken in the state before its branches fire.
    pub(super) delay: Rational,
    /// Target state index and probability, per branch. A goal state has none.
    pub(super) branches: Vec<(usize, Rational)>,
    /// Whether the state is in the claim's target.
    pub(super) goal: bool,
}

/// The expected elapsed time from `initial` to the goal, solved exactly.
///
/// `charge` is the caller's meter, in units of one matrix cell for each row
/// built and one for each row an elimination step rewrites; its refusal stops
/// the solve before that work is done. Every exact operation runs under
/// `meter`, so a reached bound is the check's stop, never a verdict.
#[implements("FR-922-AC-7")]
pub(super) fn expected_elapsed<E: From<ChainRefusal> + From<ProbabilityDocumentError>>(
    states: &[ChainState],
    initial: usize,
    meter: &ProbabilityCheck<'_>,
    mut charge: impl FnMut(u64) -> Result<(), E>,
) -> Result<Rational, E> {
    let size = states.len();
    if initial >= size {
        return Err(ChainRefusal::Malformed.into());
    }
    let one = meter.integer(1)?;
    for state in states {
        if state.goal {
            if !state.branches.is_empty() {
                return Err(ChainRefusal::Malformed.into());
            }
            continue;
        }
        let mut sum = meter.integer(0)?;
        for (target, probability) in &state.branches {
            if *target >= size {
                return Err(ChainRefusal::TargetOutOfRange.into());
            }
            if probability.numerator().is_negative() {
                return Err(ChainRefusal::ProbabilitiesDoNotSumToOne.into());
            }
            sum = meter.add(&sum, probability)?;
        }
        if sum != one {
            return Err(ChainRefusal::ProbabilitiesDoNotSumToOne.into());
        }
    }
    if states[initial].goal {
        return Ok(meter.integer(0)?);
    }
    // Unknowns: the non-goal states. Row i: E_i - sum p_ij E_j = delay_i.
    let unknowns: Vec<usize> = (0..size).filter(|at| !states[*at].goal).collect();
    let column_of = |state: usize| unknowns.iter().position(|at| *at == state);
    let width = unknowns.len() + 1;
    let cells = u64::try_from(width).unwrap_or(u64::MAX);
    let mut rows: Vec<Vec<Rational>> = Vec::new();
    rows.try_reserve_exact(unknowns.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for at in &unknowns {
        charge(cells)?;
        let mut row = Vec::new();
        row.try_reserve_exact(width)
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        for _ in 0..width {
            row.push(meter.integer(0)?);
        }
        row[column_of(*at).unwrap_or(0)] = meter.integer(1)?;
        for (target, probability) in &states[*at].branches {
            if let Some(column) = column_of(*target) {
                row[column] = meter.sub(&row[column], probability)?;
            }
        }
        row[width - 1] = meter.copy(&states[*at].delay)?;
        rows.push(row);
    }
    for column in 0..unknowns.len() {
        // A zero pivot column means a closed class that never reaches the goal.
        let pivot = (column..rows.len())
            .find(|row| !rows[*row][column].is_zero())
            .ok_or(ChainRefusal::Improper)?;
        rows.swap(pivot, column);
        let lead = meter.copy(&rows[column][column])?;
        let mut pivot_row: Vec<Rational> = Vec::new();
        pivot_row
            .try_reserve_exact(width)
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        for cell in &rows[column] {
            pivot_row.push(meter.div(cell, &lead)?);
        }
        for (at, row) in rows.iter_mut().enumerate() {
            if at == column || row[column].is_zero() {
                continue;
            }
            charge(1)?;
            let factor = meter.copy(&row[column])?;
            for (cell, pivot_cell) in row.iter_mut().zip(&pivot_row) {
                let scaled = meter.mul(&factor, pivot_cell)?;
                *cell = meter.sub(cell, &scaled)?;
            }
        }
        rows[column] = pivot_row;
        charge(1)?;
    }
    let at = column_of(initial).ok_or(ChainRefusal::Malformed)?;
    Ok(meter.copy(&rows[at][width - 1])?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn integer(value: i64) -> Rational {
        ratio(value, 1)
    }

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    fn state(delay: Rational, branches: Vec<(usize, Rational)>) -> ChainState {
        ChainState {
            delay,
            branches,
            goal: false,
        }
    }

    fn goal() -> ChainState {
        ChainState {
            delay: integer(0),
            branches: Vec::new(),
            goal: true,
        }
    }

    fn solve(
        states: &[ChainState],
        initial: usize,
        mut charge: impl FnMut(u64) -> Result<(), ChainRefusal>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        let limits = crate::ProbabilityDocumentLimits {
            bytes: u64::MAX,
            storage_bytes: u64::MAX,
            states: usize::MAX,
            edges: usize::MAX,
            scalar_bits: u64::MAX,
            state_edge_visits: u64::MAX,
        };
        let cancel = filament_exact::Cancel::new();
        let bounds = crate::probability_certificate::ProbabilityBounds::new(&limits, &cancel);
        let meter = crate::probability_certificate::ProbabilityCheck::start(&bounds);
        expected_elapsed::<ProbabilityDocumentError>(states, initial, &meter, |units| {
            charge(units).map_err(ProbabilityDocumentError::from)
        })
    }

    /// The retry loop of row H4 (design 5a): `S0 --49/25--> S1`, then half to
    /// the goal and half back to `S0`; `E = t + E/2`, `E = 2t = 98/25`.
    fn retry_loop(delay: Rational) -> Vec<ChainState> {
        vec![
            state(delay, vec![(1, integer(1))]),
            state(integer(0), vec![(2, ratio(1, 2)), (0, ratio(1, 2))]),
            goal(),
        ]
    }

    #[trace("FR-922-AC-6")]
    #[test]
    fn the_retry_loop_chain_solves_to_98_over_25() {
        let value = solve(&retry_loop(ratio(49, 25)), 0, |_| Ok(())).expect("solves");
        assert_eq!(value, ratio(98, 25));
    }

    /// A solve under the state and edge visit bound completes; under a zero
    /// bound the checker stops it with a search-limit record.
    #[trace("FR-922-AC-6")]
    #[test]
    fn the_chain_solve_stops_at_the_visit_bound() {
        let solve = |visits: u64| {
            let limits = crate::ProbabilityDocumentLimits {
                bytes: 1_000_000,
                storage_bytes: 1_000_000,
                states: 100,
                edges: 100,
                scalar_bits: 128,
                state_edge_visits: visits,
            };
            let cancel = filament_exact::Cancel::new();
            let bounds = crate::probability_certificate::ProbabilityBounds::new(&limits, &cancel);
            let meter = crate::probability_certificate::ProbabilityCheck::start(&bounds);
            expected_elapsed(&retry_loop(ratio(49, 25)), 0, &meter, |units| {
                super::super::charge_work(&meter, &cancel, units)
            })
        };
        assert!(matches!(solve(1_000), Ok(value) if value == ratio(98, 25)));
        let stopped = solve(0);
        assert!(
            matches!(stopped, Err(crate::ProbabilityDocumentError::Stopped(_))),
            "{stopped:?}"
        );
    }

    #[trace("FR-922-AC-6")]
    #[test]
    fn a_path_chain_sums_its_delays() {
        let path = vec![
            state(ratio(3, 2), vec![(1, integer(1))]),
            state(ratio(1, 4), vec![(2, integer(1))]),
            goal(),
        ];
        assert_eq!(
            solve(&path, 0, |_| Ok(())).expect("the path solves"),
            ratio(7, 4)
        );
    }

    #[trace("FR-922-AC-7")]
    #[test]
    fn a_branch_probability_that_does_not_sum_to_one_is_refused() {
        let chain = vec![state(integer(1), vec![(1, ratio(1, 2))]), goal()];
        assert!(matches!(
            solve(&chain, 0, |_| Ok(())),
            Err(ProbabilityDocumentError::Chain(
                ChainRefusal::ProbabilitiesDoNotSumToOne,
            ))
        ));
    }

    #[trace("FR-922-AC-7")]
    #[test]
    fn a_closed_class_that_never_reaches_the_goal_is_improper() {
        let chain = vec![state(integer(1), vec![(0, integer(1))]), goal()];
        assert!(matches!(
            solve(&chain, 0, |_| Ok(())),
            Err(ProbabilityDocumentError::Chain(ChainRefusal::Improper))
        ));
    }

    #[trace("FR-922-AC-7")]
    #[test]
    fn a_branch_to_a_missing_state_is_refused() {
        let chain = vec![state(integer(1), vec![(5, integer(1))]), goal()];
        assert!(matches!(
            solve(&chain, 0, |_| Ok(())),
            Err(ProbabilityDocumentError::Chain(
                ChainRefusal::TargetOutOfRange
            ))
        ));
    }

    #[trace("FR-922-AC-7")]
    #[test]
    fn a_chain_over_the_work_bound_is_limit_reached() {
        // The meter refuses the second unit, so no solve runs to its end.
        let mut spent = 0;
        let metered = |units: u64| {
            spent += units;
            if spent > 1 {
                return Err(ChainRefusal::LimitReached);
            }
            Ok(())
        };
        assert!(matches!(
            solve(&retry_loop(ratio(49, 25)), 0, metered),
            Err(ProbabilityDocumentError::Chain(ChainRefusal::LimitReached))
        ));
    }
}
