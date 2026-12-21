// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent premise scan for a fairness set on an origin expected elapsed
//! claim (FR-198, FR-921 "Independent check of a fairness set on an expected
//! elapsed claim"). It establishes only that the claim has the same achievable
//! values as its fairness-free twin; it reads no value.

use crate::probability_certificate::{ProbabilityCheck, ProbabilityDocumentError};
use filament_exact::Rational;
use ix_trace_rs::implements;

/// One reset root of one binding, rebuilt by the checker's own reconstruction.
pub(super) struct Root {
    /// The goal holds at this root.
    pub(super) target: bool,
    /// `Some(true)` for a quiescent tail with the goal held, `Some(false)` for
    /// a lock or a quiescent tail without it, `None` while operations remain.
    pub(super) terminal: Option<bool>,
    /// A lock is reached by waiting before an operation.
    pub(super) locked: bool,
    /// One macro action per entry: the whole draw law as `(post root, mass)`.
    pub(super) actions: Vec<Vec<(usize, Rational)>>,
}

/// Whether every premise holds. `Ok(false)` is a failed semantic premise;
/// `Err` is the caller's own work, storage or cancellation stop. `step` is
/// called as `(work, bytes)`. The law sums run under `meter`; a kernel stop
/// there is the error too.
#[implements("FR-921-AC-37", "FR-198-AC-12", "FR-198-AC-15")]
pub(super) fn premises_hold<E: From<ProbabilityDocumentError>>(
    roots: &[Root],
    meter: &ProbabilityCheck<'_>,
    mut step: impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<bool, E> {
    let unit = meter.integer(1)?;
    step(1, roots.len().saturating_mul(std::mem::size_of::<bool>()))?;
    for root in roots {
        step(1 + root.actions.len(), 0)?;
        let well_formed = if root.target {
            // A goal must be a quiescent tail: nothing to do at any delay.
            root.terminal == Some(true) && root.actions.is_empty()
        } else {
            root.terminal.is_none() && !root.locked && !root.actions.is_empty()
        };
        if !well_formed {
            return Ok(false);
        }
        for action in &root.actions {
            step(1 + action.len(), 0)?;
            let mut mass = meter.integer(0)?;
            for (post, weight) in action {
                if *post >= roots.len() || !crate::probability_certificate::positive(weight) {
                    return Ok(false);
                }
                mass = meter.add(&mass, weight)?;
            }
            if mass != unit {
                return Ok(false);
            }
        }
    }
    // Least fixed point of "every action has a positive branch into the set",
    // started from the goals. Each insertion needs only earlier insertions, so
    // the insertion order is a descent order over all policies.
    let mut inside = vec![false; roots.len()];
    let mut order = 0_usize;
    for (at, root) in roots.iter().enumerate() {
        if root.target {
            inside[at] = true;
            order += 1;
        }
    }
    loop {
        let before = order;
        for (at, root) in roots.iter().enumerate() {
            step(1, 0)?;
            if inside[at] {
                continue;
            }
            let mut covered = true;
            for action in &root.actions {
                step(1 + action.len(), 0)?;
                covered &= action.iter().any(|(post, _)| inside[*post]);
            }
            if covered {
                inside[at] = true;
                order += 1;
            }
        }
        if order == before {
            break;
        }
    }
    Ok(order == roots.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    fn goal() -> Root {
        Root {
            target: true,
            terminal: Some(true),
            locked: false,
            actions: Vec::new(),
        }
    }

    fn open(actions: Vec<Vec<(usize, Rational)>>) -> Root {
        Root {
            target: false,
            terminal: None,
            locked: false,
            actions,
        }
    }

    fn hold(roots: &[Root]) -> bool {
        let meter = crate::probability_certificate::document::timed::unbounded_probability_check();
        premises_hold::<ProbabilityDocumentError>(roots, meter, |_, _| Ok(())).expect("no stop")
    }

    #[trace("FR-921-AC-37")]
    #[test]
    fn the_retx_root_and_its_positive_variant_hold() {
        assert!(hold(&[
            open(vec![vec![(1, ratio(9, 10)), (0, ratio(1, 10))]]),
            goal()
        ]));
        assert!(hold(&[
            open(vec![
                vec![(1, ratio(1, 2)), (0, ratio(1, 2))],
                vec![(1, ratio(1, 2)), (0, ratio(1, 2))]
            ]),
            goal()
        ]));
    }

    /// FR-198-AC-12: a finish-only policy is proper, but a retry action that
    /// never leaves the root defeats the all-action scan.
    #[trace("FR-921-AC-37")]
    #[test]
    fn a_hidden_retry_is_not_accepted() {
        assert!(!hold(&[
            open(vec![vec![(1, ratio(1, 1))], vec![(0, ratio(1, 1))]]),
            goal()
        ]));
    }

    #[trace("FR-921-AC-37")]
    #[test]
    fn a_waiting_lock_a_pretarget_idle_tail_and_an_open_goal_fail() {
        let mut locked = open(vec![vec![(1, ratio(1, 1))]]);
        locked.locked = true;
        assert!(!hold(&[locked, goal()]));
        let mut idle = open(Vec::new());
        idle.terminal = Some(false);
        assert!(!hold(&[idle, goal()]));
        let mut future = goal();
        future.terminal = None;
        future.actions = vec![vec![(0, ratio(1, 1))]];
        assert!(!hold(&[open(vec![vec![(1, ratio(1, 1))]]), future]));
    }

    #[trace("FR-921-AC-37")]
    #[test]
    fn an_invalid_law_never_establishes_a_premise() {
        assert!(!hold(&[open(vec![vec![(1, ratio(1, 2))]]), goal()]));
        assert!(!hold(&[
            open(vec![vec![(1, ratio(1, 1)), (0, ratio(0, 1))]]),
            goal()
        ]));
        assert!(hold(&[goal()]));
    }

    #[trace("FR-921-AC-29")]
    #[test]
    fn a_stopped_scan_keeps_its_own_cause() {
        let roots = [
            open(vec![vec![(1, ratio(9, 10)), (0, ratio(1, 10))]]),
            goal(),
        ];
        #[derive(Debug)]
        enum StepError {
            Work(&'static str),
            Document(ProbabilityDocumentError),
        }
        impl From<ProbabilityDocumentError> for StepError {
            fn from(error: ProbabilityDocumentError) -> Self {
                Self::Document(error)
            }
        }
        let meter = crate::probability_certificate::document::timed::unbounded_probability_check();
        assert!(matches!(
            premises_hold(&roots, meter, |_, bytes| if bytes == 0 {
                Err(StepError::Work("work"))
            } else {
                Ok(())
            }),
            Err(StepError::Work("work"))
        ));
        assert!(matches!(
            premises_hold(&roots, meter, |_, bytes| if bytes > 0 {
                Err(StepError::Work("storage"))
            } else {
                Ok(())
            }),
            Err(StepError::Work("storage"))
        ));
    }
}
