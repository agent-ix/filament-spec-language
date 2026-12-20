// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned premise scan for a fairness set on an expected elapsed claim
//! (FR-198 "Fairness over an expected elapsed claim with a quiescent goal").
//!
//! The scan decides only whether the claim has the same set of achievable
//! values as its fairness-free twin. It computes no value.

use crate::exact_probabilistic::item::{is_positive, Fail, ItemExec};
use crate::exact_probabilistic::Q;
use ix_trace_rs::implements;

/// One reset root of one binding, in the source's own indices.
pub struct Root {
    /// The goal holds at this root.
    pub target: bool,
    /// `Some(true)`: a quiescent tail; `Some(false)`: a time lock; `None`:
    /// operations remain.
    pub terminal: Option<bool>,
    /// A lock is reached by waiting before an operation.
    pub locked: bool,
    /// Each macro action is one whole positive draw law: `(post root, probability)`.
    pub actions: Vec<Vec<(usize, Q)>>,
}

/// Admit `units` state or edge visits against the item-wide count.
fn visits(item: &ItemExec<'_>, units: usize) -> Result<(), Fail> {
    for _ in 0..units {
        item.visit().map_err(Fail::Stopped)?;
    }
    Ok(())
}

/// Whether every premise of the profile holds for `roots`: a quiescent-tail
/// goal, no pretarget lock or idle tail, and every pretarget root ranked by the
/// all-action descent scan. `Ok(false)` is a failed semantic premise; `Err` is
/// the item's work, storage or cancellation stop.
#[implements("FR-198-AC-12", "FR-198-AC-13", "FR-198-AC-14", "FR-198-AC-15")]
pub fn admits(roots: &[Root], item: &ItemExec<'_>) -> Result<bool, Fail> {
    let count = roots.len();
    visits(item, 1)?;
    let _ranks = item.kernel(
        item.storage().reserve(
            u64::try_from(count.saturating_mul(std::mem::size_of::<Option<usize>>()))
                .unwrap_or(u64::MAX),
        ),
    )?;
    let one = item.one()?;
    let mut rank: Vec<Option<usize>> = vec![None; count];
    for (at, root) in roots.iter().enumerate() {
        visits(item, 1 + root.actions.len())?;
        if root.target {
            if root.terminal != Some(true) || !root.actions.is_empty() {
                return Ok(false);
            }
            rank[at] = Some(0);
            continue;
        }
        if root.terminal.is_some() || root.locked || root.actions.is_empty() {
            return Ok(false);
        }
        for action in &root.actions {
            visits(item, 1 + action.len())?;
            let mut mass = item.zero()?;
            for (post, probability) in action {
                if *post >= count || !is_positive(probability) {
                    return Ok(false);
                }
                mass = item.add(&mass, probability)?;
            }
            if mass != one {
                return Ok(false);
            }
        }
    }
    // A pass reads only ranks below its own level, so at most `count` levels
    // add a root.
    for level in 1..=count {
        let mut changed = false;
        for at in 0..count {
            visits(item, 1)?;
            if rank[at].is_some() {
                continue;
            }
            let mut every = true;
            for action in &roots[at].actions {
                visits(item, 1 + action.len())?;
                every &= action
                    .iter()
                    .any(|(post, _)| rank[*post].is_some_and(|earlier| earlier < level));
            }
            if every {
                rank[at] = Some(level);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Ok(rank.iter().all(Option::is_some))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact_probabilistic::item::fixture::{item, item_with};
    use filament_exact::Cancel;
    use ix_trace_rs::trace;

    fn ratio(numerator: i64, denominator: i64) -> Q {
        item().small(numerator, denominator).expect("nonzero")
    }

    fn goal() -> Root {
        Root {
            target: true,
            terminal: Some(true),
            locked: false,
            actions: Vec::new(),
        }
    }

    fn pretarget(actions: Vec<Vec<(usize, Q)>>) -> Root {
        Root {
            target: false,
            terminal: None,
            locked: false,
            actions,
        }
    }

    fn run(roots: &[Root]) -> bool {
        admits(roots, &item()).expect("no stop")
    }

    /// Retx: one root, success 9/10 to the goal, loss 1/10 back to the root.
    #[trace("FR-198-AC-11")]
    #[test]
    fn retx_root_ranks_one() {
        let roots = [
            pretarget(vec![vec![(1, ratio(9, 10)), (0, ratio(1, 10))]]),
            goal(),
        ];
        assert!(run(&roots));
    }

    /// A finish action beside a retry that never leaves the root fails the
    /// all-action scan, though a finish-only policy would be proper.
    #[trace("FR-198-AC-12")]
    #[test]
    fn a_hidden_retry_action_leaves_the_root_unranked() {
        let roots = [
            pretarget(vec![vec![(1, ratio(1, 1))], vec![(0, ratio(1, 1))]]),
            goal(),
        ];
        assert!(!run(&roots));
        // The positive variant: every action reaches the goal with 1/2.
        let roots = [
            pretarget(vec![
                vec![(1, ratio(1, 2)), (0, ratio(1, 2))],
                vec![(1, ratio(1, 2)), (0, ratio(1, 2))],
            ]),
            goal(),
        ];
        assert!(run(&roots));
    }

    #[trace("FR-198-AC-13")]
    #[test]
    fn a_waiting_lock_fails_even_with_a_ranked_exit() {
        let mut root = pretarget(vec![vec![(1, ratio(1, 1))]]);
        root.locked = true;
        assert!(!run(&[root, goal()]));
        let mut ended = pretarget(Vec::new());
        ended.terminal = Some(false);
        assert!(!run(&[ended, goal()]));
    }

    #[trace("FR-198-AC-14")]
    #[test]
    fn a_goal_with_a_future_operation_is_not_a_quiescent_tail() {
        let mut open = goal();
        open.terminal = None;
        open.actions = vec![vec![(0, ratio(1, 1))]];
        assert!(!run(&[pretarget(vec![vec![(1, ratio(1, 1))]]), open]));
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn an_idle_tail_before_the_goal_and_an_invalid_law_fail() {
        let mut idle = pretarget(Vec::new());
        idle.terminal = Some(true);
        assert!(!run(&[idle, goal()]));
        // The law does not sum to one.
        assert!(!run(&[pretarget(vec![vec![(1, ratio(1, 2))]]), goal()]));
        // A zero-probability branch is not support.
        assert!(!run(&[
            pretarget(vec![vec![(1, ratio(1, 1)), (0, ratio(0, 1))]]),
            goal()
        ]));
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn an_initially_true_goal_needs_no_positive_branch() {
        assert!(run(&[goal()]));
    }

    #[trace("FR-198-AC-15")]
    #[test]
    fn a_stopped_scan_keeps_its_own_cause() {
        use fsl_foundation::stop_record::StopCause;

        let roots = [
            pretarget(vec![vec![(1, ratio(9, 10)), (0, ratio(1, 10))]]),
            goal(),
        ];
        // A visit bound of zero stops the scan's first unit of work.
        let no_work = item_with(Cancel::new(), 0);
        assert!(matches!(
            admits(&roots, &no_work),
            Err(Fail::Stopped(record)) if record.cause == StopCause::SearchLimit
        ));
        // A zero storage allowance stops the scan's first reservation.
        let mut limits = default_limits();
        limits.document.storage_bytes = 0;
        let bounds = crate::exact_probabilistic::ItemBounds::new(&limits, &Cancel::new());
        let no_storage = bounds.exec();
        assert!(matches!(
            admits(&roots, &no_storage),
            Err(Fail::Stopped(record)) if record.cause == StopCause::StorageLimit
        ));
    }

    fn default_limits() -> fsl_replay_base::limits::model_check_limits::ExactProbLimits {
        fsl_replay_base::limits::model_check_limits::ExactProbLimits::default()
    }
}
