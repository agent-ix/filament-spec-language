// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent finite-root scans for FR-198 U0 and FR-922 attainment.
//!
//! These private inputs must be reconstructed by the checker from the original
//! subject: one row per complete constant-law interval of every identity. This
//! module validates the finite kernel, not source completeness, effective resets,
//! delay coverage, goal suffixes or correspondence with corner fragments. Its
//! result alone does not authorize a certificate or fairness-route admission.

use filament_exact::{Cancel, Integer, Meter, Rational, RationalArithmetic};
use ix_trace_rs::implements;

use crate::probability_certificate::document::timed::{charge_work, reserve_storage};
use crate::probability_certificate::document::{
    arithmetic, check_scalar, ProbabilityDocumentError, ProbabilityDocumentLimits,
};

type Error = ProbabilityDocumentError;

/// One nonempty legal interval with its complete positive draw/post law.
/// Singleton pieces carry their own law and both included endpoints.
pub(super) struct Action {
    pub(super) lower: Rational,
    pub(super) upper: Rational,
    pub(super) lower_included: bool,
    pub(super) upper_included: bool,
    pub(super) successors: Vec<(usize, Rational)>,
}

/// A reset root. Targets are absorbed only for this stopping calculation.
/// Target suffix authentication belongs to the original-source reconstruction.
pub(super) struct Root {
    pub(super) goal: bool,
    pub(super) actions: Vec<Action>,
}

/// Cumulative caller-owned resources; never reset between the two fixed points.
pub(super) struct Budget<'a> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) meter: &'a mut Meter,
    pub(super) storage: &'a mut u64,
}

impl Budget<'_> {
    pub(super) fn work(&mut self, count: usize) -> Result<(), Error> {
        charge_work(
            self.meter,
            self.cancel,
            u64::try_from(count).unwrap_or(u64::MAX),
        )
    }

    pub(super) fn retain(&mut self, bytes: usize) -> Result<(), Error> {
        self.work(0)?;
        reserve_storage(self.storage, bytes, self.limits)
    }

    pub(super) fn scalar(&mut self, value: &Rational) -> Result<(), Error> {
        self.work(1)?;
        check_scalar(value, self.limits)
    }

    pub(super) fn calculate(
        &mut self,
        operation: RationalArithmetic<'_>,
    ) -> Result<Rational, Error> {
        let value = arithmetic(operation, self.meter, self.cancel)?;
        check_scalar(&value, self.limits)?;
        Ok(value)
    }

    pub(super) fn compare(
        &mut self,
        left: &Rational,
        right: &Rational,
    ) -> Result<std::cmp::Ordering, Error> {
        use crate::probability_certificate::document::measure::ordered;
        use filament_exact::OrderingOperator;
        if ordered(OrderingOperator::Less, left, right, self.meter, self.cancel)? {
            return Ok(std::cmp::Ordering::Less);
        }
        if ordered(
            OrderingOperator::Greater,
            left,
            right,
            self.meter,
            self.cancel,
        )? {
            return Ok(std::cmp::Ordering::Greater);
        }
        Ok(std::cmp::Ordering::Equal)
    }

    pub(super) fn copy(&mut self, value: &Rational) -> Result<Rational, Error> {
        self.scalar(value)?;
        let limbs = value
            .numerator()
            .magnitude_bits()
            .div_ceil(64)
            .saturating_add(value.denominator().magnitude_bits().div_ceil(64));
        self.retain(
            std::mem::size_of::<Rational>().saturating_add(
                usize::try_from(limbs)
                    .unwrap_or(usize::MAX)
                    .saturating_mul(8),
            ),
        )?;
        self.calculate(RationalArithmetic::Multiply(value, &one()))
    }

    pub(super) fn push<T>(&mut self, out: &mut Vec<T>, value: T) -> Result<(), Error> {
        self.work(1)?;
        if out.len() == out.capacity() {
            let capacity = out
                .capacity()
                .checked_mul(2)
                .ok_or(Error::KeySizeOverflow)?
                .max(1);
            let bytes = capacity
                .checked_mul(std::mem::size_of::<T>())
                .ok_or(Error::KeySizeOverflow)?;
            self.retain(bytes)?;
            out.try_reserve_exact(capacity.saturating_sub(out.len()))
                .map_err(|_| {
                    Error::KeyEncoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                        requested: bytes,
                    })
                })?;
        }
        out.push(value);
        Ok(())
    }
}

/// Uniform tail bound: K is the number of reachable pregoal roots and eta=p^K.
/// `attained` refers only to the selected side and the supplied checked values.
pub(super) struct Analysis {
    pub(super) ranks: Vec<Option<usize>>,
    pub(super) operations: usize,
    pub(super) eta: Rational,
    pub(super) attained: bool,
}

fn zero() -> Rational {
    Rational::from_integer(Integer::from(0_u64))
}

fn one() -> Rational {
    Rational::from_integer(Integer::from(1_u64))
}

/// Return `None` for a failed finite-kernel premise or incomplete properness.
/// Resource and cancellation failures retain their original typed error.
/// Values must satisfy the selected Bellman equality over *all* closure actions;
/// the scan derives tightness itself and never accepts a supplied tight label.
#[implements(
    "FR-198-AC-12",
    "FR-198-AC-15",
    "FR-922-AC-16",
    "FR-921-AC-37",
    "FR-921-AC-29"
)]
pub(super) fn analyze(
    roots: &[Root],
    initial: usize,
    values: &[Rational],
    maximum: bool,
    budget: &mut Budget<'_>,
) -> Result<Option<Analysis>, Error> {
    budget.work(1)?;
    if roots.get(initial).is_none() || values.len() != roots.len() {
        return Ok(None);
    }
    // One queue, synchronous rank scratch, reachability and attainment flags.
    budget.work(roots.len().saturating_mul(5))?;
    budget.retain(roots.len().saturating_mul(
        2 * std::mem::size_of::<Option<usize>>() + std::mem::size_of::<usize>() + 2,
    ))?;
    let mut reachable = vec![false; roots.len()];
    let mut queue = Vec::with_capacity(roots.len());
    reachable[initial] = true;
    queue.push(initial);
    let mut cursor = 0;
    let mut least: Option<&Rational> = None;
    let mut operations = 0_usize;
    while let Some(&source) = queue.get(cursor) {
        budget.work(1)?;
        cursor += 1;
        let root = &roots[source];
        budget.scalar(&values[source])?;
        if budget.compare(&values[source], &zero())?.is_lt()
            || (root.goal && values[source] != zero())
        {
            return Ok(None);
        }
        if root.goal {
            continue;
        }
        operations += 1;
        if root.actions.is_empty() {
            return Ok(None);
        }
        for action in &root.actions {
            budget.work(1)?;
            budget.scalar(&action.lower)?;
            budget.scalar(&action.upper)?;
            if !budget.compare(&action.lower, &zero())?.is_gt()
                || budget.compare(&action.upper, &action.lower)?.is_lt()
                || (action.lower == action.upper
                    && !(action.lower_included && action.upper_included))
                || action.successors.is_empty()
            {
                return Ok(None);
            }
            let mut total = zero();
            for (target, probability) in &action.successors {
                budget.work(1)?;
                budget.scalar(probability)?;
                if roots.get(*target).is_none()
                    || !budget.compare(probability, &zero())?.is_gt()
                    || budget.compare(probability, &one())?.is_gt()
                {
                    return Ok(None);
                }
                total = budget.calculate(RationalArithmetic::Add(&total, probability))?;
                let is_least = match least {
                    None => true,
                    Some(old) => budget.compare(probability, old)?.is_lt(),
                };
                if is_least {
                    least = Some(probability);
                }
                if !reachable[*target] {
                    reachable[*target] = true;
                    queue.push(*target);
                }
            }
            if total != one() {
                return Ok(None);
            }
        }
    }
    let mut ranks = vec![None; roots.len()];
    for &source in &queue {
        budget.work(1)?;
        if roots[source].goal {
            ranks[source] = Some(0);
        }
    }
    let mut next = ranks.clone();
    let mut level = 0_usize;
    loop {
        budget.work(1)?;
        let mut changed = false;
        level += 1;
        for &source in &queue {
            budget.work(1)?;
            if ranks[source].is_some() {
                continue;
            }
            let mut every_action_descends = true;
            for action in &roots[source].actions {
                budget.work(1)?;
                let mut descends = false;
                for (target, _) in &action.successors {
                    budget.work(1)?;
                    descends |= ranks[*target].is_some();
                }
                every_action_descends &= descends;
            }
            if every_action_descends {
                next[source] = Some(level);
                changed = true;
            }
        }
        if !changed {
            break;
        }
        budget.work(roots.len())?;
        ranks.copy_from_slice(&next);
    }
    for &source in &queue {
        budget.work(1)?;
        if ranks[source].is_none() {
            return Ok(None);
        }
    }
    let mut eta = one();
    if operations > 0 {
        let Some(probability) = least else {
            return Ok(None);
        };
        for _ in 0..operations {
            budget.work(1)?;
            eta = budget.calculate(RationalArithmetic::Multiply(&eta, probability))?;
        }
    }
    let attained = attainment(roots, &queue, initial, values, maximum, budget)?;
    Ok(Some(Analysis {
        ranks,
        operations,
        eta,
        attained,
    }))
}

#[implements("FR-922-AC-16", "FR-198-AC-15")]
fn attainment(
    roots: &[Root],
    reachable: &[usize],
    initial: usize,
    values: &[Rational],
    maximum: bool,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    budget.work(roots.len())?;
    budget.retain(roots.len())?;
    let mut retained = vec![false; roots.len()];
    for &source in reachable {
        budget.work(1)?;
        retained[source] = true;
    }
    // A legal tight action can disappear when one of its successors disappears.
    // Immediate removals give the same greatest fixed point as parallel rounds.
    loop {
        budget.work(1)?;
        let mut changed = false;
        for &source in reachable {
            budget.work(1)?;
            if roots[source].goal || !retained[source] {
                continue;
            }
            let mut has_tight = false;
            let mut closed_legal_tight = false;
            for action in &roots[source].actions {
                budget.work(1)?;
                let (delay, included) = if maximum {
                    (&action.upper, action.upper_included)
                } else {
                    (&action.lower, action.lower_included)
                };
                let mut expected = zero();
                let mut closed = true;
                for (target, probability) in &action.successors {
                    budget.work(1)?;
                    let weighted = budget
                        .calculate(RationalArithmetic::Multiply(probability, &values[*target]))?;
                    expected = budget.calculate(RationalArithmetic::Add(&expected, &weighted))?;
                    closed &= retained[*target];
                }
                let cost = budget.calculate(RationalArithmetic::Add(delay, &expected))?;
                let order = budget.compare(&cost, &values[source])?;
                if (maximum && order.is_gt()) || (!maximum && order.is_lt()) {
                    return Err(Error::ObjectiveMismatch);
                }
                if cost == values[source] {
                    has_tight = true;
                    closed_legal_tight |= included && closed;
                }
            }
            if !has_tight {
                return Err(Error::ObjectiveMismatch);
            }
            if !closed_legal_tight {
                retained[source] = false;
                changed = true;
            }
        }
        if !changed {
            return Ok(retained[initial]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn number(value: u64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    fn half() -> Rational {
        Rational::new(Integer::from(1_u64), Integer::from(2_u64)).unwrap()
    }

    fn action(lower_included: bool) -> Action {
        Action {
            lower: one(),
            upper: number(2),
            lower_included,
            upper_included: true,
            successors: vec![(0, half()), (1, half())],
        }
    }

    fn graph(lower_included: bool) -> Vec<Root> {
        vec![
            Root {
                goal: false,
                actions: vec![action(lower_included)],
            },
            Root {
                goal: true,
                actions: Vec::new(),
            },
        ]
    }

    fn run(roots: &[Root], values: &[Rational], maximum: bool) -> Option<Analysis> {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        analyze(
            roots,
            0,
            values,
            maximum,
            &mut Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
                storage: &mut storage,
            },
        )
        .unwrap()
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn all_actions_must_descend_not_only_the_finish_policy() {
        let mut roots = graph(true);
        roots[0].actions.push(Action {
            successors: vec![(0, one())],
            ..action(true)
        });
        assert!(run(&roots, &[number(2), zero()], false).is_none());
        roots[0].actions.pop();
        let result = run(&roots, &[number(2), zero()], false).unwrap();
        assert_eq!(result.ranks, vec![Some(1), Some(0)]);
        assert_eq!(result.operations, 1);
        assert_eq!(result.eta, half());
        assert!(result.attained);
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn initially_true_goal_needs_no_positive_branch_minimum() {
        let result = run(
            &[Root {
                goal: true,
                actions: Vec::new(),
            }],
            &[zero()],
            false,
        )
        .unwrap();
        assert_eq!(result.ranks, vec![Some(0)]);
        assert_eq!(result.operations, 0);
        assert_eq!(result.eta, one());
        assert!(result.attained);
    }

    #[trace("FR-922-AC-16")]
    #[test]
    fn strict_minimum_and_attained_maximum_scan_all_tight_identities() {
        let mut roots = graph(false);
        assert!(!run(&roots, &[number(2), zero()], false).unwrap().attained);
        assert!(run(&roots, &[number(4), zero()], true).unwrap().attained);
        roots[0].actions.push(Action {
            upper: one(),
            upper_included: true,
            ..action(true)
        });
        assert!(run(&roots, &[number(2), zero()], false).unwrap().attained);
        roots[0].actions.pop();
        assert!(!run(&roots, &[number(2), zero()], false).unwrap().attained);
    }

    #[trace("FR-922-AC-16")]
    #[test]
    fn loss_of_tight_continuation_propagates_to_earlier_roots() {
        let roots = vec![
            Root {
                goal: false,
                actions: vec![Action {
                    successors: vec![(1, one())],
                    ..action(true)
                }],
            },
            Root {
                goal: false,
                actions: vec![Action {
                    successors: vec![(2, one())],
                    ..action(false)
                }],
            },
            Root {
                goal: true,
                actions: Vec::new(),
            },
        ];
        let result = run(&roots, &[number(2), one(), zero()], false).unwrap();
        assert_eq!(result.ranks, vec![Some(2), Some(1), Some(0)]);
        assert!(
            !result.attained,
            "a tight predecessor cannot hide an unattained continuation"
        );
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn invalid_or_empty_laws_never_establish_properness() {
        let mut roots = graph(true);
        roots[0].actions[0].successors = vec![(1, half())];
        assert!(run(&roots, &[number(2), zero()], false).is_none());
        roots[0].actions[0].successors = vec![(2, one())];
        assert!(run(&roots, &[number(2), zero()], false).is_none());
        roots[0].actions[0].successors.clear();
        assert!(run(&roots, &[number(2), zero()], false).is_none());
        roots[0].actions.clear();
        assert!(run(&roots, &[number(2), zero()], false).is_none());
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn every_reachable_successor_is_ranked_but_unreachable_traps_are_irrelevant() {
        let mut roots = graph(true);
        roots.push(Root {
            goal: false,
            actions: Vec::new(),
        });
        let result = run(&roots, &[number(2), zero(), zero()], false).unwrap();
        assert_eq!(result.ranks, vec![Some(1), Some(0), None]);
        roots[0].actions[0].successors = vec![(1, half()), (2, half())];
        assert!(run(&roots, &[number(2), zero(), zero()], false).is_none());
    }

    #[trace("FR-198-AC-15")]
    #[test]
    fn storage_exhaustion_retains_its_typed_limit() {
        let cancel = Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.storage_bytes = 0;
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let error = analyze(
            &graph(true),
            0,
            &[number(2), zero()],
            false,
            &mut Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
                storage: &mut storage,
            },
        )
        .err()
        .unwrap();
        assert!(
            matches!(error, Error::Limit {
            limit: crate::probability_certificate::document::ProbabilityDocumentLimit::StorageBytes,
            bound: 0,
            ..
        }),
            "{error:?}"
        );
        assert_eq!(storage, 0);
    }

    #[trace("FR-198-AC-15")]
    #[test]
    fn cancellation_precedes_any_scan_allocation() {
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let error = analyze(
            &graph(true),
            0,
            &[number(2), zero()],
            false,
            &mut Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
                storage: &mut storage,
            },
        )
        .err()
        .unwrap();
        assert!(matches!(
            error,
            Error::Cancelled(filament_exact::CancelCause::Requested)
        ));
        assert_eq!(storage, 0);
    }
}
