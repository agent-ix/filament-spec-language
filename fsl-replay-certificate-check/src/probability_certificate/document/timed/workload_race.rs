// SPDX-License-Identifier: AGPL-3.0-or-later
//! Workload draw and tie expansion on the checker's digital product.

use super::*;
use fsl_eval::simulation::model::ScheduledIdentity;
use ix_trace_rs::implements;
use std::mem::size_of;

type Order<T> = (Vec<T>, Rational);
type Weighted = (ScheduledIdentity, Rational);

/// Admit a branch before cloning the source or building its successor.
/// Only the direct Given MeanTime product supplies the caller's accounts.
#[implements("FR-921-AC-29")]
pub(super) fn push_branch<S>(
    into: &mut Vec<(Rational, S)>,
    work: Option<&mut window::Arithmetic<'_>>,
    build: impl FnOnce() -> Result<(Rational, S), ProbabilityDocumentError>,
) -> Result<(), ProbabilityDocumentError> {
    if let Some(work) = work {
        charge_work(work.meter, work.cancel, 1)?;
        reserve_storage(work.storage, size_of::<(Rational, S)>(), work.limits)?;
        let branch = build()?;
        check_scalar(&branch.0, work.limits)?;
        into.push(branch);
    } else {
        into.push(build()?);
    }
    Ok(())
}

pub(super) fn tied_given(
    racing: &[&ScheduledIdentity],
    least: u64,
    draws: &[u64],
) -> Vec<ScheduledIdentity> {
    racing
        .iter()
        .zip(draws)
        .filter(|(_, draw)| **draw == least)
        .map(|(identity, _)| (*identity).clone())
        .collect()
}

/// Fund the tied identities and their weighted copies once per draw.
/// Each retained permutation then holds only positions in this table.
#[implements("FR-921-AC-29")]
pub(super) fn admit_tie(
    work: &mut window::Arithmetic<'_>,
    draws: &[u64],
    least: u64,
) -> Result<(), ProbabilityDocumentError> {
    charge_work(work.meter, work.cancel, 1)?;
    let width = draws.iter().filter(|&&delay| delay == least).count();
    reserve_storage(
        work.storage,
        width.saturating_mul(size_of::<ScheduledIdentity>() + size_of::<Weighted>()),
        work.limits,
    )
}

/// The other timed products use their existing edge limit.
pub(super) fn weighted_orderings(
    tied: &[Weighted],
    probability: &Rational,
    prefix: &mut Vec<ScheduledIdentity>,
    out: &mut Vec<Order<ScheduledIdentity>>,
    limit: usize,
) -> Result<(), ProbabilityDocumentError> {
    orders(tied, probability, prefix, out, limit, None, |i| {
        tied[i].0.clone()
    })
}

/// Fund the next draw before constructing its remaining indices, operation
/// counts, shares and stack frame. A completed order retains its own prefix.
#[implements("FR-921-AC-29")]
fn admit_draw<T>(
    work: &mut window::Arithmetic<'_>,
    remaining: usize,
    width: usize,
) -> Result<(), ProbabilityDocumentError> {
    charge_work(work.meter, work.cancel, 1)?;
    let bytes = if remaining == 0 {
        size_of::<Order<T>>().saturating_add(width.saturating_mul(size_of::<T>()))
    } else {
        let per_identity =
            size_of::<usize>() + size_of::<Rational>() + size_of::<(&str, &Rational, u64)>();
        size_of::<Frame>().saturating_add(remaining.saturating_mul(per_identity))
    };
    reserve_storage(work.storage, bytes, work.limits)
}

struct Frame {
    tied: Vec<usize>,
    probability: Rational,
    shares: Vec<Rational>,
    next: usize,
}

/// Every ordering of the tied identities with its probability times
/// `probability`: drawn without replacement by the operations' weights, and
/// uniformly within an operation (ADR-026 SD-3).
#[implements("FR-921-AC-29")]
pub(super) fn orders<T: Clone>(
    tied: &[Weighted],
    probability: &Rational,
    prefix: &mut Vec<T>,
    out: &mut Vec<Order<T>>,
    limit: usize,
    mut work: Option<&mut window::Arithmetic<'_>>,
    member: impl Fn(usize) -> T,
) -> Result<(), ProbabilityDocumentError> {
    /// A frame for `tied`, or the ordering `tied` completes.
    fn enter<T: Clone>(
        all: &[Weighted],
        tied: Vec<usize>,
        probability: Rational,
        prefix: &[T],
        out: &mut Vec<Order<T>>,
        limit: usize,
    ) -> Result<Option<Frame>, ProbabilityDocumentError> {
        if tied.is_empty() {
            if out.len() >= limit {
                return Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::Edges,
                    bound: u64::try_from(limit).unwrap_or(u64::MAX),
                    actual: u64::try_from(out.len().saturating_add(1)).unwrap_or(u64::MAX),
                });
            }
            out.push((prefix.to_vec(), probability));
            return Ok(None);
        }
        let shares = operation_shares_of(tied.iter().map(|&position| &all[position]))?;
        Ok(Some(Frame {
            tied,
            probability,
            shares,
            next: 0,
        }))
    }
    if let Some(work) = work.as_deref_mut() {
        check_scalar(probability, work.limits)?;
        admit_draw::<T>(work, tied.len(), tied.len())?;
        reserve_storage(
            work.storage,
            tied.len().saturating_mul(size_of::<T>()),
            work.limits,
        )?;
    }
    let mut stack: Vec<Frame> = Vec::new();
    stack.extend(enter(
        tied,
        (0..tied.len()).collect(),
        probability.clone(),
        prefix,
        out,
        limit,
    )?);
    while let Some(top) = stack.last_mut() {
        let index = top.next;
        if index >= top.tied.len() {
            stack.pop();
            if !stack.is_empty() {
                prefix.pop();
            }
            continue;
        }
        top.next += 1;
        if let Some(work) = work.as_deref_mut() {
            admit_draw::<T>(work, top.tied.len() - 1, tied.len())?;
            check_scalar(&top.shares[index], work.limits)?;
        }
        let rest: Vec<usize> = top
            .tied
            .iter()
            .enumerate()
            .filter(|(position, _)| *position != index)
            .map(|(_, &position)| position)
            .collect();
        let child_probability = top.probability.mul(&top.shares[index]);
        if let Some(work) = work.as_deref() {
            check_scalar(&child_probability, work.limits)?;
        }
        prefix.push(member(top.tied[index]));
        match enter(tied, rest, child_probability, prefix, out, limit)? {
            Some(frame) => stack.push(frame),
            None => {
                prefix.pop();
            }
        }
    }
    Ok(())
}

/// Conditioned draw vectors in canonical order. Fund every new prefix
/// before cloning it on the direct MeanTime route.
#[implements("FR-921-AC-29")]
pub(super) fn joint_draws(
    racers: &[(usize, Vec<(u64, Rational)>)],
    work: &mut window::Arithmetic<'_>,
    given_mean: bool,
) -> Result<Vec<(Vec<u64>, Rational)>, ProbabilityDocumentError> {
    // The given vectors: the product of every racer's conditioned support,
    // each with the product of the conditioned probabilities (FR-204). Each
    // vector is at least one edge, so a product above the edge limit is
    // refused before any vector is built.
    let edge_limit = u64::try_from(work.limits.edges).unwrap_or(u64::MAX);
    let rows = racers.iter().fold(1_u64, |rows, (_, support)| {
        rows.saturating_mul(u64::try_from(support.len()).unwrap_or(u64::MAX))
    });
    if rows > edge_limit {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::Edges,
            bound: edge_limit,
            actual: rows,
        });
    }
    let mut joint = vec![(Vec::<u64>::new(), one())];
    for (_, support) in racers {
        let mut next = Vec::new();
        for (prefix, weight) in &joint {
            for (delay, share) in support {
                if given_mean {
                    charge_work(work.meter, work.cancel, 1)?;
                    let bytes = size_of::<(Vec<u64>, Rational)>().saturating_add(
                        prefix
                            .len()
                            .saturating_add(1)
                            .saturating_mul(size_of::<u64>()),
                    );
                    reserve_storage(work.storage, bytes, work.limits)?;
                    check_scalar(share, work.limits)?;
                } else {
                    poll(work.cancel)?;
                }
                let mut draws = prefix.clone();
                draws.push(*delay);
                let probability = weight.mul(share);
                if given_mean {
                    check_scalar(&probability, work.limits)?;
                }
                next.push((draws, probability));
            }
        }
        joint = next;
    }
    Ok(joint)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::document::tests::limits;
    use filament_exact::{ChargePoint, Incomplete, LimitKind, Meter};
    use ix_trace_rs::trace;

    fn equal_weights(width: usize) -> Vec<Weighted> {
        (0..width)
            .map(|index| {
                let identity = ScheduledIdentity {
                    operation: format!("op{index}"),
                    receiver: filament_exact::ObjectReference::new(
                        crate::fixture_universe(1),
                        crate::fixture_effective(2),
                        filament_exact::ObjectId::new("n").expect("a key"),
                    ),
                    arguments: Vec::new(),
                };
                (identity, one())
            })
            .collect()
    }

    #[trace("FR-921-AC-29")]
    #[test]
    fn a_funded_tie_cannot_build_an_unpaid_fourth_post() {
        let tied = equal_weights(2);
        let run = |bytes| {
            let mut limits = limits();
            limits.storage_bytes = bytes;
            let cancel = Cancel::new();
            let mut meter = Meter::new(limits.accounting).with_cancel(cancel.clone());
            let mut storage = 37;
            let mut work = window::Arithmetic {
                meter: &mut meter,
                storage: &mut storage,
                limits,
                cancel: &cancel,
            };
            admit_tie(&mut work, &[1, 1], 1).expect("fund the tied identities");
            let mut out = Vec::new();
            orders(
                &tied,
                &one(),
                &mut Vec::new(),
                &mut out,
                limits.edges,
                Some(&mut work),
                |i| i,
            )
            .expect("both orderings fit");
            assert_eq!(out.len(), 2);

            // Each identity independently sets its own flag to either value.
            let half = &out[0].1;
            let mut branches = Vec::new();
            push_branch(&mut branches, Some(&mut work), || Ok((one(), [false; 2])))
                .expect("start fits");
            let mut built = 0;
            for &index in &out[0].0 {
                let mut next = Vec::new();
                for (probability, flags) in branches {
                    for value in [false, true] {
                        let result = push_branch(&mut next, Some(&mut work), || {
                            built += 1;
                            let mut post = flags;
                            post[index] = value;
                            Ok((probability.mul(half), post))
                        });
                        if let Err(error) = result {
                            return (Some(error), storage, built, next.len());
                        }
                    }
                }
                branches = next;
            }
            (None, storage, built, branches.len())
        };
        let (stop, full, built, retained) = run(limits().storage_bytes);
        assert!(stop.is_none());
        assert_eq!((built, retained), (6, 4));
        let (stop, consumed, built, retained) = run(full - 1);
        assert!(matches!(stop, Some(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes, bound, actual
        }) if bound == full - 1 && actual == full));
        assert_eq!((built, retained), (5, 3));
        assert_eq!(
            full - consumed,
            u64::try_from(size_of::<(Rational, [bool; 2])>()).expect("small branch")
        );
    }

    #[trace("FR-921-AC-29")]
    #[test]
    fn eight_way_tie_funds_each_order_before_retaining_it() {
        let tied = equal_weights(8);
        let run = |units, bytes| {
            let mut limits = limits();
            limits.edges = 40_320;
            limits.accounting.work_units = units;
            limits.storage_bytes = bytes;
            let cancel = Cancel::new();
            let mut meter = Meter::new(limits.accounting).with_cancel(cancel.clone());
            charge_work(&mut meter, &cancel, 1).expect("caller work prefix");
            let mut storage = 37;
            let mut out = Vec::new();
            let stop = orders(
                &tied,
                &one(),
                &mut Vec::new(),
                &mut out,
                limits.edges,
                Some(&mut window::Arithmetic {
                    meter: &mut meter,
                    storage: &mut storage,
                    limits,
                    cancel: &cancel,
                }),
                |i| i,
            )
            .expect_err("cannot retain all orders");
            (stop, storage, out.len())
        };

        // The caller and eight frames fit. The first complete permutation
        // needs one more unit, before even one output prefix can be copied.
        let (stop, frames, retained) = run(9, limits().storage_bytes);
        assert_eq!(retained, 0);
        let ProbabilityDocumentError::Accounting(cause) = stop else {
            panic!("expected an unpaid order, got {stop:?}");
        };
        assert_eq!(
            *cause,
            Incomplete {
                limit_kind: LimitKind::WorkUnits,
                limit: 9,
                consumed: 9,
                next_charge: Integer::from(1_u64),
                charge_point: ChargePoint::GraphEdge,
            }
        );
        let first = frames
            + u64::try_from(size_of::<Order<usize>>() + size_of::<[usize; 8]>())
                .expect("small order");
        let (stop, consumed, retained) = run(10, first - 1);
        assert_eq!((consumed, retained), (frames, 0));
        assert!(matches!(stop, ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes, bound, actual
        } if bound == first - 1 && actual == first));
        let (_, consumed, retained) = run(10, first);
        assert_eq!((consumed, retained), (first, 1));
    }
}
