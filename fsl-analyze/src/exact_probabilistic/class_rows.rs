// SPDX-License-Identifier: AGPL-3.0-or-later
//! The class rows of a mixed given/free race on the region route (FR-204
//! "Class rows", ADR-038 Argument M): the chain of regions a delay passes
//! over the model clocks and the race timer `w`, each free identity's enabled
//! classes along it, and the joint classes of a row.
//!
//! This module is pure: the guards and invariants are the caller's, given as
//! predicates on a region (a region decides each of them, the subject being
//! diagonal-free). The checker writes its own chain in `fsl-replay`; the two
//! share nothing but the wire type.

#![cfg_attr(
    not(test),
    allow(
        dead_code,
        reason = "wired in QSL-3496 step S2: the mixed race on regions"
    )
)]

use super::region::Region;
use ix_trace_rs::implements;

/// One class of a free identity's delay in a joint class: the number of region
/// time successors from the state's region, and the rank among the identities
/// of equal `steps` (dense from 0; all 0 at an instant).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Class {
    pub(super) steps: u32,
    pub(super) rank: u32,
}

/// The regions a delay passes from `start`, in order, while the invariants
/// hold, until the region repeats (every clock saturated) or `limit` regions.
pub(super) struct Chain {
    regions: Vec<Region>,
    unbounded: bool,
}

impl Chain {
    /// Walk while the source invariants hold, admitting every successor
    /// through the caller's cancellation and construction limits.
    pub(super) fn try_walk<E>(
        start: &Region,
        mut next_allowed: impl FnMut(&Region, usize) -> Result<bool, E>,
    ) -> Result<Self, E> {
        let mut regions = vec![start.clone()];
        let mut unbounded = false;
        loop {
            let last = regions.last().expect("the initial region");
            let next = last.successor();
            if next == *last {
                unbounded = true;
                break;
            }
            if !next_allowed(&next, regions.len())? {
                break;
            }
            regions.push(next);
        }
        Ok(Self { regions, unbounded })
    }
    /// Enumerate classes with a caller's admission check before storing each
    /// row. No cartesian intermediate is allocated.
    #[implements("FR-204-AC-9", "FR-204-AC-11")]
    pub(super) fn joint_bounded<E>(
        &self,
        per_identity: &[Vec<u32>],
        mut admit: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Vec<Vec<Class>>, E> {
        let mut out = Vec::new();
        if per_identity.iter().any(Vec::is_empty) {
            return Ok(out);
        }
        let mut choices = vec![0_usize; per_identity.len()];
        loop {
            let steps: Vec<_> = per_identity
                .iter()
                .zip(&choices)
                .map(|(set, at)| set[*at])
                .collect();
            let mut ranks = vec![0_u32; steps.len()];
            loop {
                let valid = steps.iter().enumerate().all(|(identity, step)| {
                    let rank = ranks[identity];
                    if self.region(*step as usize).is_some_and(Region::is_instant) {
                        rank == 0
                    } else {
                        (0..rank).all(|lower| {
                            steps
                                .iter()
                                .zip(&ranks)
                                .any(|(other, r)| other == step && *r == lower)
                        })
                    }
                });
                if valid {
                    admit(out.len())?;
                    out.push(
                        steps
                            .iter()
                            .zip(&ranks)
                            .map(|(steps, rank)| Class {
                                steps: *steps,
                                rank: *rank,
                            })
                            .collect(),
                    );
                }
                let Some(at) = (0..ranks.len()).rev().find(|at| {
                    !self
                        .region(steps[*at] as usize)
                        .is_some_and(Region::is_instant)
                        && (ranks[*at] as usize + 1)
                            < steps.iter().filter(|step| **step == steps[*at]).count()
                }) else {
                    break;
                };
                ranks[at] += 1;
                ranks[at + 1..].fill(0);
            }
            let Some(at) = (0..choices.len())
                .rev()
                .find(|at| choices[*at] + 1 < per_identity[*at].len())
            else {
                break;
            };
            choices[at] += 1;
            choices[at + 1..].fill(0);
        }
        out.sort();
        Ok(out)
    }
    /// The chain from `start`: a successor joins it only when `admissible`
    /// holds of it. `limit` bounds the walk (a chain is finite: every clock
    /// saturates).
    pub(super) fn walk(
        start: &Region,
        mut admissible: impl FnMut(&Region) -> bool,
        limit: usize,
    ) -> Self {
        let mut regions = vec![start.clone()];
        let mut unbounded = false;
        while regions.len() < limit {
            let last = regions.last().expect("a start region");
            let next = last.successor();
            if next == *last {
                unbounded = true;
                break;
            }
            if !admissible(&next) {
                break;
            }
            regions.push(next);
        }
        Self { regions, unbounded }
    }

    pub(super) fn len(&self) -> usize {
        self.regions.len()
    }

    pub(super) fn region(&self, steps: usize) -> Option<&Region> {
        self.regions.get(steps)
    }

    /// Whether the last region is the unbounded one (all clocks saturated).
    pub(super) fn is_unbounded(&self) -> bool {
        self.unbounded
    }

    /// The `steps` at which `enabled` holds.
    pub(super) fn classes(&self, mut enabled: impl FnMut(&Region) -> bool) -> Vec<u32> {
        self.regions
            .iter()
            .enumerate()
            .filter(|(_, region)| enabled(region))
            .map(|(steps, _)| u32::try_from(steps).unwrap_or(u32::MAX))
            .collect()
    }

    /// The joint classes of free identities whose enabled `steps` are
    /// `per_identity`, in ascending order of the (steps, rank) pairs read in
    /// identity order. Identities of equal `steps` are ordered by a weak order
    /// of their delays (before, equal, after), numbered densely from 0, except
    /// at an instant, where their delays are equal and every rank is 0.
    pub(super) fn joint(&self, per_identity: &[Vec<u32>]) -> Vec<Vec<Class>> {
        let mut out = Vec::new();
        if per_identity.iter().any(Vec::is_empty) {
            return out;
        }
        let mut pick = vec![0_usize; per_identity.len()];
        loop {
            let steps: Vec<u32> = pick
                .iter()
                .zip(per_identity)
                .map(|(at, choices)| choices[*at])
                .collect();
            self.ranked(&steps, &mut out);
            let Some(at) = (0..pick.len())
                .rev()
                .find(|at| pick[*at] + 1 < per_identity[*at].len())
            else {
                break;
            };
            pick[at] += 1;
            pick[at + 1..].iter_mut().for_each(|p| *p = 0);
        }
        out.sort();
        out
    }

    fn ranked(&self, steps: &[u32], out: &mut Vec<Vec<Class>>) {
        // The identities of each distinct `steps`, as indices.
        let mut groups: Vec<(u32, Vec<usize>)> = Vec::new();
        for (identity, step) in steps.iter().enumerate() {
            match groups.iter_mut().find(|(s, _)| s == step) {
                Some((_, members)) => members.push(identity),
                None => groups.push((*step, vec![identity])),
            }
        }
        let orders: Vec<Vec<Vec<u32>>> = groups
            .iter()
            .map(|(step, members)| {
                let instant = self.region(*step as usize).is_some_and(Region::is_instant);
                if instant {
                    vec![vec![0; members.len()]]
                } else {
                    weak_orders(members.len())
                }
            })
            .collect();
        let mut at = vec![0_usize; groups.len()];
        loop {
            let mut ranks = vec![0_u32; steps.len()];
            for ((_, members), (order, choice)) in groups.iter().zip(orders.iter().zip(&at)) {
                for (member, rank) in members.iter().zip(&order[*choice]) {
                    ranks[*member] = *rank;
                }
            }
            out.push(
                steps
                    .iter()
                    .zip(&ranks)
                    .map(|(steps, rank)| Class {
                        steps: *steps,
                        rank: *rank,
                    })
                    .collect(),
            );
            let Some(next) = (0..at.len()).rev().find(|g| at[*g] + 1 < orders[*g].len()) else {
                break;
            };
            at[next] += 1;
            at[next + 1..].iter_mut().for_each(|c| *c = 0);
        }
    }
}

/// The weak orders of `count` identities as dense rank vectors (rank 0 is the
/// earliest, equal delays share a rank): 1, 3 and 13 for 1, 2 and 3.
fn weak_orders(count: usize) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    let mut ranks = vec![0_u32; count];
    loop {
        let top = ranks.iter().copied().max().unwrap_or(0);
        if (0..=top).all(|rank| ranks.contains(&rank)) {
            out.push(ranks.clone());
        }
        let Some(at) = (0..count)
            .rev()
            .find(|at| (ranks[*at] as usize) + 1 < count)
        else {
            break;
        };
        ranks[at] += 1;
        ranks[at + 1..].iter_mut().for_each(|rank| *rank = 0);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay::ClockPlace;
    use ix_trace_rs::trace;

    /// The fixture of FR-204-AC-9 and AC-11: clock `x` (constant 3, cap 4)
    /// and the race timer `w` (the given draw 2, cap 3), both at 0; a free
    /// identity enabled by `x >= 1` under the invariant `x <= 3` (window [1, 3]).
    fn race() -> (Chain, Vec<u32>) {
        let start = Region::of(&[4, 3], &[ClockPlace::Integer(0), ClockPlace::Integer(0)])
            .expect("the start region");
        let x = |region: &Region| match region.places()[0] {
            ClockPlace::Integer(value) => value,
            ClockPlace::Open { integer, .. } => integer,
            ClockPlace::Saturated => 4,
        };
        let chain = Chain::walk(&start, |region| x(region) <= 3, 64);
        let enabled = chain.classes(|region| x(region) >= 1);
        (chain, enabled)
    }

    /// One free identity over `[1, 3]` has five classes (1, (1, 2), 2, (2, 3),
    /// 3): the region chain's steps 2 to 6.
    #[trace("FR-204-AC-9")]
    #[test]
    fn a_free_window_of_one_to_three_has_five_classes() {
        let (_, enabled) = race();
        assert_eq!(enabled, vec![2, 3, 4, 5, 6]);
    }

    /// AC-9: two rows of five classes are 25 actions.
    #[trace("FR-204-AC-9")]
    #[test]
    fn two_rows_of_five_classes_are_25_actions() {
        let (chain, enabled) = race();
        assert_eq!(chain.joint(&[enabled]).len().pow(2), 25);
    }

    /// AC-11: two free identities give 29 joint classes.
    #[trace("FR-204-AC-11")]
    #[test]
    fn two_free_identities_have_29_joint_classes() {
        let (chain, enabled) = race();
        let joint = chain.joint(&[enabled.clone(), enabled]);
        assert_eq!(joint.len(), 29);
        // Both at an instant: 3 x 3 = 9 (the integer-tick rows).
        let instant = |class: &Class| {
            chain
                .region(class.steps as usize)
                .is_some_and(Region::is_instant)
        };
        assert_eq!(
            joint.iter().filter(|row| row.iter().all(instant)).count(),
            9
        );
        // Both open in one cell: 2 cells x 3 orders = 6.
        assert_eq!(
            joint
                .iter()
                .filter(|row| row[0].steps == row[1].steps && !instant(&row[0]))
                .count(),
            6
        );
    }

    /// FR-204 "Class rows": the weak orders of 1, 2 and 3 identities.
    #[trace("FR-204-AC-35")]
    #[test]
    fn identities_in_one_region_have_the_weak_orders_as_classes() {
        assert_eq!(
            [
                weak_orders(1).len(),
                weak_orders(2).len(),
                weak_orders(3).len()
            ],
            [1, 3, 13]
        );
        assert_eq!(weak_orders(2), vec![vec![0, 0], vec![0, 1], vec![1, 0]]);
    }

    /// The race timer makes a given draw a region boundary: with the draw 3/2
    /// (w constant 3 at unit 1/2), no class holds delays on both sides of it.
    #[trace("FR-204-AC-9")]
    #[test]
    fn a_given_draw_is_a_boundary_of_the_chain() {
        // x constant 2 (cap 3) at unit 1/2: x counts half-units; w constant 3.
        let start = Region::of(&[3, 4], &[ClockPlace::Integer(0), ClockPlace::Integer(0)])
            .expect("the start region");
        let chain = Chain::walk(&start, |_| true, 64);
        let at = |region: &Region| match region.places()[1] {
            ClockPlace::Integer(value) => Some(value),
            _ => None,
        };
        // The region where w = 3 (the draw) is an instant of its own.
        assert!(chain
            .classes(|region| at(region) == Some(3))
            .iter()
            .all(|steps| chain
                .region(*steps as usize)
                .is_some_and(Region::is_instant)));
        assert!(chain.is_unbounded());
    }
}
