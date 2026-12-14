// SPDX-License-Identifier: AGPL-3.0-or-later
//! The class rows of a mixed given/free race on the region route (FR-204
//! "Class rows", ADR-038 Argument M): the chain of regions a delay passes
//! over the model clocks and the race timer `w`, each free identity's enabled
//! classes along it, and the joint classes of a row.
//!
//! This module is pure: the guards and invariants are the caller's, given as
//! predicates on a region (a region decides each of them, the subject being
//! diagonal-free). The checker writes its own chain in `fsl-replay-certificate-check`; the two
//! share nothing but the wire type.

use super::region::Region;
use fsl_replay_base::product_action::ClassDelta;
use ix_trace_rs::implements;

/// The selected region of a mixed race for the concrete witness realiser.
#[implements("FR-204-AC-10", "FR-202-AC-8")]
pub fn target(
    caps: &[u64],
    places: &[fsl_replay_base::probability_certificate::region_key::types::ClockPlace],
    timer_cap: u64,
    steps: u32,
) -> Option<Vec<fsl_replay_base::probability_certificate::region_key::types::ClockPlace>> {
    let mut region = Region::of(caps, places)?.with_timer(timer_cap)?;
    for _ in 0..steps {
        region = region.successor();
    }
    Some(region.places())
}

/// The regions a delay passes from `start`, in order, while the invariants
/// hold, until the region repeats (every clock saturated) or `limit` regions.
pub(super) struct Chain {
    regions: Vec<Region>,
}

impl Chain {
    /// Walk while the source invariants hold, admitting every successor
    /// through the caller's cancellation and construction limits.
    pub(super) fn try_walk<E>(
        start: &Region,
        mut next_allowed: impl FnMut(&Region, usize) -> Result<bool, E>,
    ) -> Result<Self, E> {
        let mut regions = vec![start.clone()];
        loop {
            let last = regions.last().expect("the initial region");
            let next = last.successor();
            if next == *last {
                break;
            }
            if !next_allowed(&next, regions.len())? {
                break;
            }
            regions.push(next);
        }
        Ok(Self { regions })
    }
    /// Enumerate classes with work checks on candidate validation and an
    /// admission check before storing each row. Rejected rank vectors still
    /// consume work. No cartesian intermediate is allocated.
    #[implements("FR-204-AC-9", "FR-204-AC-11")]
    pub(super) fn joint_bounded<E>(
        &self,
        per_identity: &[Vec<u32>],
        mut work: impl FnMut() -> Result<(), E>,
        mut admit: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Vec<Vec<ClassDelta>>, E> {
        let mut out = Vec::new();
        if per_identity.iter().any(Vec::is_empty) {
            return Ok(out);
        }
        let mut choices = vec![0_usize; per_identity.len()];
        loop {
            work()?;
            let steps: Vec<_> = per_identity
                .iter()
                .zip(&choices)
                .map(|(set, at)| set[*at])
                .collect();
            let mut ranks = vec![0_u32; steps.len()];
            loop {
                work()?;
                let valid = 'valid: {
                    for (identity, step) in steps.iter().enumerate() {
                        work()?;
                        let rank = ranks[identity];
                        if self.region(*step as usize).is_some_and(Region::is_instant) {
                            if rank != 0 {
                                break 'valid false;
                            }
                        } else {
                            for lower in 0..rank {
                                let mut found = false;
                                for (other, r) in steps.iter().zip(&ranks) {
                                    work()?;
                                    if other == step && *r == lower {
                                        found = true;
                                        break;
                                    }
                                }
                                if !found {
                                    break 'valid false;
                                }
                            }
                        }
                    }
                    break 'valid true;
                };
                if valid {
                    admit(out.len())?;
                    out.push(
                        steps
                            .iter()
                            .zip(&ranks)
                            .map(|(steps, rank)| ClassDelta {
                                steps: *steps,
                                rank: *rank,
                            })
                            .collect(),
                    );
                }
                let mut next = None;
                for at in (0..ranks.len()).rev() {
                    work()?;
                    if self
                        .region(steps[at] as usize)
                        .is_some_and(Region::is_instant)
                    {
                        continue;
                    }
                    let mut same = 0;
                    for step in &steps {
                        work()?;
                        same += usize::from(*step == steps[at]);
                    }
                    if (ranks[at] as usize + 1) < same {
                        next = Some(at);
                        break;
                    }
                }
                let Some(at) = next else {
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
        work()?;
        out.sort();
        work()?;
        Ok(out)
    }
    /// The chain from `start`: a successor joins it only when `admissible`
    /// holds of it. `limit` bounds the walk (a chain is finite: every clock
    /// saturates).
    #[cfg(test)]
    pub(super) fn walk(
        start: &Region,
        mut admissible: impl FnMut(&Region) -> bool,
        limit: usize,
    ) -> Self {
        let mut regions = vec![start.clone()];
        while regions.len() < limit {
            let last = regions.last().expect("a start region");
            let next = last.successor();
            if next == *last {
                break;
            }
            if !admissible(&next) {
                break;
            }
            regions.push(next);
        }
        Self { regions }
    }

    pub(super) fn len(&self) -> usize {
        self.regions.len()
    }

    pub(super) fn region(&self, steps: usize) -> Option<&Region> {
        self.regions.get(steps)
    }

    /// Whether the last region is the unbounded one (all clocks saturated).
    #[cfg(test)]
    pub(super) fn is_unbounded(&self) -> bool {
        self.regions.last().is_some_and(Region::is_unbounded)
    }

    /// The `steps` at which `enabled` holds.
    #[cfg(test)]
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
    #[cfg(test)]
    pub(super) fn joint(&self, per_identity: &[Vec<u32>]) -> Vec<Vec<ClassDelta>> {
        self.joint_bounded(
            per_identity,
            || Ok::<_, std::convert::Infallible>(()),
            |_| Ok(()),
        )
        .expect("infallible admission")
    }
}

/// The weak orders of `count` identities as dense rank vectors (rank 0 is the
/// earliest, equal delays share a rank): 1, 3 and 13 for 1, 2 and 3.
#[cfg(test)]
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
    use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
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
        let instant = |class: &ClassDelta| {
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

    #[trace("FR-204-AC-11")]
    #[test]
    fn class_admission_stops_before_the_row_past_the_bound_is_stored() {
        let (chain, enabled) = race();
        let sets = [enabled.clone(), enabled];
        let mut admitted = 0;
        let stopped = chain.joint_bounded(
            &sets,
            || Ok(()),
            |count| {
                if count == 28 {
                    return Err(count);
                }
                admitted += 1;
                Ok(())
            },
        );
        assert_eq!(stopped, Err(28));
        assert_eq!(admitted, 28);
        assert_eq!(
            chain
                .joint_bounded(
                    &sets,
                    || Ok(()),
                    |count| if count >= 29 { Err(count) } else { Ok(()) }
                )
                .expect("exactly the 29 rows")
                .len(),
            29
        );
    }

    #[trace("FR-877-AC-22")]
    #[test]
    fn class_candidate_work_stops_before_a_partial_large_row_is_emitted() {
        use filament_exact::{Charge, ChargePoint, Integer, LimitKind, Meter};

        let (chain, _) = race();
        let sets = vec![vec![1]; 64];
        let mut limits = fsl_replay_base::limits::AccountingLimits::default().0;
        limits.work_units = 32;
        let mut meter = Meter::new(limits);
        let mut admitted = 0;
        let stopped = chain.joint_bounded(
            &sets,
            || meter.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one())),
            |_| {
                admitted += 1;
                Ok(())
            },
        );
        assert_eq!(
            stopped
                .expect_err("candidate validation consumes the work budget")
                .limit_kind,
            LimitKind::WorkUnits
        );
        assert_eq!(admitted, 0, "no partially validated class row is retained");
    }

    #[trace("FR-877-AC-22")]
    #[test]
    fn cancellation_after_two_rows_precedes_the_large_invalid_rank_suffix() {
        use filament_exact::{Cancel, CancelCause};

        let (chain, _) = race();
        let sets = vec![vec![1]; 100_000];
        let cancel = Cancel::new();
        let mut admitted = 0;
        let stopped = chain.joint_bounded(
            &sets,
            || {
                if cancel.poll() {
                    Err(CancelCause::Requested)
                } else {
                    Ok(())
                }
            },
            |_| {
                admitted += 1;
                if admitted == 2 {
                    cancel.cancel(CancelCause::Requested);
                }
                Ok(())
            },
        );
        assert_eq!(stopped, Err(CancelCause::Requested));
        assert_eq!(admitted, 2, "cancellation prevents further row retention");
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
