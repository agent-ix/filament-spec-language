// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent original-clock law cells for the General elapsed graph.
//! Strict feasibility precedes closure; the original minimum label survives it.

use std::collections::BTreeSet;

use filament_checked::model::task::ClockOp;
use filament_exact::{Cancel, Integer, Meter, Rational};
use fsl_eval::simulation::model::{GuardedStep, PlaceConstraint, TimedSystem};
use ix_trace_rs::implements;

use crate::certificate::zone::{Zone, ZoneError};
use crate::probability_certificate::document::timed::region::CheckerRegion;
use crate::probability_certificate::document::{
    ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityDocumentLimits,
};
use crate::ClockPlace;

type Error = ProbabilityDocumentError;

pub(super) fn unavailable() -> Error {
    Error::Build(Box::new(crate::ExactProbBuildIssue::RegionNotBuilt(
        fsl_eval::simulation::model::RegionCause::DelayWeightedFraction,
    )))
}

fn zone_error(_: ZoneError) -> Error {
    unavailable()
}

/// No budget is restarted at a cell, draw, post, region or graph boundary.
pub(super) struct Budget<'a> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) meter: &'a mut Meter,
    pub(super) storage: &'a mut u64,
}

impl Budget<'_> {
    pub(super) fn work(&mut self, amount: usize) -> Result<(), Error> {
        crate::probability_certificate::document::timed::charge_work(
            self.meter,
            self.cancel,
            u64::try_from(amount).unwrap_or(u64::MAX),
        )
    }

    pub(super) fn retain(&mut self, bytes: usize) -> Result<(), Error> {
        crate::probability_certificate::document::timed::reserve_storage(
            self.storage,
            bytes,
            self.limits,
        )
    }

    fn integer(&self, value: &Integer) -> Result<(), Error> {
        if value.magnitude_bits() > self.limits.scalar_bits {
            return Err(crate::probability_certificate::document::exceeded(
                ProbabilityDocumentLimit::RationalBits,
                self.limits.scalar_bits,
                value.magnitude_bits(),
            ));
        }
        Ok(())
    }

    fn matrix(&mut self, dim: usize) -> Result<(), Error> {
        let cells = dim.checked_mul(dim).ok_or(Error::KeySizeOverflow)?;
        self.work(cells)?;
        let payload =
            usize::try_from(self.limits.scalar_bits.saturating_add(7) / 8).unwrap_or(usize::MAX);
        self.retain(
            cells.saturating_mul(std::mem::size_of::<Option<Integer>>().saturating_add(payload)),
        )
    }

    pub(super) fn ticks(&mut self, physical: &Rational, scale: u64) -> Result<Integer, Error> {
        let scaled = crate::probability_certificate::document::arithmetic(
            filament_exact::RationalArithmetic::Multiply(
                physical,
                &Rational::from_integer(Integer::from(scale)),
            ),
            self.meter,
            self.cancel,
        )?;
        crate::probability_certificate::document::check_scalar(&scaled, self.limits)?;
        if scaled.denominator() != &Integer::from(1_u64) {
            return Err(unavailable());
        }
        Ok(scaled.numerator().clone())
    }
}

/// A current age before the race, or after zero-time tied operations.
/// Fixed values are integral on the independently established full LCD.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Age {
    /// The current object does not hold this authenticated clock place.
    Inactive,
    /// At event timestamp t, the age is t minus this old origin coordinate.
    Origin(usize),
    /// An integral source reset at the current physical event.
    Fixed(Integer),
    /// The exact age is forgotten only after comparison/carry cap closure.
    Above(Integer),
}

/// One nonnegative-clock DBM. Old origins and all proposal timestamps use
/// the same finite shift. It is never exposed as producer-supplied evidence.
#[derive(Clone)]
pub(super) struct LawCell {
    relation: Zone,
    shift: u64,
    proposals: Vec<usize>,
    winner: usize,
    /// Original complete minimum set, not a tie inferred after closure.
    original_tie: Vec<usize>,
}

impl LawCell {
    /// Build the complete source-region relation, before imposing proposals.
    /// `places` is the original ALL-slot clock order; inactive slots remain
    /// absent from live geometry and have no advancing origin coordinate.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn new(
        region: &CheckerRegion,
        live_slots: &[usize],
        caps: &[u64],
        slot_count: usize,
        racers: usize,
        budget: &mut Budget<'_>,
    ) -> Result<(Self, Vec<Age>), Error> {
        budget.work(caps.len())?;
        budget.retain(caps.len().saturating_mul(128))?;
        let places = region.places();
        if live_slots.len() != places.len()
            || caps.len() != places.len()
            || CheckerRegion::from_places(caps, &places).as_ref() != Some(region)
            || caps.contains(&0)
        {
            return Err(unavailable());
        }
        let mut slots = BTreeSet::new();
        for slot in live_slots {
            budget.work(1)?;
            if *slot >= slot_count || !slots.insert(*slot) {
                return Err(unavailable());
            }
        }
        let shift = caps.iter().copied().max().unwrap_or(1);
        let unsaturated = places
            .iter()
            .filter(|place| **place != ClockPlace::Saturated)
            .count();
        let first_proposal = unsaturated.checked_add(1).ok_or(Error::KeySizeOverflow)?;
        let winner = first_proposal
            .checked_add(racers)
            .ok_or(Error::KeySizeOverflow)?;
        let dim = winner.checked_add(1).ok_or(Error::KeySizeOverflow)?;
        budget.matrix(dim)?;
        budget.retain(slot_count.saturating_mul(std::mem::size_of::<Age>()))?;
        budget.retain(racers.saturating_mul(std::mem::size_of::<usize>()))?;
        let mut cell = Self {
            relation: Zone::universe(dim),
            shift,
            proposals: (first_proposal..winner).collect(),
            winner,
            original_tie: Vec::new(),
        };
        let mut ages = vec![Age::Inactive; slot_count];
        let mut next = 1;
        for ((slot, place), cap) in live_slots.iter().zip(&places).zip(caps) {
            budget.work(1)?;
            let age = match *place {
                ClockPlace::Saturated => Age::Above(Integer::from(cap - 1)),
                ClockPlace::Integer(integer) => {
                    let origin = next;
                    next += 1;
                    let value = shift.checked_sub(integer).ok_or_else(unavailable)?;
                    cell.equal_constant(origin, &Integer::from(value), budget)?;
                    Age::Origin(origin)
                }
                ClockPlace::Open { integer, .. } => {
                    let origin = next;
                    next += 1;
                    let upper = shift.checked_sub(integer).ok_or_else(unavailable)?;
                    let lower = upper.checked_sub(1).ok_or_else(unavailable)?;
                    cell.bound(origin, 0, &Integer::from(upper), true, budget)?;
                    cell.bound(0, origin, &Integer::from(lower).neg(), true, budget)?;
                    Age::Origin(origin)
                }
            };
            *ages.get_mut(*slot).ok_or_else(unavailable)? = age;
        }
        for (left, left_place) in places.iter().enumerate() {
            let ClockPlace::Open {
                integer: li,
                class: lc,
            } = left_place
            else {
                continue;
            };
            let left_origin = match ages.get(live_slots[left]) {
                Some(Age::Origin(origin)) => *origin,
                _ => return Err(unavailable()),
            };
            for (right, right_place) in places.iter().enumerate().skip(left + 1) {
                let ClockPlace::Open {
                    integer: ri,
                    class: rc,
                } = right_place
                else {
                    continue;
                };
                let right_origin = match ages.get(live_slots[right]) {
                    Some(Age::Origin(origin)) => *origin,
                    _ => return Err(unavailable()),
                };
                // f_left - f_right = o_right - o_left + ri - li.
                let value = Integer::from(*li).sub(&Integer::from(*ri));
                match lc.cmp(rc) {
                    std::cmp::Ordering::Less => {
                        cell.bound(right_origin, left_origin, &value, true, budget)?
                    }
                    std::cmp::Ordering::Greater => {
                        cell.bound(left_origin, right_origin, &value.neg(), true, budget)?
                    }
                    std::cmp::Ordering::Equal => {
                        cell.bound(right_origin, left_origin, &value, false, budget)?;
                        cell.bound(left_origin, right_origin, &value.neg(), false, budget)?;
                    }
                }
            }
        }
        let shift_value = Integer::from(shift).neg();
        cell.bound(0, winner, &shift_value, false, budget)?;
        for proposal in cell.proposals.clone() {
            cell.bound(0, proposal, &shift_value, false, budget)?;
        }
        Ok((cell, ages))
    }

    fn bound(
        &mut self,
        left: usize,
        right: usize,
        value: &Integer,
        strict: bool,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        budget.integer(value)?;
        budget.matrix(self.relation.dim())?;
        self.relation
            .constrain(left, right, value, strict)
            .map_err(zone_error)
    }

    fn equal_constant(
        &mut self,
        clock: usize,
        value: &Integer,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        self.bound(clock, 0, value, false, budget)?;
        self.bound(0, clock, &value.neg(), false, budget)
    }

    /// The entire public vector is fixed before a free assignment cell is selected.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn given(
        &mut self,
        racer: usize,
        ticks: u64,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        let timestamp = Integer::from(self.shift).add(&Integer::from(ticks));
        let proposal = *self.proposals.get(racer).ok_or_else(unavailable)?;
        self.equal_constant(proposal, &timestamp, budget)
    }

    /// Keep every original identity, including nonwinning proposals. Equal
    /// rounded endpoints never cause this label to be recomputed.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    pub(super) fn minimum(&mut self, tied: &[usize], budget: &mut Budget<'_>) -> Result<(), Error> {
        if !self.original_tie.is_empty()
            || tied.is_empty()
            || tied.windows(2).any(|pair| pair[0] >= pair[1])
            || tied.iter().any(|racer| *racer >= self.proposals.len())
        {
            return Err(unavailable());
        }
        budget.retain(tied.len().saturating_mul(std::mem::size_of::<usize>()))?;
        self.original_tie = tied.to_vec();
        for (racer, proposal) in self.proposals.clone().into_iter().enumerate() {
            if tied.binary_search(&racer).is_ok() {
                self.bound(proposal, self.winner, &Integer::from(0_u64), false, budget)?;
                self.bound(self.winner, proposal, &Integer::from(0_u64), false, budget)?;
            } else {
                self.bound(self.winner, proposal, &Integer::from(0_u64), true, budget)?;
            }
        }
        Ok(())
    }

    fn comparison(
        &mut self,
        left: usize,
        right: usize,
        op: ClockOp,
        value: &Integer,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        match op {
            ClockOp::Less => self.bound(left, right, value, true, budget),
            ClockOp::LessOrEqual => self.bound(left, right, value, false, budget),
            ClockOp::Greater => self.bound(right, left, &value.neg(), true, budget),
            ClockOp::GreaterOrEqual => self.bound(right, left, &value.neg(), false, budget),
            ClockOp::Equal => {
                self.bound(left, right, value, false, budget)?;
                self.bound(right, left, &value.neg(), false, budget)
            }
        }
    }

    fn age_constraint(
        &mut self,
        timestamp: usize,
        age: &Age,
        op: ClockOp,
        value: &Integer,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        match age {
            Age::Origin(origin) => {
                self.comparison(timestamp, *origin, op, value, budget)?;
                Ok(!self.relation.is_empty())
            }
            Age::Fixed(age) => Ok(compare(age, op, value)),
            Age::Above(lower) if value <= lower => {
                Ok(matches!(op, ClockOp::Greater | ClockOp::GreaterOrEqual))
            }
            Age::Above(_) | Age::Inactive => Err(unavailable()),
        }
    }

    /// Read actual source guard/post-invariant atoms, never corner enabledness.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(super) fn constraints(
        &mut self,
        racer: Option<usize>,
        ages: &[Age],
        constraints: &[PlaceConstraint],
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        let timestamp = match racer {
            Some(racer) => *self.proposals.get(racer).ok_or_else(unavailable)?,
            None => self.winner,
        };
        for constraint in constraints {
            budget.work(1)?;
            let age = ages.get(constraint.place()).ok_or_else(unavailable)?;
            let value = budget.ticks(constraint.bound(), scale)?;
            if !self.age_constraint(timestamp, age, constraint.op(), &value, budget)? {
                return Ok(false);
            }
        }
        Ok(!self.relation.is_empty())
    }

    /// COMMIT remains in live geometry, including a Free-only winner whose
    /// closure reaches the least Given endpoint.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    pub(super) fn commit_region(
        &mut self,
        place: ClockPlace,
        bound: u64,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        let origin = Integer::from(self.shift);
        match place {
            ClockPlace::Integer(value) => {
                self.equal_constant(self.winner, &origin.add(&Integer::from(value)), budget)?
            }
            ClockPlace::Open { integer, .. } => {
                self.bound(
                    self.winner,
                    0,
                    &origin.add(&Integer::from(integer).add(&Integer::from(1_u64))),
                    true,
                    budget,
                )?;
                self.bound(
                    0,
                    self.winner,
                    &origin.add(&Integer::from(integer)).neg(),
                    true,
                    budget,
                )?;
            }
            ClockPlace::Saturated => self.bound(
                0,
                self.winner,
                &origin.add(&Integer::from(bound)).neg(),
                true,
                budget,
            )?,
        }
        Ok(!self.relation.is_empty())
    }

    /// Closure is available only after every whole strict source condition
    /// has been conjoined. This creates no probability law or new minimum set.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn close_lawful(
        &self,
        budget: &mut Budget<'_>,
    ) -> Result<Option<ClosedCell>, Error> {
        budget.work(1)?;
        if self.relation.is_empty() || self.original_tie.is_empty() {
            return Ok(None);
        }
        let dim = self.relation.dim();
        budget.matrix(dim)?;
        let Some(relation) = self.relation.nonempty_closed_hull(|amount| {
            crate::probability_certificate::document::timed::charge_work(
                budget.meter,
                budget.cancel,
                amount,
            )
        })?
        else {
            return Ok(None);
        };
        for left in 0..dim {
            for right in 0..dim {
                let entry = relation.bound(left, right).map_err(zone_error)?;
                if let Some((bound, _)) = &entry {
                    budget.integer(bound)?;
                }
            }
        }
        budget.retain(
            self.original_tie
                .len()
                .saturating_mul(std::mem::size_of::<usize>()),
        )?;
        Ok(Some(ClosedCell {
            relation,
            original_tie: self.original_tie.clone(),
        }))
    }
}

pub(super) struct ClosedCell {
    pub(super) relation: Zone,
    pub(super) original_tie: Vec<usize>,
}

fn compare(left: &Integer, op: ClockOp, right: &Integer) -> bool {
    match op {
        ClockOp::Less => left < right,
        ClockOp::LessOrEqual => left <= right,
        ClockOp::Equal => left == right,
        ClockOp::GreaterOrEqual => left >= right,
        ClockOp::Greater => left > right,
    }
}

/// Apply authenticated old-age carries simultaneously, then integral reset
/// overrides. No original operation or current draw is erased by this map.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-19")]
pub(super) fn post_ages(
    timed: &TimedSystem<'_, '_>,
    pre_live: &[bool],
    before: &[Age],
    step: &GuardedStep,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<Age>, Error> {
    if pre_live.len() != before.len() || timed.places().len() != before.len() {
        return Err(unavailable());
    }
    budget.retain(before.len().saturating_mul(std::mem::size_of::<Age>()))?;
    let mut after = before.to_vec();
    let mut assigned = BTreeSet::new();
    for (to, from) in step.carries() {
        budget.work(1)?;
        let source = before.get(*from).ok_or_else(unavailable)?;
        if matches!(source, Age::Inactive) || !assigned.insert(*to) {
            return Err(unavailable());
        }
        *after.get_mut(*to).ok_or_else(unavailable)? = source.clone();
    }
    for (place, reset) in step.resets() {
        budget.work(1)?;
        let reset = budget.ticks(reset, scale)?;
        if reset.is_negative() {
            return Err(unavailable());
        }
        *after.get_mut(*place).ok_or_else(unavailable)? = Age::Fixed(reset);
        assigned.insert(*place);
    }
    for (index, place) in timed.places().iter().enumerate() {
        budget.work(1)?;
        let slot = after.get_mut(index).ok_or_else(unavailable)?;
        if !timed.live(place, step.post()) {
            *slot = Age::Inactive;
        } else if !pre_live[index] && !assigned.contains(&index) {
            return Err(unavailable());
        } else if matches!(slot, Age::Inactive) {
            return Err(unavailable());
        }
    }
    Ok(after)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn general_law_cell_strict_free_winner_keeps_its_original_law_at_a_rounded_given_endpoint() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(&[], &[]).unwrap();
        let (mut cell, ages) = LawCell::new(&region, &[], &[], 0, 2, &mut budget).unwrap();
        assert!(ages.is_empty());
        cell.given(0, 1, &mut budget).unwrap();
        cell.minimum(&[1], &mut budget).unwrap();
        // The free proposal is strictly positive and below the fixed Given1.
        let free = cell.proposals[1];
        cell.bound(0, free, &Integer::from(cell.shift).neg(), true, &mut budget)
            .unwrap();
        assert!(cell
            .commit_region(
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                1,
                &mut budget
            )
            .unwrap());
        let closed = cell.close_lawful(&mut budget).unwrap().unwrap();
        assert_eq!(closed.original_tie, vec![1]);
        let mut endpoint = closed.relation;
        let one = Integer::from(cell.shift + 1);
        endpoint.constrain(free, 0, &one, false).unwrap();
        endpoint.constrain(0, free, &one.neg(), false).unwrap();
        assert!(
            !endpoint.is_empty(),
            "the same numerical endpoint can contain the original strict winner"
        );
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_law_cell_contradictory_whole_strict_cells_do_not_acquire_closure_edges() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(&[], &[]).unwrap();
        let (mut cell, _) = LawCell::new(&region, &[], &[], 0, 2, &mut budget).unwrap();
        cell.given(0, 1, &mut budget).unwrap();
        cell.given(1, 1, &mut budget).unwrap();
        cell.minimum(&[1], &mut budget).unwrap();
        assert!(cell.close_lawful(&mut budget).unwrap().is_none());
    }
}
