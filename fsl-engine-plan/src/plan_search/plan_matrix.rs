// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned closed timestamp differences with exact scalar admission.

use std::cmp::Ordering;

use filament_exact::{Integer, Rational};
use fsl_eval::automaton::{
    fund_plan_matrix, plan_clock_ratio, policy_number, AutomatonError, PolicyStateError,
};
use fsl_eval::simulation::model::{plan_zone::JointClockZone, PlanRegionFailure};

use super::timed_regions::PlanZones;

type Stop = PlanRegionFailure;

#[derive(Debug)]
pub(super) enum Bound {
    Finite { value: Integer, strict: bool },
    Infinite,
}

impl Bound {
    pub(super) fn closed(value: Integer) -> Self {
        Self::Finite {
            value,
            strict: false,
        }
    }

    pub(super) fn owned(&self, owner: &PlanZones<'_, '_>) -> Result<Self, Stop> {
        Ok(match self {
            Self::Infinite => Self::Infinite,
            Self::Finite { value, strict } => Self::Finite {
                value: owner.sum(value, &Integer::zero())?,
                strict: *strict,
            },
        })
    }

    fn order(&self, owner: &PlanZones<'_, '_>, right: &Self) -> Result<Ordering, Stop> {
        owner.visit_units(1)?;
        Ok(match (self, right) {
            (Self::Infinite, Self::Infinite) => Ordering::Equal,
            (Self::Infinite, _) => Ordering::Greater,
            (_, Self::Infinite) => Ordering::Less,
            (
                Self::Finite {
                    value: left,
                    strict: a,
                },
                Self::Finite {
                    value: right,
                    strict: b,
                },
            ) => owner.order(left, right)?.then_with(|| b.cmp(a)),
        })
    }

    fn plus(&self, owner: &PlanZones<'_, '_>, other: &Self) -> Result<Self, Stop> {
        owner.visit_units(1)?;
        Ok(match (self, other) {
            (
                Self::Finite {
                    value: left,
                    strict: a,
                },
                Self::Finite {
                    value: right,
                    strict: b,
                },
            ) => Self::Finite {
                value: owner.sum(left, right)?,
                strict: *a || *b,
            },
            _ => Self::Infinite,
        })
    }
}

#[derive(Debug)]
pub(super) struct Matrix {
    size: usize,
    bounds: Vec<Bound>,
    empty: bool,
}

enum Restriction {
    Implied,
    Impossible,
    Tightens,
}

fn invalid() -> Stop {
    AutomatonError::Invariant {
        invariant: "producer-plan-matrix-uses-original-coordinate-indices",
    }
    .into()
}

impl Matrix {
    pub(super) fn universe(owner: &mut PlanZones<'_, '_>, size: usize) -> Result<Self, Stop> {
        let mut bounds = Vec::new();
        let entries = size.checked_mul(size).ok_or_else(invalid)?;
        owner.reserve(&mut bounds, entries)?;
        owner.visit_units(entries)?;
        bounds.resize_with(entries, || Bound::Infinite);
        for index in 0..size {
            owner.visit_units(2)?;
            bounds[index] = Bound::closed(Integer::zero());
            bounds[index * size + index] = Bound::closed(Integer::zero());
        }
        Ok(Self {
            size,
            bounds,
            empty: false,
        })
    }

    pub(super) fn dim(&self) -> usize {
        self.size
    }

    pub(super) fn is_empty(&self) -> bool {
        self.empty
    }

    pub(super) fn bound(&self, row: usize, column: usize) -> Result<&Bound, Stop> {
        if row >= self.size || column >= self.size {
            return Err(invalid());
        }
        Ok(&self.bounds[row * self.size + column])
    }

    pub(super) fn copied(&self, owner: &mut PlanZones<'_, '_>) -> Result<Self, Stop> {
        let mut bounds = Vec::new();
        owner.reserve(&mut bounds, self.bounds.len())?;
        for bound in &self.bounds {
            owner.visit_units(1)?;
            bounds.push(bound.owned(owner)?);
        }
        Ok(Self {
            size: self.size,
            bounds,
            empty: self.empty,
        })
    }

    pub(super) fn agrees(&self, owner: &PlanZones<'_, '_>, other: &Self) -> Result<bool, Stop> {
        if self.size != other.size || self.empty != other.empty {
            return Ok(false);
        }
        for (left, right) in self.bounds.iter().zip(&other.bounds) {
            if !left.order(owner, right)?.is_eq() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn append_timestamp(&self, owner: &mut PlanZones<'_, '_>) -> Result<Self, Stop> {
        let mut extended = Self::universe(owner, self.size.checked_add(1).ok_or_else(invalid)?)?;
        for row in 0..self.size {
            for column in 0..self.size {
                owner.visit_units(1)?;
                extended.bounds[row * extended.size + column] =
                    self.bound(row, column)?.owned(owner)?;
            }
            owner.visit_units(1)?;
            extended.bounds[row * extended.size + self.size] = self.bound(row, 0)?.owned(owner)?;
        }
        extended.empty = self.empty;
        Ok(extended)
    }

    pub(super) fn elapse(&mut self, owner: &PlanZones<'_, '_>) -> Result<(), Stop> {
        for index in 1..self.size {
            owner.visit_units(1)?;
            self.bounds[index * self.size] = Bound::Infinite;
        }
        Ok(())
    }

    pub(super) fn narrow(
        &mut self,
        owner: &PlanZones<'_, '_>,
        row: usize,
        column: usize,
        bound: &Bound,
    ) -> Result<(), Stop> {
        match self.classify(owner, row, column, bound)? {
            Restriction::Implied => Ok(()),
            Restriction::Impossible => {
                self.empty = true;
                Ok(())
            }
            Restriction::Tightens => self.close_at(owner, row, column, bound),
        }
    }

    pub(super) fn restricted(
        &self,
        owner: &mut PlanZones<'_, '_>,
        row: usize,
        column: usize,
        bound: &Bound,
    ) -> Result<Option<Self>, Stop> {
        match self.classify(owner, row, column, bound)? {
            Restriction::Impossible => Ok(None),
            Restriction::Implied => self.copied(owner).map(Some),
            Restriction::Tightens => {
                let mut zone = self.copied(owner)?;
                zone.close_at(owner, row, column, bound)?;
                Ok(Some(zone))
            }
        }
    }

    fn classify(
        &self,
        owner: &PlanZones<'_, '_>,
        row: usize,
        column: usize,
        bound: &Bound,
    ) -> Result<Restriction, Stop> {
        if self.empty {
            return Ok(Restriction::Impossible);
        }
        if !bound.order(owner, self.bound(row, column)?)?.is_lt() {
            return Ok(Restriction::Implied);
        }
        let reverse = self.bound(column, row)?;
        let cycle = bound.plus(owner, reverse)?;
        if cycle.order(owner, &Bound::closed(Integer::zero()))?.is_lt() {
            return Ok(Restriction::Impossible);
        }
        Ok(Restriction::Tightens)
    }

    fn close_at(
        &mut self,
        owner: &PlanZones<'_, '_>,
        row: usize,
        column: usize,
        bound: &Bound,
    ) -> Result<(), Stop> {
        self.bounds[row * self.size + column] = bound.owned(owner)?;
        for endpoint in [row, column] {
            for earlier in 0..self.size {
                for later in 0..self.size {
                    let candidate = self
                        .bound(earlier, endpoint)?
                        .plus(owner, self.bound(endpoint, later)?)?;
                    if candidate.order(owner, self.bound(earlier, later)?)?.is_lt() {
                        self.bounds[earlier * self.size + later] = candidate;
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn double(&mut self, owner: &PlanZones<'_, '_>) -> Result<(), Stop> {
        for bound in &mut self.bounds {
            owner.visit_units(1)?;
            if let Bound::Finite { value, .. } = bound {
                *value = owner.sum(value, value)?;
            }
        }
        Ok(())
    }
}

impl PlanZones<'_, '_> {
    pub(super) fn sum(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.scalar(|admission| left.add_reserved(right, admission))
    }

    pub(super) fn difference(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.scalar(|admission| left.sub_reserved(right, admission))
    }

    pub(super) fn order(&self, left: &Integer, right: &Integer) -> Result<Ordering, Stop> {
        policy_number(self.system, |mut funding| {
            left.compare_with_funding(right, &mut funding)
        })
        .map_err(Into::into)
    }

    pub(super) fn ratio(&self, value: &Integer, scale: &Integer) -> Result<Rational, Stop> {
        plan_clock_ratio(self.system, value, scale).map_err(Into::into)
    }

    pub(super) fn scalar(
        &self,
        operation: impl FnOnce(
            &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        ) -> Result<Integer, filament_exact::IntegerReserveError>,
    ) -> Result<Integer, Stop> {
        let value = fund_plan_matrix(self.system, |admission, _| operation(admission))?.map_err(
            |original| match original {
                filament_exact::IntegerReserveError::Denied => PolicyStateError::Invalid,
                filament_exact::IntegerReserveError::Allocation { requested } => {
                    PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Allocation {
                        requested,
                    })
                }
            },
        )?;
        fund_plan_matrix(self.system, |admission, _| admission.integer(&value))?
            .map_err(PolicyStateError::from)?;
        Ok(value)
    }
}
