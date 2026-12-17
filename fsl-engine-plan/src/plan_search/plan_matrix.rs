// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned closed timestamp differences with exact scalar admission.

use std::cmp::Ordering;

use filament_exact::{Integer, NonZeroInteger, Rational};
use fsl_engine_kernel::zone_check::dbm::Dbm;
use fsl_eval::automaton::{
    fund_plan_matrix, plan_clock_bound, plan_clock_ratio, policy_number, AutomatonError,
    PolicyStateError,
};
use fsl_eval::simulation::model::{plan_zone::JointClockZone, PlanRegionFailure};
use fsl_replay_base::plan_certificate_transport::TimedCertificateCell;
use ix_trace_rs::implements;

use super::timed_regions::PlanZones;

type Stop = PlanRegionFailure;

#[derive(Debug)]
pub(super) enum PlanClockBound {
    Finite { value: Integer, strict: bool },
    Infinite,
}

impl PlanClockBound {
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
    bounds: Vec<PlanClockBound>,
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
        bounds.resize_with(entries, || PlanClockBound::Infinite);
        for index in 0..size {
            owner.visit_units(2)?;
            bounds[index] = PlanClockBound::closed(Integer::zero());
            bounds[index * size + index] = PlanClockBound::closed(Integer::zero());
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

    pub(super) fn bound(&self, row: usize, column: usize) -> Result<&PlanClockBound, Stop> {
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

    pub(super) fn from_schedule(owner: &mut PlanZones<'_, '_>, zone: &Dbm) -> Result<Self, Stop> {
        let size = zone.dim();
        let mut bounds = Vec::new();
        owner.reserve(&mut bounds, size.checked_mul(size).ok_or_else(invalid)?)?;
        for left in 0..size {
            for right in 0..size {
                bounds.push(match owner.witness_bound(zone, left, right, false)? {
                    Some((value, strict)) => PlanClockBound::Finite { value, strict },
                    None => PlanClockBound::Infinite,
                });
            }
        }
        Ok(Self {
            size,
            bounds,
            empty: zone.is_empty(),
        })
    }

    pub(super) fn elapse(&mut self, owner: &PlanZones<'_, '_>) -> Result<(), Stop> {
        for index in 1..self.size {
            owner.visit_units(1)?;
            self.bounds[index * self.size] = PlanClockBound::Infinite;
        }
        Ok(())
    }

    pub(super) fn narrow(
        &mut self,
        owner: &PlanZones<'_, '_>,
        row: usize,
        column: usize,
        bound: &PlanClockBound,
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
        bound: &PlanClockBound,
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
        bound: &PlanClockBound,
    ) -> Result<Restriction, Stop> {
        if self.empty {
            return Ok(Restriction::Impossible);
        }
        if !bound.order(owner, self.bound(row, column)?)?.is_lt() {
            return Ok(Restriction::Implied);
        }
        let reverse = self.bound(column, row)?;
        let cycle = bound.plus(owner, reverse)?;
        if cycle.order(owner, &PlanClockBound::closed(Integer::zero()))?.is_lt() {
            return Ok(Restriction::Impossible);
        }
        Ok(Restriction::Tightens)
    }

    fn close_at(
        &mut self,
        owner: &PlanZones<'_, '_>,
        row: usize,
        column: usize,
        bound: &PlanClockBound,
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
            if let PlanClockBound::Finite { value, .. } = bound {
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

impl PlanZones<'_, '_> {
    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(super) fn retain_dense_cell(
        &mut self,
        zone: &Matrix,
        rejects: bool,
    ) -> Result<TimedCertificateCell, PlanRegionFailure> {
        let dim = zone.dim();
        let mut cell = Vec::new();
        self.reserve(&mut cell, dim.checked_mul(dim).ok_or_else(invalid)?)?;
        for left in 0..dim {
            for right in 0..dim {
                self.visit()?;
                let bound = zone.bound(left, right)?.owned(self)?;
                cell.push(match bound {
                    PlanClockBound::Finite { value, strict } => Some((value, strict)),
                    PlanClockBound::Infinite => None,
                });
            }
        }
        Ok((cell, rejects))
    }
    /// Solve the whole retained path, fixing one exact difference at a time.
    /// For elapsed minimization fix total time first, without extrapolating it.
    pub(super) fn witness_dense(
        &mut self,
        mut zone: Matrix,
        minimize_elapsed: bool,
    ) -> Result<(Vec<Rational>, Rational, bool), PlanRegionFailure> {
        let mut scale = self.sum(self.scale, &Integer::zero())?;
        let (lower, open) = self.lower(&zone, 0, self.cut)?;
        let endpoint = self.ratio(&lower, &scale)?;
        if minimize_elapsed && self.cut != 0 {
            self.fix_dense_difference(&mut zone, 0, self.cut, &mut scale)?;
        }
        let mut delays = Vec::new();
        self.reserve(&mut delays, self.cut)?;
        for position in 1..=self.cut {
            delays.push(self.fix_dense_difference(
                &mut zone,
                position - 1,
                position,
                &mut scale,
            )?);
        }
        Ok((delays, endpoint, !open))
    }

    fn fix_dense_difference(
        &mut self,
        zone: &mut Matrix,
        earlier: usize,
        later: usize,
        scale: &mut Integer,
    ) -> Result<Rational, PlanRegionFailure> {
        self.visit()?;
        let (low, open) = self.lower(zone, earlier, later)?;
        let value = if open {
            let grid = self.sum(&low, &Integer::one())?;
            let high = match zone.bound(later, earlier)? {
                PlanClockBound::Finite { value, .. } if self.order(value, &grid)?.is_lt() => value,
                _ => &grid,
            };
            let sum = self.sum(&low, high)?;
            let two = Integer::from(2_u64);
            if sum.is_even() {
                let divisor = NonZeroInteger::try_from(&two).map_err(|_| invalid())?;
                self.scalar(|budget| sum.exact_div_reserved(divisor, budget))?
            } else {
                zone.double(self)?;
                *scale = self.sum(scale, scale)?;
                sum
            }
        } else {
            low
        };
        let negative = self.difference(&Integer::zero(), &value)?;
        let exact = self.ratio(&value, scale)?;
        zone.narrow(self, later, earlier, &PlanClockBound::closed(value))?;
        zone.narrow(self, earlier, later, &PlanClockBound::closed(negative))?;
        if zone.is_empty() {
            return Err(invalid());
        }
        Ok(exact)
    }

    fn lower(
        &self,
        zone: &Matrix,
        earlier: usize,
        later: usize,
    ) -> Result<(Integer, bool), PlanRegionFailure> {
        match zone.bound(earlier, later)? {
            PlanClockBound::Finite { value, strict } => {
                Ok((self.difference(&Integer::zero(), value)?, *strict))
            }
            PlanClockBound::Infinite => Err(invalid()),
        }
    }
    pub(super) fn intersect_dense(
        &mut self,
        zone: &Matrix,
        position: usize,
        start: usize,
        bound: &Rational,
        reversed: bool,
        strict: bool,
    ) -> Result<Option<Matrix>, Stop> {
        let (left, right, value) =
            plan_clock_bound(self.system, self.scale, self.cut, position, start, bound)?;
        let (left, right, value) = if reversed {
            (right, left, self.difference(&Integer::zero(), &value)?)
        } else {
            (left, right, value)
        };
        zone.restricted(self, left, right, &PlanClockBound::Finite { value, strict })
    }
}
