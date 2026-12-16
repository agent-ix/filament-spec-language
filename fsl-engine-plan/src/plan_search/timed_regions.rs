// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's original DBM algebra for one dense native plan word.

use super::plan_matrix::{Bound, Matrix};
use filament_exact::{Cancel, Integer, NonZeroInteger, ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{
    fund_plan_matrix, grow_policy_storage, plan_clock_bound, plan_clock_scale, policy_states_equal,
    policy_timed_initial, AutomatonError, PolicyStateError,
};
use fsl_eval::simulation::model::plan_zone::JointClockZone;
use fsl_eval::simulation::model::{
    native_plan_regions, ModelSimState, ModelSystem, PlanRegionFailure, TimedSystem,
};
use fsl_replay_base::plan_certificate_transport::TimedCertificateCell;
use ix_trace_rs::implements;

pub(super) struct PlanZones<'s, 'a> {
    pub(super) system: &'s ModelSystem<'a>,
    pub(super) cancel: &'s Cancel,
    pub(super) scale: &'s Integer,
    pub(super) cut: usize,
}

impl PlanZones<'_, '_> {
    pub(super) fn universe(&mut self) -> Result<Matrix, PlanRegionFailure> {
        let dim = self.cut.checked_add(1).ok_or_else(capacity)?;
        Matrix::universe(self, dim)
    }

    pub(super) fn visit_units(&self, units: usize) -> Result<(), PlanRegionFailure> {
        fund_plan_matrix(self.system, |admission, _| admission.work(units as u64))?
            .map_err(|_| PolicyStateError::Invalid)?;
        Ok(())
    }

    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(super) fn retain_cell(
        &mut self,
        zone: &Matrix,
        rejects: bool,
    ) -> Result<TimedCertificateCell, PlanRegionFailure> {
        let dim = zone.dim();
        let mut cell = Vec::new();
        self.reserve(&mut cell, dim.checked_mul(dim).ok_or_else(capacity)?)?;
        for left in 0..dim {
            for right in 0..dim {
                self.visit()?;
                let bound = zone.bound(left, right)?.owned(self)?;
                cell.push(match bound {
                    Bound::Finite { value, strict } => Some((value, strict)),
                    Bound::Infinite => None,
                });
            }
        }
        Ok((cell, rejects))
    }

    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
    pub(super) fn extend_timestamps(
        &mut self,
        parent: &Matrix,
    ) -> Result<Matrix, PlanRegionFailure> {
        let new = parent.dim().checked_add(1).ok_or_else(capacity)?;
        if self.cut.checked_add(1) != Some(new) {
            return Err(broken());
        }
        parent.append_timestamp(self)
    }

    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
    pub(super) fn membership_bound(
        &self,
        zone: &Matrix,
        left: usize,
        right: usize,
    ) -> Result<Option<(Rational, bool)>, PlanRegionFailure> {
        match zone.bound(left, right)? {
            Bound::Finite { value, strict } => Ok(Some((self.ratio(value, self.scale)?, *strict))),
            Bound::Infinite => Ok(None),
        }
    }

    /// Solve the whole retained path, fixing one exact difference at a time.
    /// For elapsed minimization fix total time first, without extrapolating it.
    pub(super) fn witness(
        &mut self,
        mut zone: Matrix,
        minimize_elapsed: bool,
    ) -> Result<(Vec<Rational>, Rational, bool), PlanRegionFailure> {
        let mut scale = self.sum(self.scale, &Integer::zero())?;
        let (lower, open) = self.lower(&zone, 0, self.cut)?;
        let endpoint = self.ratio(&lower, &scale)?;
        if minimize_elapsed && self.cut != 0 {
            self.fix_difference(&mut zone, 0, self.cut, &mut scale)?;
        }
        let mut delays = Vec::new();
        self.reserve(&mut delays, self.cut)?;
        for position in 1..=self.cut {
            delays.push(self.fix_difference(&mut zone, position - 1, position, &mut scale)?);
        }
        Ok((delays, endpoint, !open))
    }

    fn fix_difference(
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
                Bound::Finite { value, .. } if self.order(value, &grid)?.is_lt() => value,
                _ => &grid,
            };
            let sum = self.sum(&low, high)?;
            let two = Integer::from(2_u64);
            if sum.is_even() {
                let divisor = NonZeroInteger::try_from(&two).map_err(|_| broken())?;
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
        zone.narrow(self, later, earlier, &Bound::closed(value))?;
        zone.narrow(self, earlier, later, &Bound::closed(negative))?;
        if zone.is_empty() {
            return Err(broken());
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
            Bound::Finite { value, strict } => {
                Ok((self.difference(&Integer::zero(), value)?, *strict))
            }
            Bound::Infinite => Err(broken()),
        }
    }
}

impl JointClockZone for PlanZones<'_, '_> {
    type Zone = Matrix;
    type Stop = PlanRegionFailure;

    fn reserve<T>(&mut self, entries: &mut Vec<T>, additional: usize) -> Result<(), Self::Stop> {
        grow_policy_storage(entries, additional, &mut self.system.evaluation_meter())?;
        Ok(())
    }

    fn visit(&mut self) -> Result<(), Self::Stop> {
        self.visit_units(1)
    }

    fn cancel(&self) -> &Cancel {
        self.cancel
    }

    fn copy_zone(&mut self, zone: &Matrix) -> Result<Matrix, Self::Stop> {
        zone.copied(self)
    }

    fn intersect(
        &mut self,
        zone: &Matrix,
        position: usize,
        start: usize,
        bound: &Rational,
        reversed: bool,
        strict: bool,
    ) -> Result<Option<Matrix>, Self::Stop> {
        let (left, right, value) =
            plan_clock_bound(self.system, self.scale, self.cut, position, start, bound)?;
        let (left, right, value) = if reversed {
            (right, left, self.difference(&Integer::zero(), &value)?)
        } else {
            (left, right, value)
        };
        zone.restricted(self, left, right, &Bound::Finite { value, strict })
    }
}

fn capacity() -> PlanRegionFailure {
    PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Capacity {
        requested: usize::MAX,
    })
    .into()
}

fn broken() -> PlanRegionFailure {
    AutomatonError::Invariant {
        invariant: "producer-plan-region-uses-its-original-timestamps",
    }
    .into()
}

#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub(super) fn partition_goal_comparisons<'system, 'model>(
    owner: &mut PlanZones<'system, 'model>,
    zone: Matrix,
    cut: usize,
    goals: &[(bool, Rational)],
    mut emit: impl FnMut(&mut PlanZones<'system, 'model>, Matrix) -> Result<(), PlanRegionFailure>,
) -> Result<(), PlanRegionFailure> {
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push(zone);
    for (step, bound) in goals {
        if *step {
            for position in 1..=cut {
                cells = refine_goal(owner, cells, position, position - 1, bound)?;
            }
        } else {
            cells = refine_goal(owner, cells, cut, 0, bound)?;
        }
    }
    for cell in cells {
        emit(owner, cell)?;
    }
    Ok(())
}

#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn refine_goal(
    owner: &mut PlanZones<'_, '_>,
    cells: Vec<Matrix>,
    position: usize,
    start: usize,
    bound: &Rational,
) -> Result<Vec<Matrix>, PlanRegionFailure> {
    use filament_checked::model::task::ClockOp;
    use fsl_eval::simulation::model::plan_zone::restrict_clock;
    let mut refined = Vec::new();
    for cell in cells {
        owner.visit()?;
        for operator in [ClockOp::Equal, ClockOp::Less, ClockOp::Greater] {
            if let Some(part) = restrict_clock(owner, &cell, position, start, operator, bound)? {
                owner.reserve(&mut refined, 1)?;
                refined.push(part);
            }
        }
    }
    Ok(refined)
}

/// Native model cells at one cut, before any policy reads a state or capture.
#[derive(Debug)]
pub(super) struct Regions {
    pub(super) scale: Integer,
    pub(super) cut: usize,
    pub(super) phases: Vec<Matrix>,
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19")]
pub(super) fn native_regions<'a, 'state>(
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    timed: &TimedSystem<'_, '_>,
    states: impl ExactSizeIterator<Item = &'state ModelSimState> + Clone,
    invocations: impl ExactSizeIterator<Item = (&'a ModelTransition, &'a ObjectReference, &'a [Value])>,
    goals: &[(bool, Rational)],
    policy_bounds: impl IntoIterator<Item = &'a Rational>,
) -> Result<Option<Regions>, PlanRegionFailure> {
    let initial = policy_timed_initial(timed)?.map_err(|stop| {
        PlanRegionFailure::from(fsl_eval::simulation::model::TimedStop::Expansion(stop))
    })?;
    let Some(first) = states.clone().next() else {
        return Err(broken());
    };
    let mut matched = None;
    for state in initial {
        if policy_states_equal(
            system,
            state.discrete(),
            first,
            &mut system.evaluation_meter(),
        )? {
            matched = Some(state);
            break;
        }
    }
    let Some(initial) = matched else {
        return Ok(None);
    };
    let scale = plan_clock_scale(
        timed,
        goals
            .iter()
            .map(|(_, bound)| bound)
            .chain(policy_bounds.into_iter().map(|bound| &*bound)),
    )?;
    let cut = invocations.len();
    let mut owner = PlanZones {
        system,
        cancel,
        scale: &scale,
        cut,
    };
    let mut phases = Vec::new();
    let root = owner.universe()?;
    native_plan_regions(
        timed,
        &initial,
        None,
        states,
        invocations,
        &mut owner,
        root,
        |owner, zone, _| {
            partition_goal_comparisons(owner, zone, cut, goals, |owner, cell| {
                owner.reserve(&mut phases, 1)?;
                phases.push(cell);
                Ok(())
            })
        },
    )?;
    Ok((!phases.is_empty()).then_some(Regions { scale, cut, phases }))
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19")]
pub(super) fn schedules(
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    regions: Regions,

    minimize_elapsed: bool,
) -> Result<
    (
        Vec<(Vec<Rational>, Rational, bool)>,
        Vec<TimedCertificateCell>,
    ),
    PlanRegionFailure,
> {
    let Regions { scale, cut, phases } = regions;
    let mut owner = PlanZones {
        system,
        cancel,
        scale: &scale,
        cut,
    };
    let mut retained = Vec::new();
    let mut cells = Vec::new();
    for zone in phases {
        let cell = owner.retain_cell(&zone, false)?;
        owner.reserve(&mut cells, 1)?;
        cells.push(cell);
        let witness = owner.witness(zone, minimize_elapsed)?;
        owner.reserve(&mut retained, 1)?;
        retained.push(witness);
    }
    Ok((retained, cells))
}
