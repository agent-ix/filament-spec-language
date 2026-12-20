// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently reconstruct the exact cells of a native dense plan word.

mod coverage;
pub(super) mod policies;

use crate::plan_certificate_transport::TimedCertificateCell;
use filament_exact::{Cancel, Integer, IntegerArithmetic, ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{
    plan_clock_scale, policy_states_equal, policy_timed_initial, AutomatonError, PolicyStateError,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::plan_zone::JointClockZone;
use fsl_eval::simulation::model::{
    native_plan_regions, ModelSimState, ModelSystem, PlanRegionFailure, TimedSystem,
};
use ix_trace_rs::implements;

use crate::certificate::exact_ops::{self, Route as _, RouteParts};
use crate::certificate::zone::{Zone, ZoneError};

/// The retained schedule samples of a region check: each sample's clock
/// values, its elapsed time and whether it minimizes; `None` when the claimed
/// cells do not cover the regions.
pub(in crate::certificate::plan) type Schedules = Option<Vec<(Vec<Rational>, Rational, bool)>>;

pub(in crate::certificate) struct PlanZones<'s, 'a, 'e> {
    pub(in crate::certificate) system: &'s ModelSystem<'a>,
    /// The route's bounds and builder budget; the evaluation context itself
    /// is lent to the native region relation while this owner is borrowed.
    pub(in crate::certificate) exec: RouteParts<'e>,
    pub(in crate::certificate) scale: &'s Integer,
    pub(in crate::certificate) cut: usize,
}

/// The plan-region failure of a kernel stop: the stop itself, unchanged.
pub(in crate::certificate) fn kernel_stop(stop: filament_exact::Stop) -> PlanRegionFailure {
    PolicyStateError::from(stop).into()
}

impl PlanZones<'_, '_, '_> {
    pub(in crate::certificate) fn order_dense(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<std::cmp::Ordering, PlanRegionFailure> {
        self.exec.bounds().poll().map_err(kernel_stop)?;
        Ok(left.cmp(right))
    }

    pub(in crate::certificate) fn add_dense(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, PlanRegionFailure> {
        exact_ops::integer(IntegerArithmetic::Add(left, right), &self.exec).map_err(kernel_stop)
    }

    pub(in crate::certificate) fn subtract_dense(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, PlanRegionFailure> {
        exact_ops::integer(IntegerArithmetic::Subtract(left, right), &self.exec)
            .map_err(kernel_stop)
    }

    /// The floor quotient and remainder of `value / divisor`, for a nonzero
    /// `divisor`.
    pub(in crate::certificate) fn divide_dense(
        &self,
        value: &Integer,
        divisor: &Integer,
    ) -> Result<(Integer, Integer), PlanRegionFailure> {
        if divisor.is_zero() {
            return Err(broken());
        }
        exact_ops::floor_div_mod(value, divisor, &self.exec).map_err(kernel_stop)
    }

    /// The integral matrix coordinate of `bound` in this word's scale. Idle
    /// timestamps past the cut keep the common physical cut index.
    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    fn clock_bound(
        &self,
        position: usize,
        start: usize,
        bound: &Rational,
    ) -> Result<(usize, usize, Integer), PlanRegionFailure> {
        self.exec.bounds().poll().map_err(kernel_stop)?;
        let (factor, remainder) = self.divide_dense(self.scale, bound.denominator())?;
        if !remainder.is_zero() {
            return Err(broken());
        }
        let value = exact_ops::integer(
            IntegerArithmetic::Multiply(bound.numerator(), &factor),
            &self.exec,
        )
        .map_err(kernel_stop)?;
        let (row, column) = (position.min(self.cut), start.min(self.cut));
        if position <= self.cut && start <= self.cut {
            return Ok((row, column, value));
        }
        let time = Integer::from(position.saturating_sub(self.cut) as u64);
        let origin = Integer::from(start.saturating_sub(self.cut) as u64);
        let difference = self.subtract_dense(&time, &origin)?;
        let adjustment = exact_ops::integer(
            IntegerArithmetic::Multiply(&difference, self.scale),
            &self.exec,
        )
        .map_err(kernel_stop)?;
        Ok((row, column, self.subtract_dense(&value, &adjustment)?))
    }

    /// Use the exact scalar event stream for every addition in a dense policy
    /// clock constraint, including its contradiction check and closure.
    pub(in crate::certificate) fn constrain_dense(
        &self,
        zone: &mut Zone<Integer>,
        left: usize,
        right: usize,
        value: &Integer,
        strict: bool,
    ) -> Result<(), PlanRegionFailure> {
        zone.constrain_integer_with_budget(left, right, value, strict, &self.exec)
            .map_err(|original| PolicyStateError::NativeKey(original).into())
    }

    /// Partition this checker-owned cell at every independently derived cut.
    #[implements("FR-1012-AC-18", "FSpec-FR-808-AC-2")]
    pub(super) fn goal_cells(
        &mut self,
        root: Zone<Integer>,
        goals: &[(bool, Rational)],
    ) -> Result<Vec<Zone<Integer>>, PlanRegionFailure> {
        let mut phases = Vec::new();
        self.reserve(&mut phases, 1)?;
        phases.push(root);
        for (step, cut) in goals {
            if *step {
                for (previous, position) in (1..=self.cut).enumerate() {
                    phases = self.split_goal_cut(phases, position, previous, cut)?;
                }
            } else {
                phases = self.split_goal_cut(phases, self.cut, 0, cut)?;
            }
        }
        Ok(phases)
    }

    #[implements("FR-1012-AC-18", "FSpec-FR-808-AC-2")]
    fn split_goal_cut(
        &mut self,
        phases: Vec<Zone<Integer>>,
        position: usize,
        start: usize,
        cut: &Rational,
    ) -> Result<Vec<Zone<Integer>>, PlanRegionFailure> {
        let mut result = Vec::new();
        for phase in phases {
            self.visit()?;
            // The wire visits the equality cell before the two strict sides.
            let equal = match self.intersect(&phase, position, start, cut, false, false)? {
                Some(upper) => self.intersect(&upper, position, start, cut, true, false)?,
                None => None,
            };
            let below = self.intersect(&phase, position, start, cut, false, true)?;
            let above = self.intersect(&phase, position, start, cut, true, true)?;
            for cell in [equal, below, above].into_iter().flatten() {
                self.reserve(&mut result, 1)?;
                result.push(cell);
            }
        }
        Ok(result)
    }

    pub(super) fn universe(&mut self) -> Result<Zone<Integer>, PlanRegionFailure> {
        let dim = self.cut.checked_add(1).ok_or_else(capacity)?;
        Zone::universe_with_budget(dim, &self.exec)
            .map_err(|error| PolicyStateError::NativeKey(error).into())
    }

    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(super) fn reads_cell(
        &self,
        zone: &Zone<Integer>,
        rejects: bool,
        claim: &TimedCertificateCell,
    ) -> Result<bool, PlanRegionFailure> {
        let dim = zone.dim();
        if claim.1 != rejects || dim.checked_mul(dim) != Some(claim.0.len()) {
            return Ok(false);
        }
        for (index, claimed) in claim.0.iter().enumerate() {
            let row = index.checked_div(dim).ok_or_else(broken)?;
            let column = index.checked_rem(dim).ok_or_else(broken)?;
            let actual = self.bound(zone, row, column)?;
            match (actual, claimed) {
                (None, None) => {}
                (Some((actual, strict)), Some((expected, expected_strict)))
                    if strict == *expected_strict =>
                {
                    let same = self.order_dense(&actual, expected)?.is_eq();
                    if !same {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-18")]
    pub(super) fn extend_timestamps(
        &mut self,
        parent: &Zone<Integer>,
    ) -> Result<Zone<Integer>, PlanRegionFailure> {
        if parent.dim() != self.cut {
            return Err(broken());
        }
        parent
            .append_timestamp_with_budget(self.system.identity_limits(), &self.exec)
            .map_err(|original| PolicyStateError::NativeKey(original).into())
    }

    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-18")]
    pub(super) fn membership_bound(
        &self,
        zone: &Zone<Integer>,
        left: usize,
        right: usize,
    ) -> Result<Option<(Rational, bool)>, PlanRegionFailure> {
        let Some((value, strict)) = self.bound(zone, left, right)? else { return Ok(None); };
        Ok(Some((
            exact_ops::ratio(&value, self.scale, &self.exec).map_err(kernel_stop)?,
            strict,
        )))
    }

    pub(in crate::certificate) fn bound(
        &self,
        zone: &Zone<Integer>,
        left: usize,
        right: usize,
    ) -> Result<Option<(Integer, bool)>, PlanRegionFailure> {
        zone
            .bound_with_budget(left, right, &self.exec)
            .map_err(PolicyStateError::NativeKey)?
        .map_err(shape)
    }

    /// Re-derive exact representative timestamps and the global lower endpoint
    /// of this complete cell from independently closed integer constraints.
    pub(super) fn witness(
        &mut self,
        mut zone: Zone<Integer>,
        minimize_elapsed: bool,
    ) -> Result<(Vec<Rational>, Rational, bool), PlanRegionFailure> {
        let mut scale = self.add_dense(self.scale, &Integer::zero())?;
        let (lower, open) = self.bound(&zone, 0, self.cut)?.ok_or_else(broken)?;
        let lower = self.subtract_dense(&Integer::zero(), &lower)?;
        let endpoint = exact_ops::ratio(&lower, &scale, &self.exec).map_err(kernel_stop)?;
        if minimize_elapsed && self.cut != 0 {
            self.fix_difference(&mut zone, 0, self.cut, &mut scale)?;
        }
        let mut delays = Vec::new();
        self.reserve(&mut delays, self.cut)?;
        for (previous, position) in (1..=self.cut).enumerate() {
            delays.push(self.fix_difference(&mut zone, previous, position, &mut scale)?);
        }
        Ok((delays, endpoint, !open))
    }

    fn fix_difference(
        &mut self,
        zone: &mut Zone<Integer>,
        earlier: usize,
        later: usize,
        scale: &mut Integer,
    ) -> Result<Rational, PlanRegionFailure> {
        self.visit()?;
        let (low, open) = self.bound(zone, earlier, later)?.ok_or_else(broken)?;
        let low = self.subtract_dense(&Integer::zero(), &low)?;
        let value = if open {
            let grid = self.add_dense(&low, &Integer::one())?;
            let high = match self.bound(zone, later, earlier)? {
                Some((high, _)) if self.order_dense(&high, &grid)?.is_lt() => high,
                _ => grid,
            };
            let sum = self.add_dense(&low, &high)?;
            let two = Integer::from(2_u64);
            if sum.is_even() {
                self.divide_dense(&sum, &two)?.0
            } else {
                zone.double_scale(&self.exec).map_err(PolicyStateError::NativeKey)?;
                *scale = self.add_dense(scale, scale)?;
                sum
            }
        } else {
            low
        };
        let opposite = self.subtract_dense(&Integer::zero(), &value)?;
        self.constrain_dense(zone, later, earlier, &value, false)?;
        self.constrain_dense(zone, earlier, later, &opposite, false)?;
        if zone.is_empty() {
            return Err(broken());
        }
        exact_ops::ratio(&value, scale, &self.exec).map_err(kernel_stop)
    }
}

impl JointClockZone for PlanZones<'_, '_, '_> {
    type Zone = Zone<Integer>;
    type Stop = PlanRegionFailure;

    fn reserve<T>(&mut self, entries: &mut Vec<T>, additional: usize) -> Result<(), Self::Stop> {
        exact_ops::growth(entries, additional, &self.exec).map_err(kernel_stop)
    }

    fn visit(&mut self) -> Result<(), Self::Stop> {
        self.exec.bounds().poll().map_err(kernel_stop)
    }

    fn cancel(&self) -> &Cancel {
        self.exec.bounds().cancel()
    }

    fn copy_zone(&mut self, zone: &Self::Zone) -> Result<Self::Zone, Self::Stop> {
        zone.clone_with_budget(&self.exec)
            .map_err(|error| PolicyStateError::NativeKey(error).into())
    }

    fn intersect(
        &mut self,
        zone: &Self::Zone,
        position: usize,
        start: usize,
        bound: &Rational,
        reversed: bool,
        strict: bool,
    ) -> Result<Option<Self::Zone>, Self::Stop> {
        let (left, right, value) = self.clock_bound(position, start, bound)?;
        let (left, right, value) = if reversed {
            (right, left, self.subtract_dense(&Integer::zero(), &value)?)
        } else {
            (left, right, value)
        };
        let mut refined = self.copy_zone(zone)?;
        self.constrain_dense(&mut refined, left, right, &value, strict)?;
        Ok((!refined.is_empty()).then_some(refined))
    }
}


#[implements("FR-1012-AC-19", "FR-1051")]
fn capacity() -> PlanRegionFailure {
    kernel_stop(exact_ops::capacity(usize::MAX))
}

fn shape(_: ZoneError) -> PlanRegionFailure {
    broken()
}

fn broken() -> PlanRegionFailure {
    AutomatonError::Invariant {
        invariant: "checker-plan-region-uses-its-original-timestamps",
    }
    .into()
}

/// Native model cells at one cut, before any policy reads a state or capture.
pub(super) struct Regions {
    pub(super) scale: Integer,
    pub(super) cut: usize,
    pub(super) phases: Vec<Zone<Integer>>,
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19")]
pub(super) fn native_regions<'a, 'state>(
    system: &ModelSystem<'_>,
    exec: &mut EvalContext<'_>,
    timed: &TimedSystem<'_, '_>,
    states: impl ExactSizeIterator<Item = &'state ModelSimState> + Clone,
    invocations: impl ExactSizeIterator<Item = (&'a ModelTransition, &'a ObjectReference, &'a [Value])>,
    goals: &'a [(bool, Rational)],
    policy_bounds: impl IntoIterator<Item = &'a Rational>,
) -> Result<Option<Regions>, PlanRegionFailure> {
    let initial = policy_timed_initial(timed, exec)?.map_err(|stop| {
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
            exec,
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
        goals.iter().map(|(_, bound)| bound).chain(policy_bounds),
        exec,
    )?;
    let cut = invocations.len();
    let mut owner = PlanZones {
        system,
        exec: RouteParts::of(exec),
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
        |owner, zone, _, _| {
            let cells = owner.goal_cells(zone, goals)?;
            owner.reserve(&mut phases, cells.len())?;
            phases.extend(cells);
            Ok(())
        },
        exec,
    )?;
    Ok((!phases.is_empty()).then_some(Regions {
        scale,
        cut,

        phases,
    }))
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19")]
pub(super) fn schedules(
    system: &ModelSystem<'_>,
    exec: &EvalContext<'_>,
    regions: Regions,

    minimize_elapsed: bool,
    claimed: &[TimedCertificateCell],
) -> Result<Schedules, PlanRegionFailure> {
    let Regions {
        scale,
        cut,

        phases,
    } = regions;
    let mut owner = PlanZones {
        system,
        exec: RouteParts::of(exec),
        scale: &scale,
        cut,
    };
    let mut retained = Vec::new();
    let mut rows = claimed.iter();

    for zone in phases {
        let Some(claim) = rows.next() else { return Ok(None); };
        if !owner.reads_cell(&zone, false, claim)? {
            return Ok(None);
        }
        let witness = owner.witness(zone, minimize_elapsed)?;
        owner.reserve(&mut retained, 1)?;
        retained.push(witness);
    }
    Ok((rows.next().is_none()).then_some(retained))
}
