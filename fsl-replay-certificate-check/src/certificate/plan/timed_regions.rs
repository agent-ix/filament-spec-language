// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently reconstruct the exact cells of a native dense plan word.

mod coverage;
pub(super) mod policies;

use filament_exact::{Cancel, Integer, ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::plan_zone::{JointClockZone};
use fsl_eval::automaton::{
    fund_plan_matrix, grow_policy_storage, plan_clock_bound, plan_clock_scale, policy_states_equal,
    policy_timed_initial, AutomatonError, PolicyStateError,
};
use fsl_eval::simulation::model::{
    native_plan_regions, ModelSimState, ModelSystem, PlanRegionFailure, TimedSystem,
};
use crate::plan_certificate_transport::TimedCertificateCell;
use ix_trace_rs::implements;

use crate::certificate::zone::{Zone, ZoneError};

pub(in crate::certificate) struct PlanZones<'s, 'a> {
    pub(in crate::certificate) system: &'s ModelSystem<'a>,
    pub(in crate::certificate) cancel: &'s Cancel,
    pub(in crate::certificate) scale: &'s Integer,
    pub(in crate::certificate) cut: usize,
}

impl PlanZones<'_, '_> {
    pub(in crate::certificate) fn order_dense(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<std::cmp::Ordering, PlanRegionFailure> {
        fsl_eval::automaton::policy_number(self.system, |mut funding| {
            left.compare_with_funding(right, &mut funding)
        }).map_err(Into::into)
    }

    pub(in crate::certificate) fn add_dense(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, PlanRegionFailure> {
        self.dense_integer(|admission| left.add_reserved(right, admission))
    }

    pub(in crate::certificate) fn subtract_dense(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, PlanRegionFailure> {
        self.dense_integer(|admission| left.sub_reserved(right, admission))
    }

    pub(in crate::certificate) fn divide_dense(
        &self,
        value: &Integer,
        divisor: filament_exact::NonZeroInteger<'_>,
    ) -> Result<(Integer, Integer), PlanRegionFailure> {
        fund_plan_matrix(self.system, |admission, _| {
            value.div_mod_floor_reserved(divisor, admission)
        })?.map_err(dense_number_stop)
    }

    fn dense_integer(
        &self,
        work: impl FnOnce(&mut dyn fsl_eval::simulation::model::ModelKeyBudget) -> Result<Integer, filament_exact::IntegerReserveError>,
    ) -> Result<Integer, PlanRegionFailure> {
        let value = fund_plan_matrix(self.system, |admission, _| work(admission))?
            .map_err(dense_number_stop)?;
        fund_plan_matrix(self.system, |admission, _| admission.integer(&value))?
            .map_err(PolicyStateError::from)?;
        Ok(value)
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
        fund_plan_matrix(self.system, |admission, cancel| {
            zone.constrain_integer_with_budget(left, right, value, strict, admission, cancel)
        })?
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
        let zone = fund_plan_matrix(self.system, |admission, cancel| {
            Zone::universe_with_budget(dim, admission, cancel)
        })?;
        zone.map_err(|error| PolicyStateError::NativeKey(error).into())
    }

    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(super) fn reads_cell(&self, zone: &Zone<Integer>, rejects: bool, claim: &TimedCertificateCell) -> Result<bool, PlanRegionFailure> {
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
                (Some((actual, strict)), Some((expected, expected_strict))) if strict == *expected_strict => {
                    let same = fund_plan_matrix(self.system, |admission, _| {
                        admission.integer(expected)?;
                        admission.work(expected.magnitude_bits().min(actual.magnitude_bits()).div_ceil(32).max(1))?;
                        Ok::<_, filament_exact::ReservationDenied>(actual == *expected)
                    })?.map_err(PolicyStateError::from)?;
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
    pub(super) fn extend_timestamps(&mut self, parent: &Zone<Integer>)
        -> Result<Zone<Integer>, PlanRegionFailure> {
        if parent.dim() != self.cut {
            return Err(broken());
        }
        fund_plan_matrix(self.system, |admission, cancel| {
            parent.append_timestamp_with_budget(self.system.identity_limits(), admission, cancel)
        })?.map_err(|original| PolicyStateError::NativeKey(original).into())
    }

    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-18")]
    pub(super) fn membership_bound(&self, zone: &Zone<Integer>, left: usize, right: usize)
        -> Result<Option<(Rational, bool)>, PlanRegionFailure> {
        let Some((value, strict)) = self.bound(zone, left, right)? else { return Ok(None); };
        Ok(Some((fsl_eval::automaton::plan_clock_ratio(self.system, &value, self.scale)?, strict)))
    }

    pub(in crate::certificate) fn bound(
        &self,
        zone: &Zone<Integer>,
        left: usize,
        right: usize,
    ) -> Result<Option<(Integer, bool)>, PlanRegionFailure> {
        fund_plan_matrix(self.system, |admission, cancel| {
            zone.bound_with_budget(left, right, admission, cancel)
        })?
        .map_err(PolicyStateError::NativeKey)?
        .map_err(shape)
    }

    pub(in crate::certificate) fn constrain(
        &mut self,
        zone: &mut Zone<Integer>,
        left: usize,
        right: usize,
        value: &Integer,
        strict: bool,
    ) -> Result<(), PlanRegionFailure> {
        let cells = zone.dim().checked_mul(zone.dim()).ok_or_else(capacity)?;
        zone.constrain_with(
            left,
            right,
            value,
            strict,
            |zone| {
                fund_plan_matrix(self.system, |admission, _| admission.work(cells as u64))?
                    .map_err(PolicyStateError::from)?;
                self.copy_zone(zone)
            },
            shape,
        )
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
        let endpoint = fsl_eval::automaton::plan_clock_ratio(self.system, &lower, &scale)?;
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
                let divisor = filament_exact::NonZeroInteger::try_from(&two).map_err(|_| broken())?;
                self.divide_dense(&sum, divisor)?.0
            } else {
                fund_plan_matrix(self.system, |admission, cancel| {
                    zone.double_scale(admission, cancel)
                })?.map_err(PolicyStateError::NativeKey)?;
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
        Ok(fsl_eval::automaton::plan_clock_ratio(self.system, &value, scale)?)
    }
}

fn dense_number_stop(original: filament_exact::IntegerReserveError) -> PlanRegionFailure {
    match original {
        filament_exact::IntegerReserveError::Denied => PolicyStateError::Invalid.into(),
        filament_exact::IntegerReserveError::Allocation { requested } =>
            PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Allocation { requested }).into(),
    }
}

impl JointClockZone for PlanZones<'_, '_> {
    type Zone = Zone<Integer>;
    type Stop = PlanRegionFailure;

    fn reserve<T>(&mut self, entries: &mut Vec<T>, additional: usize) -> Result<(), Self::Stop> {
        grow_policy_storage(entries, additional, &mut self.system.evaluation_meter())?;
        Ok(())
    }

    fn visit(&mut self) -> Result<(), Self::Stop> {
        fund_plan_matrix(self.system, |admission, _| admission.work(1))?
            .map_err(PolicyStateError::from)?;
        Ok(())
    }

    fn cancel(&self) -> &Cancel {
        self.cancel
    }

    fn copy_zone(&mut self, zone: &Self::Zone) -> Result<Self::Zone, Self::Stop> {
        let copied = fund_plan_matrix(self.system, |admission, cancel| {
            zone.clone_with_budget(admission, cancel)
        })?;
        copied.map_err(|error| PolicyStateError::NativeKey(error).into())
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
        let (left, right, value) =
            plan_clock_bound(self.system, self.scale, self.cut, position, start, bound)?;
        let (left, right, value) = if reversed {
            (right, left, value.neg())
        } else {
            (left, right, value)
        };
        let mut refined = self.copy_zone(zone)?;
        self.constrain(&mut refined, left, right, &value, strict)?;
        Ok((!refined.is_empty()).then_some(refined))
    }
}


fn capacity() -> PlanRegionFailure {
    PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Capacity {
        requested: usize::MAX,
    })
    .into()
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
    let scale = plan_clock_scale(timed, goals.iter().map(|(_, bound)| bound)
        .chain(policy_bounds.into_iter().map(|bound| &*bound)))?;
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
            let cells = owner.goal_cells(zone, goals)?;
            owner.reserve(&mut phases, cells.len())?;
            phases.extend(cells);
            Ok(())
        },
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
    cancel: &Cancel,
    regions: Regions,

    minimize_elapsed: bool,
    claimed: &[TimedCertificateCell],
) -> Result<Option<Vec<(Vec<Rational>, Rational, bool)>>, PlanRegionFailure> {
    let Regions {
        scale,
        cut,

        phases,
    } = regions;
    let mut owner = PlanZones {
        system,
        cancel,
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
