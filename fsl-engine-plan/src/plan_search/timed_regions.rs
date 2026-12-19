// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's original DBM algebra for one dense native plan word.

use filament_exact::{
    Bounds, Cancel, IdentityCopyError, Integer, IntegerReserveError, LimitKind, Needed, NonZeroInteger,
    ObjectReference, Rational, Stop, StorageBudget, Value,
};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_engine_kernel::zone_check::dbm::{Bound, ConstraintEffect, Dbm, DbmError};
use fsl_eval::automaton::{
    fund_plan_matrix, grow_policy_storage, plan_clock_bound, plan_clock_ratio, plan_clock_scale,
    policy_states_equal, policy_timed_initial, AutomatonError, PolicyStateError,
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
    fn matrix_storage(&mut self, dim: usize) -> Result<Vec<Bound>, PlanRegionFailure> {
        let count = dim.checked_mul(dim).ok_or_else(capacity)?;
        let mut bounds = Vec::new();
        self.reserve(&mut bounds, count)?;
        Ok(bounds)
    }

    pub(super) fn universe(&mut self) -> Result<Dbm, PlanRegionFailure> {
        let dim = self.cut.checked_add(1).ok_or_else(capacity)?;
        let storage = self.matrix_storage(dim)?;
        Dbm::admitted_universe(dim, storage).ok_or_else(capacity)
    }

    /// Observe cancellation before a bounded stride of region work.
    pub(super) fn poll(&self) -> Result<(), PlanRegionFailure> {
        self.system
            .exec()
            .bounds()
            .poll()
            .map_err(|stop| PolicyStateError::Stopped(stop).into())
    }

    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    fn copy_bound(&self, bound: &Bound) -> Result<Bound, PlanRegionFailure> {
        self.poll()?;
        let Bound::Finite { .. } = bound else {
            return Ok(Bound::Infinite);
        };
        self.admit_scalar(
            None,
            bound.copy_storage_bytes(),
        )?;
        Ok(bound.clone())
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn admit_scalar(
        &self,
        bits: Option<u64>,
        bytes: Option<usize>,
    ) -> Result<(), PlanRegionFailure> {
        let bytes = u64::try_from(bytes.ok_or_else(capacity)?).map_err(|_| capacity())?;
        let exec = self.system.exec();
        admit_witness(exec.bounds(), exec.storage().budget(), bits, bytes)
            .map_err(PolicyStateError::Stopped)?;
        Ok(())
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    pub(super) fn witness_bound(
        &self,
        zone: &Dbm,
        left: usize,
        right: usize,
        reverse: bool,
    ) -> Result<Option<(Integer, bool)>, PlanRegionFailure> {
        match self.copy_bound(zone.bound(left, right).map_err(shape)?)? {
            Bound::Finite { value, strict } => {
                let bits = value.bits();
                // Integer retains a base-2^32 representation for wide coordinates.
                let bytes = if bits >= 128 {
                    limb_bytes(bits)
                } else {
                    Some(0)
                };
                let scalar = reverse.then_some(bits);
                self.admit_scalar(scalar, bytes)?;
                Ok(Some((
                    Integer::from_big(if reverse { -value } else { value }),
                    strict,
                )))
            }
            Bound::Infinite => Ok(None),
        }
    }

    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(super) fn retain_cell(&mut self, zone: &Dbm, rejects: bool) -> Result<TimedCertificateCell, PlanRegionFailure> {
        let dim = zone.dim();
        let mut cell = Vec::new();
        self.reserve(&mut cell, dim.checked_mul(dim).ok_or_else(capacity)?)?;
        for left in 0..dim {
            for right in 0..dim {
                let bound = self.copy_bound(zone.bound(left, right).map_err(shape)?)?;
                cell.push(match bound {
                    Bound::Finite { value, strict } => Some((Integer::from_big(value), strict)),
                    Bound::Infinite => None,
                });
            }
        }
        Ok((cell, rejects))
    }

    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
    pub(super) fn extend_timestamps(&mut self, parent: &Dbm) -> Result<Dbm, PlanRegionFailure> {
        let new = parent.dim().checked_add(1).ok_or_else(capacity)?;
        if self.cut.checked_add(1) != Some(new) {
            return Err(broken());
        }
        let storage = self.matrix_storage(new)?;
        parent.append_admitted_timestamp(storage, |bound| self.copy_bound(bound))?
            .ok_or_else(capacity)
    }

    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
    pub(super) fn membership_bound(&self, zone: &Dbm, left: usize, right: usize)
        -> Result<Option<(Rational, bool)>, PlanRegionFailure> {
        match self.copy_bound(zone.bound(left, right).map_err(shape)?)? {
            Bound::Finite { value, strict } => Ok(Some((
                fsl_eval::automaton::plan_clock_ratio(self.system, &Integer::from_big(value), self.scale)?, strict,
            ))),
            Bound::Infinite => Ok(None),
        }
    }

    /// Solve the whole retained path, fixing one exact difference at a time.
    /// For elapsed minimization fix total time first, without extrapolating it.
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    pub(super) fn witness(
        &mut self,
        mut zone: Dbm,
        minimize_elapsed: bool,
    ) -> Result<(Vec<Rational>, Rational, bool), PlanRegionFailure> {
        let bits = self.scale.magnitude_bits();
        self.admit_scalar(
            None,
            Some(self.scale.copy_footprint().bytes),
        )?;
        let mut scale = self.scale.try_clone().map_err(|original| match original {
            filament_exact::IntegerCopyError::Allocation { requested } => {
                PolicyStateError::NativeCopy(IdentityCopyError::Allocation { requested })
            }
        })?;
        let (lower, open) = self
            .witness_bound(&zone, 0, self.cut, true)?
            .ok_or_else(broken)?;
        let endpoint = plan_clock_ratio(self.system, &lower, &scale)?;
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

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn fix_difference(
        &mut self,
        zone: &mut Dbm,
        earlier: usize,
        later: usize,
        scale: &mut Integer,
    ) -> Result<Rational, PlanRegionFailure> {
        self.visit()?;
        let (low, open) = self
            .witness_bound(zone, earlier, later, true)?
            .ok_or_else(broken)?;
        let value = if open {
            // The path's timestamps are nondecreasing, and the grid selects
            // a high endpoint no more than one unit beyond this lower bound.
            let bits = low.magnitude_bits().saturating_add(1);
            self.admit_scalar(
                Some(bits),
                Some(0),
            )?;
            let grid = fund_plan_matrix(self.system, |admission, _| {
                low.add_reserved(&Integer::one(), admission)
            })?
            .map_err(integer_failure)?;
            let high = match self.witness_bound(zone, later, earlier, false)? {
                Some((high, _)) => grid.min(high),
                None => grid,
            };
            let bits = low.magnitude_bits().max(high.magnitude_bits()).saturating_add(1);
            self.admit_scalar(
                Some(bits),
                Some(0),
            )?;
            let sum = fund_plan_matrix(self.system, |admission, _| {
                low.add_reserved(&high, admission)
            })?
            .map_err(integer_failure)?;
            let two = Integer::from(2_u64);
            if sum.is_even() {
                let divisor = NonZeroInteger::try_from(&two).map_err(|_| broken())?;
                let bits = sum.magnitude_bits().max(two.magnitude_bits());
                self.admit_scalar(
                    Some(bits),
                    Some(0),
                )?;
                fund_plan_matrix(self.system, |admission, _| {
                    sum.exact_div_reserved(divisor, admission)
                })?
                .map_err(integer_failure)?
            } else {
                let dim = zone.dim();
                self.poll()?;
                zone.double_admitted(|bits, _work, bytes| {
                    self.admit_scalar(
                        Some(bits),
                        bytes,
                    )
                })?;
                let bits = scale.magnitude_bits().saturating_add(two.magnitude_bits());
                self.admit_scalar(
                    Some(bits),
                    Some(0),
                )?;
                *scale = fund_plan_matrix(self.system, |admission, _| {
                    scale.mul_reserved(&two, admission)
                })?
                .map_err(integer_failure)?;
                sum
            }
        } else {
            low
        };
        let dim = zone.dim();
        self.poll()?;
        let bits = value.magnitude_bits();
        // The first BigInt borrow builds its owned image. Admit the image,
        // its limb conversion, and the two separately stored bounds.
        let digit_width = u64::from(usize::BITS);
        let digits = if bits > digit_width {
            usize::try_from(bits.div_ceil(digit_width)).ok()
                .and_then(|count| count.checked_mul(core::mem::size_of::<usize>()))
        } else {
            Some(0)
        };
        let image = digits
            .and_then(|bytes| bytes.checked_add(core::mem::size_of::<Bound>()))
            .and_then(|bytes| bytes.checked_add(value.copy_footprint().bytes));
        self.admit_scalar(None, image)?;
        for (left, right, reverse) in [(later, earlier, false), (earlier, later, true)] {
            self.admit_scalar(None, digits)?;
            let coordinate = value.as_big().clone();
            let bound = Bound::le(if reverse { -coordinate } else { coordinate });
            zone.constrain_admitted(
                left,
                right,
                bound,
                |bits, _work, bytes| {
                    self.admit_scalar(
                        Some(bits),
                        bytes,
                    )
                },
                shape,
            )?;
        }
        if zone.is_empty() {
            return Err(broken());
        }
        Ok(plan_clock_ratio(self.system, &value, scale)?)
    }
}

/// Admit one witness step: observe cancellation, hold an integer operand to
/// the value limit, and check the step's temporary bytes against the storage
/// owner. The reservation is released once the step is admitted.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
fn admit_witness(
    bounds: &Bounds,
    storage: &StorageBudget,
    bits: Option<u64>,
    bytes: u64,
) -> Result<(), Stop> {
    bounds.poll()?;
    if let Some(bits) = bits {
        let bound = bounds.limits().integer_bits;
        if bits > bound {
            return Err(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound,
                needed: Needed::Exact(bits),
            });
        }
    }
    if bytes != 0 {
        drop(storage.reserve(bytes)?);
    }
    Ok(())
}

#[cfg(test)]
mod witness_admission_tests {
    use filament_exact::{PhysicalStop, StorageClass, ValueLimits};
    use ix_trace_rs::trace;

    use super::*;

    fn bounds(integer_bits: u64) -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits,
                decimal_digits: 0,
                scale_expansion: 0,
                text_input_bytes: 0,
                text_scalars: 0,
                normalized_scalars: 0,
                unit_edges: 0,
                value_occurrences: 0,
            },
            Cancel::new(),
        )
    }

    #[test]
    #[trace("FR-1011-AC-2", "FR-1012-AC-19")]
    fn witness_storage_denial_names_the_workspace_and_releases_the_step() {
        for bound in [28, 27] {
            let storage = StorageBudget::new(StorageClass::Workspace, bound);
            let held = storage.reserve(4).unwrap();
            let result = admit_witness(&bounds(129), &storage, Some(129), 24);
            if bound == 28 {
                result.unwrap();
            } else {
                let Err(Stop::Physical(PhysicalStop::WorkspaceLimit {
                    bound, requested, ..
                })) = result
                else {
                    panic!("expected the workspace refusal, got {result:?}");
                };
                assert_eq!(bound, 27);
                assert_eq!(requested, Needed::Exact(28));
            }
            assert_eq!(storage.live(), held.bytes());
        }
    }

    #[test]
    #[trace("FR-1011-AC-2", "FR-1012-AC-19")]
    fn dbm_opposite_sign_sum_admits_the_named_integer_addition_width() {
        let lower = Integer::one().shifted_left(127).add(&Integer::one());
        for integer_bits in [128, 129] {
            let bounds = bounds(integer_bits);
            let storage = StorageBudget::new(StorageClass::Workspace, 256);
            let mut zone = Dbm::universe(2);
            let negative_lower = Bound::le(-lower.as_big());
            zone.constrain(0, 1, negative_lower.clone()).unwrap();
            let upper = Bound::le(lower.as_big().clone());
            let mut first_charge = None;

            let result = zone.constrain_admitted(
                1,
                0,
                upper.clone(),
                |bits, work, bytes| {
                    first_charge.get_or_insert((bits, work, bytes));
                    let bytes = u64::try_from(bytes.unwrap()).unwrap();
                    admit_witness(&bounds, &storage, Some(bits), bytes)
                        .map_err(PolicyStateError::Stopped)
                },
                |bad| panic!("unexpected DBM shape refusal: {bad}"),
            );

            assert_eq!(first_charge, Some((129, 4, Some(16))));
            if integer_bits == 128 {
                let Err(PolicyStateError::Stopped(Stop::ValueLimit {
                    limit,
                    bound,
                    needed,
                })) = result
                else {
                    panic!("expected the integer width refusal, got {result:?}");
                };
                assert_eq!(limit, LimitKind::IntegerBits);
                assert_eq!(bound, 128);
                assert_eq!(needed, Needed::Exact(129));
                assert_eq!(storage.live(), 0);
                assert_eq!(zone.bound(1, 0).unwrap(), &Bound::Infinite);
            } else {
                result.unwrap();
                assert!(!zone.is_empty());
                assert_eq!(zone.bound(0, 1).unwrap(), &negative_lower);
                assert_eq!(zone.bound(1, 0).unwrap(), &upper);
            }
        }
    }
}

#[implements("FR-1011-AC-2")]
fn limb_bytes(bits: u64) -> Option<usize> {
    usize::try_from(bits.div_ceil(32)).ok()?.checked_mul(4)
}

#[implements("FR-1011-AC-2")]
fn integer_failure(original: IntegerReserveError) -> PolicyStateError {
    match original {
        IntegerReserveError::Denied => PolicyStateError::Invalid,
        IntegerReserveError::Allocation { requested } => {
            PolicyStateError::NativeCopy(IdentityCopyError::Allocation { requested })
        }
    }
}

impl JointClockZone for PlanZones<'_, '_> {
    type Zone = Dbm;
    type Stop = PlanRegionFailure;

    fn reserve<T>(&mut self, entries: &mut Vec<T>, additional: usize) -> Result<(), Self::Stop> {
        grow_policy_storage(entries, additional, self.system.exec().bounds(), self.system.exec().storage().budget())?;
        Ok(())
    }

    fn visit(&mut self) -> Result<(), Self::Stop> {
        self.poll()
    }

    fn cancel(&self) -> &Cancel {
        self.cancel
    }

    fn copy_zone(&mut self, zone: &Dbm) -> Result<Dbm, Self::Stop> {
        let bounds = self.matrix_storage(zone.dim())?;
        zone.copy_admitted(bounds, |bound| self.copy_bound(bound))?.ok_or_else(capacity)
    }

    fn intersect(
        &mut self,
        zone: &Dbm,
        position: usize,
        start: usize,
        bound: &Rational,
        reversed: bool,
        strict: bool,
    ) -> Result<Option<Dbm>, Self::Stop> {
        let (left, right, value) =
            plan_clock_bound(self.system, self.scale, self.cut, position, start, bound)?;
        let (left, right, value) = if reversed {
            (right, left, value.neg())
        } else {
            (left, right, value)
        };
        let constraint = Bound::Finite {
            value: value.as_big().clone(),
            strict,
        };
        let effect = zone
            .constraint_effect(left, right, &constraint)
            .map_err(shape)?;
        if zone.is_empty() || matches!(effect, ConstraintEffect::Empty) {
            return Ok(None);
        }
        let mut refined = self.copy_zone(zone)?;
        if matches!(effect, ConstraintEffect::Tightens) {
            let dim = refined.dim();
            self.poll()?;
            refined.constrain(left, right, constraint).map_err(shape)?;
        }
        Ok(Some(refined))
    }
}

fn capacity() -> PlanRegionFailure {
    PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Capacity {
        requested: usize::MAX,
    })
    .into()
}

fn shape(_: DbmError) -> PlanRegionFailure {
    broken()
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
    zone: Dbm,
    cut: usize,
    goals: &[(bool, Rational)],
    mut emit: impl FnMut(&mut PlanZones<'system, 'model>, Dbm) -> Result<(), PlanRegionFailure>,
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
    cells: Vec<Dbm>,
    position: usize,
    start: usize,
    bound: &Rational,
) -> Result<Vec<Dbm>, PlanRegionFailure> {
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
#[derive(Clone, Debug)]
pub(super) struct Regions {
    pub(super) scale: Integer,
    pub(super) cut: usize,
    pub(super) phases: Vec<Dbm>,
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19")]
pub(super) fn native_regions<'a, 'state, 'policy>(
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    timed: &TimedSystem<'_, '_>,
    states: impl ExactSizeIterator<Item = &'state ModelSimState> + Clone,
    invocations: impl ExactSizeIterator<Item = (&'a ModelTransition, &'a ObjectReference, &'a [Value])>,
    goals: &'policy [(bool, Rational)],
    policy_bounds: impl Iterator<Item = &'policy Rational>,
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
            system.exec().bounds(), system.exec().storage().budget(),
        )? {
            matched = Some(state);
            break;
        }
    }
    let Some(initial) = matched else {
        return Ok(None);
    };
    let scale = plan_clock_scale(
        timed, goals.iter().map(|(_, bound)| bound).chain(policy_bounds),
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
) -> Result<
    (
        Vec<(Vec<Rational>, Rational, bool)>,
        Vec<TimedCertificateCell>,
    ),
    PlanRegionFailure,
> {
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
