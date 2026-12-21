// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned task clock layout and exact-class admission.

use ix_trace_rs::implements;

use std::cell::{Cell, RefCell};

use super::funding::{self, Checked, Funding};

use crate::certificate::exact_ops::{self, Route};
use filament_checked::model::task::{SchedulingPolicy, Wcet};
use filament_exact::{Integer, Rational, StorageBox};
use fsl_eval::simulation::model::{
    AutomatonClock, AutomatonDiagonal, CertificationRefusal, ClockRole, TaskAutomatonRefusal,
    TaskControl, TaskLocation, TaskProductClock, TaskProductClockKind, TaskProductPlan,
    TimedSystem,
};
use fsl_eval::simulation::StateKey;

use super::plan;

/// Internal clock lookup, not a producer/checker interface record.
#[derive(Clone, Copy)]
pub(super) struct Slot {
    pub(super) jitter: Option<usize>,
    pub(super) service: usize,
    pub(super) deadline: usize,
}

/// One source-key bucket in the private memo, ordered by source-key bytes.
struct KeyGroup {
    source: StateKey,
    buckets: Vec<ControlBucket>,
}

/// Fingerprints narrow lookup only; native equality resolves every collision.
struct ControlBucket {
    fingerprint: u64,
    controls: Vec<(TaskControl, StateKey)>,
}

/// Reconstructed task semantics; no producer task-system instance is retained.
pub(in super::super) struct TaskKernel<'t, 's, 'a> {
    pub(super) source: &'t TimedSystem<'s, 'a>,
    pub(super) funding: &'t dyn Funding,
    pub(super) plan: TaskProductPlan<'a>,
    clocks: Vec<AutomatonClock>,
    arrival: Vec<Option<usize>>,
    slots: Vec<Vec<Slot>>,
    certification: Cell<Option<Result<(), CertificationRefusal>>>,
    keys: RefCell<Vec<KeyGroup>>,
}

pub(super) fn zero(route: &(impl Route + ?Sized)) -> Result<Rational, filament_exact::Stop> {
    exact_ops::whole(&Integer::zero(), route)
}

/// Task-layer source ceilings from the original B6 compared-constraint walk.
/// The caller obtains `compared` under its existing source budget; no
/// certificate ceiling or producer task-product summary is an input.
#[implements("FR-249-AC-17")]
pub(in super::super) fn source_maxima(
    source: &TimedSystem<'_, '_>,
    compared: &[&filament_checked::model::timed::CheckedClockConstraint],
    funding: &dyn Funding,
) -> Checked<Vec<StorageBox<Rational>>> {
    let route = funding.route();
    let zero = exact_ops::boxed(zero(route)?, route)?;
    let mut maxima = funding::filled(funding, source.model().clocks().len(), zero)?;
    for constraint in compared {
        funding::spend(funding, 1)?;
        let maximum = maxima
            .get_mut(constraint.clock().index())
            .ok_or(TaskAutomatonRefusal::Layout)?;
        if exact_ops::order(constraint.bound(), maximum, route)?.is_gt() {
            *maximum = exact_ops::boxed_copy(constraint.bound(), route)?;
        }
    }
    funding::spend(funding, 1)?;
    funding::eval(funding, |ctx| {
        source.raise_by_carries_with_budget(
            &mut maxima,
            |left, right| Ok(exact_ops::order(left, right, route)?.is_gt()),
            ctx,
        )
    })?;
    funding::spend(funding, 1)?;
    Ok(maxima)
}

impl<'t, 's, 'a> TaskKernel<'t, 's, 'a> {
    /// Assemble the task layout from checked declarations and independently
    /// reconstructed source-field maxima. Source maxima include carry closure.
    #[implements("FR-249-AC-7")]
    pub(in super::super) fn new(
        source: &'t TimedSystem<'s, 'a>,
        plan: TaskProductPlan<'a>,
        source_maxima: &[StorageBox<Rational>],
        funding: &'t dyn Funding,
    ) -> Checked<Self> {
        funding::spend(funding, 1)?;
        if source_maxima.len() != source.model().clocks().len()
            || plan.tasks.len() != plan.task_set.tasks().len()
        {
            return Err(TaskAutomatonRefusal::Layout.into());
        }
        let mut clocks = Vec::new();
        for (index, place) in source.places().iter().enumerate() {
            funding::spend(funding, 24)?;
            let ceiling = source_maxima
                .get(place.clock().index())
                .ok_or(TaskAutomatonRefusal::Layout)?;
            funding::push(
                funding,
                &mut clocks,
                AutomatonClock {
                    name: format!("src{index}"),
                    role: ClockRole::Source { place: index },
                    ceiling: ceiling.clone(),
                },
            )?;
        }
        let mut arrival = funding::filled(funding, plan.tasks.len(), None)?;
        let mut slots = funding::filled(funding, plan.tasks.len(), Vec::new())?;
        for (task_index, bound) in plan.tasks.iter().enumerate() {
            funding::spend(funding, 1)?;
            if bound.task_index != task_index {
                return Err(TaskAutomatonRefusal::Layout.into());
            }
            if bound.releases.is_empty() {
                continue;
            }
            let task = &plan.task_set.tasks()[task_index];
            funding::spend(
                funding,
                task.name().len().saturating_mul(2).saturating_add(24),
            )?;
            let index = clocks
                .len()
                .checked_add(1)
                .ok_or(TaskAutomatonRefusal::Layout)?;
            arrival[task_index] = Some(index);
            funding::push(
                funding,
                &mut clocks,
                AutomatonClock {
                    name: format!("{}.arrival", task.name()),
                    role: ClockRole::Task(TaskProductClock {
                        name: format!("{}.arrival", task.name()),
                        kind: TaskProductClockKind::Arrival,
                        task_index,
                        slot: None,
                    }),
                    ceiling: exact_ops::boxed_copy(plan::spacing(task), funding.route())?,
                },
            )?;
        }
        // Jitter precedes every service/deadline pair in the wire clock order.
        let mut jitter = Vec::new();
        for (task_index, bound) in plan.tasks.iter().enumerate() {
            funding::spend(funding, 1)?;
            let task = &plan.task_set.tasks()[task_index];
            let mut task_jitter = Vec::new();
            if !bound.releases.is_empty() && !task.jitter().is_zero() {
                for slot in 0..bound.max_jobs {
                    funding::spend(
                        funding,
                        task.name().len().saturating_mul(2).saturating_add(64),
                    )?;
                    let index = clocks
                        .len()
                        .checked_add(1)
                        .ok_or(TaskAutomatonRefusal::Layout)?;
                    funding::push(funding, &mut task_jitter, index)?;
                    let name = format!("{}.slot{slot}.jitter", task.name());
                    funding::push(
                        funding,
                        &mut clocks,
                        AutomatonClock {
                            name: name.clone(),
                            role: ClockRole::Task(TaskProductClock {
                                name,
                                kind: TaskProductClockKind::Jitter,
                                task_index,
                                slot: Some(slot),
                            }),
                            ceiling: exact_ops::boxed_copy(task.jitter(), funding.route())?,
                        },
                    )?;
                }
            }
            funding::push(funding, &mut jitter, task_jitter)?;
        }
        for (task_index, bound) in plan.tasks.iter().enumerate() {
            funding::spend(funding, 1)?;
            if bound.releases.is_empty() {
                continue;
            }
            let task = &plan.task_set.tasks()[task_index];
            let maximum_work = match task.wcet() {
                Wcet::Single(work) => work,
                Wcet::Dual { hi, .. } => hi,
            };
            let service_ceiling = exact_ops::boxed_copy(
                exact_ops::larger(maximum_work, task.deadline(), funding.route())?,
                funding.route(),
            )?;
            let deadline_ceiling = exact_ops::boxed_copy(task.deadline(), funding.route())?;
            for slot in 0..bound.max_jobs {
                funding::spend(funding, 1)?;
                let service = clocks
                    .len()
                    .checked_add(1)
                    .ok_or(TaskAutomatonRefusal::Layout)?;
                let deadline = service.checked_add(1).ok_or(TaskAutomatonRefusal::Layout)?;
                let jitter_index = usize::try_from(slot)
                    .ok()
                    .and_then(|slot| jitter[task_index].get(slot))
                    .copied();
                funding::push(
                    funding,
                    &mut slots[task_index],
                    Slot {
                        jitter: jitter_index,
                        service,
                        deadline,
                    },
                )?;
                for (kind, suffix, ceiling) in [
                    (TaskProductClockKind::Service, "service", &service_ceiling),
                    (
                        TaskProductClockKind::Deadline,
                        "deadline",
                        &deadline_ceiling,
                    ),
                ] {
                    funding::spend(
                        funding,
                        task.name().len().saturating_mul(2).saturating_add(64),
                    )?;
                    let name = format!("{}.slot{slot}.{suffix}", task.name());
                    funding::push(
                        funding,
                        &mut clocks,
                        AutomatonClock {
                            name: name.clone(),
                            role: ClockRole::Task(TaskProductClock {
                                name,
                                kind,
                                task_index,
                                slot: Some(slot),
                            }),
                            ceiling: ceiling.clone(),
                        },
                    )?;
                }
            }
        }
        Ok(Self {
            source,
            funding,
            plan,
            clocks,
            arrival,
            slots,
            certification: Cell::new(None),
            keys: RefCell::new(Vec::new()),
        })
    }

    pub(in super::super) fn clocks(&self) -> &[AutomatonClock] {
        &self.clocks
    }

    pub(in super::super) fn spend(&self, units: usize) -> Checked<()> {
        funding::spend(self.funding, units)
    }

    /// A shared exact zero admitted against the caller's route.
    pub(super) fn boxed_zero(&self) -> Checked<StorageBox<Rational>> {
        let route = self.funding.route();
        Ok(exact_ops::boxed(zero(route)?, route)?)
    }

    /// A shared copy of `value` admitted against the caller's route.
    pub(super) fn boxed_copy(&self, value: &Rational) -> Checked<StorageBox<Rational>> {
        Ok(exact_ops::boxed_copy(value, self.funding.route())?)
    }

    /// The shared exact `-value`.
    pub(super) fn boxed_negated(&self, value: &Rational) -> Checked<StorageBox<Rational>> {
        let route = self.funding.route();
        let negated =
            exact_ops::rational(filament_exact::RationalArithmetic::Negate(value), route)?;
        Ok(exact_ops::boxed(negated, route)?)
    }

    /// The shared exact `left - right`.
    pub(super) fn boxed_difference(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Checked<StorageBox<Rational>> {
        let route = self.funding.route();
        let difference = exact_ops::rational(
            filament_exact::RationalArithmetic::Subtract(left, right),
            route,
        )?;
        Ok(exact_ops::boxed(difference, route)?)
    }

    /// The caller's route bounds and storage.
    pub(in super::super) fn route(&self) -> &dyn Route {
        self.funding.route()
    }

    pub(in super::super) fn plan(&self) -> &TaskProductPlan<'a> {
        &self.plan
    }

    /// Reuse only this kernel's independently encoded control keys. Native
    /// StateKey clones retain shared immutable storage rather than copying it.
    #[implements("FR-249-AC-3")]
    pub(in super::super) fn cached_product_key(&self, at: &TaskLocation) -> Checked<StateKey> {
        funding::spend(self.funding, 1)?;
        let fingerprint = funding::control_fingerprint(self.funding, at.control())?;
        let mut groups = self.keys.borrow_mut();
        let (mut low, mut high) = (0, groups.len());
        let mut source_index = None;
        while low < high {
            funding::spend(self.funding, 1)?;
            let middle = low + (high - low) / 2;
            match funding::compare_bytes(
                self.funding,
                at.source_key().as_bytes(),
                groups[middle].source.as_bytes(),
            )? {
                std::cmp::Ordering::Less => high = middle,
                std::cmp::Ordering::Greater => low = middle + 1,
                std::cmp::Ordering::Equal => {
                    source_index = Some(middle);
                    break;
                }
            }
        }
        let mut bucket_position = 0;
        let mut bucket_index = None;
        if let Some(index) = source_index {
            let buckets = &groups[index].buckets;
            let (mut start, mut end) = (0, buckets.len());
            while start < end {
                funding::spend(self.funding, 1)?;
                let middle = start + (end - start) / 2;
                match fingerprint.cmp(&buckets[middle].fingerprint) {
                    std::cmp::Ordering::Less => end = middle,
                    std::cmp::Ordering::Greater => start = middle + 1,
                    std::cmp::Ordering::Equal => {
                        bucket_index = Some(middle);
                        break;
                    }
                }
            }
            bucket_position = start;
            if let Some(bucket) = bucket_index {
                for (control, key) in &buckets[bucket].controls {
                    funding::spend(self.funding, 1)?;
                    if funding::same_control(self.funding, at.control(), control)? {
                        funding::spend(self.funding, 1)?;
                        return Ok(key.clone());
                    }
                }
            }
        }
        let key = self.product_key(at)?;
        let control = funding::control(self.funding, at.control())?;
        funding::spend(self.funding, 1)?;
        let retained = key.clone();
        if let (Some(source), Some(bucket)) = (source_index, bucket_index) {
            let controls = &mut groups[source].buckets[bucket].controls;
            if controls.len() == controls.capacity() {
                funding::spend(self.funding, controls.len())?;
            }
            funding::push(self.funding, controls, (control, retained))?;
        } else {
            let mut controls = Vec::new();
            funding::push(self.funding, &mut controls, (control, retained))?;
            let bucket = ControlBucket {
                fingerprint,
                controls,
            };
            if let Some(source) = source_index {
                let buckets = &mut groups[source].buckets;
                funding::spend(self.funding, buckets.len().saturating_sub(bucket_position))?;
                if buckets.len() == buckets.capacity() {
                    funding::spend(self.funding, buckets.len())?;
                }
                funding::reserve(self.funding, buckets, 1)?;
                buckets.insert(bucket_position, bucket);
            } else {
                let mut buckets = Vec::new();
                funding::push(self.funding, &mut buckets, bucket)?;
                funding::spend(
                    self.funding,
                    groups.len().saturating_sub(low).saturating_add(1),
                )?;
                if groups.len() == groups.capacity() {
                    funding::spend(self.funding, groups.len())?;
                }
                funding::reserve(self.funding, &mut groups, 1)?;
                groups.insert(
                    low,
                    KeyGroup {
                        source: at.source_key().clone(),
                        buckets,
                    },
                );
            }
        }
        Ok(key)
    }

    pub(in super::super) fn arrival_clock(&self, task: usize) -> Option<usize> {
        self.arrival.get(task).copied().flatten()
    }

    pub(super) fn slot(&self, task: usize, slot: u64) -> Checked<Slot> {
        funding::spend(self.funding, 1)?;
        let index = usize::try_from(slot).map_err(|_| TaskAutomatonRefusal::Layout)?;
        self.slots
            .get(task)
            .and_then(|slots| slots.get(index))
            .copied()
            .ok_or(TaskAutomatonRefusal::Layout)
            .map_err(Into::into)
    }

    /// Cache only completed facts about the immutable checked plan.
    /// Work, allocation and cancellation stops are never stored.
    #[implements("FR-249-AC-4")]
    pub(in super::super) fn certification(&self) -> Checked<()> {
        funding::spend(self.funding, 1)?;
        let result = match self.certification.get() {
            Some(result) => result,
            None => {
                let result = self.certification_facts()?;
                funding::spend(self.funding, 1)?;
                self.certification.set(Some(result));
                result
            }
        };
        result.map_err(Into::into)
    }

    fn certification_facts(&self) -> Checked<Result<(), CertificationRefusal>> {
        funding::spend(self.funding, 1)?;
        let tasks = self.plan.task_set.tasks();
        funding::spend(self.funding, tasks.len().saturating_mul(4))?;
        if !self.plan.mode_switches.is_empty()
            && tasks
                .iter()
                .any(|task| matches!(task.wcet(), Wcet::Dual { .. }))
        {
            return Ok(Err(CertificationRefusal::DualWcetModeSwitch));
        }
        if tasks.iter().any(|task| plan::fixed_work(task).is_none()) {
            return Ok(Err(CertificationRefusal::NotFixedWork));
        }
        if tasks.iter().any(|task| !task.jitter().is_zero()) {
            return Ok(Err(CertificationRefusal::Jitter));
        }
        if matches!(
            self.plan.policy,
            SchedulingPolicy::FixedPriority | SchedulingPolicy::Amc
        ) {
            for (position, task) in tasks.iter().enumerate() {
                funding::spend(self.funding, position.saturating_add(1))?;
                if tasks[..position]
                    .iter()
                    .any(|other| other.priority() == task.priority())
                {
                    return Ok(Err(CertificationRefusal::EqualPriorities));
                }
            }
        }
        Ok(Ok(()))
    }

    pub(in super::super) fn diagonals(&self) -> Checked<Vec<AutomatonDiagonal>> {
        funding::spend(self.funding, 1)?;
        let mut result = Vec::new();
        if self.plan.policy != SchedulingPolicy::Edf {
            return Ok(result);
        }
        let mut deadlines = Vec::new();
        for (task, slots) in self.slots.iter().enumerate() {
            funding::spend(self.funding, 1)?;
            for slot in slots {
                funding::push(self.funding, &mut deadlines, (task, slot.deadline))?;
            }
        }
        for (position, (left_task, left)) in deadlines.iter().enumerate() {
            funding::spend(self.funding, 1)?;
            for (right_task, right) in &deadlines[position + 1..] {
                funding::spend(self.funding, 1)?;
                if left_task == right_task {
                    continue;
                }
                let constant = exact_ops::boxed(
                    exact_ops::rational(
                        filament_exact::RationalArithmetic::Subtract(
                            self.plan.task_set.tasks()[*left_task].deadline(),
                            self.plan.task_set.tasks()[*right_task].deadline(),
                        ),
                        self.funding.route(),
                    )?,
                    self.funding.route(),
                )?;
                for strict in [true, false] {
                    funding::spend(self.funding, 1)?;
                    funding::push(
                        self.funding,
                        &mut result,
                        AutomatonDiagonal {
                            left: *left,
                            right: *right,
                            strict,
                            constant: constant.clone(),
                        },
                    )?;
                }
            }
        }
        Ok(result)
    }
}
