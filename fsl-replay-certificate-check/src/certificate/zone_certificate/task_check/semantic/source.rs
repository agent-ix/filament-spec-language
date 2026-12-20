// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source synchronization and time invariants reconstructed by the checker.

use ix_trace_rs::implements;

use super::funding::{self, Checked};

use filament_checked::model::task::Arrival;
use filament_checked::model::task::ClockOp;
use filament_exact::{Rational, StorageBox};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{
    ClockAtom, ClockCarry, ClockReset, CriticalityMode, EdgeKind, JobPhase, LiveJob, LocationInfo,
    Overflow, PlaceConstraint, Successors, TaskAutomatonRefusal, TaskControl, TaskEdge,
    TaskLocation,
};
use fsl_foundation::task_transition::TaskTransitionAction;

use super::guard;
use super::kernel::TaskKernel;

fn place_atoms(
    kernel: &TaskKernel<'_, '_, '_>,
    constraint: &PlaceConstraint,
) -> Checked<Vec<ClockAtom>> {
    let clock = constraint.place() + 1;
    let upper = |strict| -> Checked<ClockAtom> {
        Ok(ClockAtom {
            left: clock,
            right: 0,
            strict,
            bound: kernel.boxed_copy(constraint.bound())?,
        })
    };
    let lower = |strict| -> Checked<ClockAtom> {
        Ok(ClockAtom {
            left: 0,
            right: clock,
            strict,
            bound: kernel.boxed_negated(constraint.bound())?,
        })
    };
    let mut atoms = Vec::new();
    funding::reserve(kernel.funding, &mut atoms, 2)?;
    match constraint.op() {
        ClockOp::Less => atoms.push(upper(true)?),
        ClockOp::LessOrEqual => atoms.push(upper(false)?),
        ClockOp::Equal => {
            atoms.push(upper(false)?);
            atoms.push(lower(false)?);
        }
        ClockOp::GreaterOrEqual => atoms.push(lower(false)?),
        ClockOp::Greater => atoms.push(lower(true)?),
    }
    Ok(atoms)
}

impl TaskKernel<'_, '_, '_> {
    #[implements("FR-249-AC-1")]
    pub(in super::super) fn initial(
        &self,
    ) -> Checked<Vec<(TaskLocation, Vec<StorageBox<Rational>>)>> {
        funding::spend(self.funding, 1)?;
        let mut result = Vec::new();
        for state in funding::eval(self.funding, |ctx| self.source.initial(ctx))
            .map_err(|stop| TaskAutomatonRefusal::Source(stop.into()))?
        {
            funding::spend(self.funding, 1)?;
            let (_, source_key) = funding::eval(self.funding, |ctx| {
                self.source
                    .system()
                    .state_key(state.discrete(), IdentityLimits::default(), ctx)
            })?;
            let location = TaskLocation {
                source: state.discrete().clone(),
                source_key,
                control: TaskControl {
                    arrival_started: funding::filled(self.funding, self.plan.tasks.len(), false)?,
                    jobs: Vec::new(),
                    mode: CriticalityMode::Lo,
                    missed: false,
                },
            };
            let mut valuation =
                funding::filled(self.funding, self.clocks().len() + 1, self.boxed_zero()?)?;
            for (index, value) in state.clocks().values().iter().enumerate() {
                funding::spend(self.funding, 1)?;
                let target = valuation
                    .get_mut(index + 1)
                    .ok_or(TaskAutomatonRefusal::Layout)?;
                let place = self
                    .source
                    .places()
                    .get(index)
                    .ok_or(TaskAutomatonRefusal::Layout)?;
                let live = funding::eval(self.funding, |ctx| {
                    self.source.live(place, location.source(), ctx)
                })
                .map_err(|stop| TaskAutomatonRefusal::Source(stop.into()))?;
                if live {
                    *target = self.boxed_copy(value)?;
                }
            }
            funding::push(self.funding, &mut result, (location, valuation))?;
        }
        Ok(result)
    }

    #[implements("FR-249-AC-1")]
    fn clock_info(&self, at: &TaskLocation) -> Checked<LocationInfo> {
        funding::spend(self.funding, 1)?;
        let mut invariant = Vec::new();
        for constraint in
            funding::eval(self.funding, |ctx| self.source.invariants(at.source(), ctx))
                .map_err(TaskAutomatonRefusal::Source)?
        {
            funding::spend(self.funding, 1)?;
            let atoms = place_atoms(self, &constraint)?;
            funding::reserve(self.funding, &mut invariant, atoms.len())?;
            invariant.extend(atoms);
        }
        let mut live = funding::filled(self.funding, self.clocks().len() + 1, false)?;
        live[0] = true;
        for (index, place) in self.source.places().iter().enumerate() {
            funding::spend(self.funding, 1)?;
            live[index + 1] = funding::eval(self.funding, |ctx| {
                self.source.live(place, at.source(), ctx)
            })
            .map_err(|stop| TaskAutomatonRefusal::Source(stop.into()))?;
        }
        for (task_index, started) in at.control().arrival_started.iter().enumerate() {
            funding::spend(self.funding, 1)?;
            if !started {
                continue;
            }
            let Some(clock) = self.arrival_clock(task_index) else {
                continue;
            };
            live[clock] = true;
            let task = self
                .plan
                .task_set
                .tasks()
                .get(task_index)
                .ok_or(TaskAutomatonRefusal::Layout)?;
            if let Arrival::Periodic { period } = task.arrival() {
                funding::push(
                    self.funding,
                    &mut invariant,
                    ClockAtom {
                        left: clock,
                        right: 0,
                        strict: false,
                        bound: self.boxed_copy(period)?,
                    },
                )?;
            }
        }
        for job in &at.control().jobs {
            funding::spend(self.funding, 1)?;
            let slot = self.slot(job.task_index, job.slot)?;
            let task = self
                .plan
                .task_set
                .tasks()
                .get(job.task_index)
                .ok_or(TaskAutomatonRefusal::Layout)?;
            live[slot.deadline] = true;
            funding::push(
                self.funding,
                &mut invariant,
                ClockAtom {
                    left: slot.deadline,
                    right: 0,
                    strict: false,
                    bound: self.boxed_copy(task.deadline())?,
                },
            )?;
            if job.phase == JobPhase::Pending {
                if let Some(clock) = slot.jitter {
                    live[clock] = true;
                    funding::push(
                        self.funding,
                        &mut invariant,
                        ClockAtom {
                            left: clock,
                            right: 0,
                            strict: false,
                            bound: self.boxed_copy(task.jitter())?,
                        },
                    )?;
                }
            }
            if job.started {
                live[slot.service] = true;
            }
            if job.phase == JobPhase::Running {
                funding::push(
                    self.funding,
                    &mut invariant,
                    ClockAtom {
                        left: slot.service,
                        right: 0,
                        strict: false,
                        bound: self.boxed_copy(self.work(job.task_index)?)?,
                    },
                )?;
            }
        }
        if at.control().missed {
            return Ok(LocationInfo {
                invariant: Vec::new(),
                time_stopped: true,
                urgent: guard::falsity(self.funding)?,
                live,
            });
        }
        Ok(LocationInfo {
            invariant,
            time_stopped: false,
            urgent: guard::falsity(self.funding)?,
            live,
        })
    }

    fn finish_info(
        &self,
        at: &TaskLocation,
        info: &mut LocationInfo,
        scheduler: &[TaskEdge],
    ) -> Checked<()> {
        for edge in scheduler {
            funding::spend(self.funding, 1)?;
            if let EdgeKind::Scheduler(template) = &edge.kind {
                if template.action != TaskTransitionAction::Release {
                    guard::or_into(self.funding, &mut info.urgent, &edge.guard)?;
                }
            }
        }
        info.time_stopped =
            funding::eval(self.funding, |ctx| self.source.is_urgent(at.source(), ctx))
                .map_err(TaskAutomatonRefusal::Source)?;
        Ok(())
    }

    /// Derive the immutable scheduler once for urgency and successor storage.
    /// Source invariants, scheduler admission, source urgency and source steps
    /// keep the same evaluation order as the separate operations.
    #[implements("FR-249-AC-1")]
    pub(in super::super) fn location_data(
        &self,
        at: &TaskLocation,
    ) -> Checked<(LocationInfo, Option<Successors>)> {
        let mut info = self.clock_info(at)?;
        if at.control().missed {
            return Ok((info, None));
        }
        let scheduler = self.scheduler_edges(at)?;
        self.finish_info(at, &mut info, &scheduler)?;
        let mut next = self.source_successors(at)?;
        funding::reserve(self.funding, &mut next.edges, scheduler.len())?;
        next.edges.extend(scheduler);
        Ok((info, Some(next)))
    }

    #[implements("FR-249-AC-1")]
    fn source_successors(&self, at: &TaskLocation) -> Checked<Successors> {
        funding::spend(self.funding, 1)?;
        self.certification()?;
        if at.control().missed {
            return Err(TaskAutomatonRefusal::PostMiss.into());
        }
        let mut result = Successors {
            edges: Vec::new(),
            overflows: Vec::new(),
        };
        for step in funding::eval(self.funding, |ctx| {
            self.source.guarded_steps(at.source(), ctx)
        })
        .map_err(TaskAutomatonRefusal::Source)?
        {
            funding::spend(self.funding, 1)?;
            if step.parts().is_empty() {
                continue;
            }
            let mut alternatives = Vec::new();
            for part in step.parts() {
                funding::spend(self.funding, 1)?;
                let mut row = Vec::new();
                for constraint in part {
                    funding::spend(self.funding, 1)?;
                    let atoms = place_atoms(self, constraint)?;
                    funding::reserve(self.funding, &mut row, atoms.len())?;
                    row.extend(atoms);
                }
                funding::push(self.funding, &mut alternatives, row)?;
            }
            let mut condition = fsl_eval::simulation::model::Guard { alternatives };
            let mut target = funding::control(self.funding, at.control())?;
            let mut resets = Vec::new();
            funding::reserve(self.funding, &mut resets, step.resets().len())?;
            for (place, value) in step.resets() {
                resets.push(ClockReset {
                    clock: place + 1,
                    value: self.boxed_copy(value)?,
                });
            }
            let carries = funding::map(self.funding, step.carries(), |(to, from)| ClockCarry {
                to: to + 1,
                from: from + 1,
            })?;
            let mut activated = Vec::new();
            let mut overflow = None;
            for release in &self.plan.releases {
                funding::spend(
                    self.funding,
                    release
                        .operation
                        .len()
                        .saturating_add(step.operation().len())
                        .saturating_add(1),
                )?;
                if release.operation != step.operation() {
                    continue;
                }
                funding::spend(self.funding, self.plan.task_set.tasks().len())?;
                for candidate in self.plan.task_set.tasks() {
                    funding::spend(
                        self.funding,
                        candidate
                            .name()
                            .len()
                            .saturating_add(release.task.name().len())
                            .saturating_add(1),
                    )?;
                }
                let task_index = self
                    .plan
                    .task_set
                    .tasks()
                    .iter()
                    .position(|task| task.name() == release.task.name())
                    .ok_or(TaskAutomatonRefusal::Layout)?;
                funding::spend(self.funding, activated.len())?;
                if activated.contains(&task_index) {
                    return Err(TaskAutomatonRefusal::DuplicateRelease.into());
                }
                funding::push(self.funding, &mut activated, task_index)?;
                let Some(arrival) = self.arrival_clock(task_index) else {
                    return Err(TaskAutomatonRefusal::Layout.into());
                };
                if *target
                    .arrival_started
                    .get(task_index)
                    .ok_or(TaskAutomatonRefusal::Layout)?
                {
                    let spacing = super::plan::spacing(release.task);
                    let mut constraints = vec![ClockAtom {
                        left: 0,
                        right: arrival,
                        strict: false,
                        bound: self.boxed_negated(spacing)?,
                    }];
                    if matches!(release.task.arrival(), Arrival::Periodic { .. }) {
                        funding::push(
                            self.funding,
                            &mut constraints,
                            ClockAtom {
                                left: arrival,
                                right: 0,
                                strict: false,
                                bound: self.boxed_copy(spacing)?,
                            },
                        )?;
                    }
                    condition = guard::and(
                        self.funding,
                        &condition,
                        &guard::atoms(self.funding, constraints)?,
                    )?;
                }
                let maximum = self
                    .plan
                    .tasks
                    .get(task_index)
                    .ok_or(TaskAutomatonRefusal::Layout)?
                    .max_jobs;
                let scan = usize::try_from(maximum)
                    .ok()
                    .and_then(|n| n.checked_mul(target.jobs.len().saturating_add(1)))
                    .ok_or(super::funding::Stop::Work)?;
                funding::spend(self.funding, scan)?;
                let slot = (0..maximum).find(|slot| {
                    !target
                        .jobs
                        .iter()
                        .any(|job| job.task_index == task_index && job.slot == *slot)
                });
                let Some(slot_number) = slot else {
                    overflow.get_or_insert(task_index);
                    continue;
                };
                let slot = self.slot(task_index, slot_number)?;
                target.arrival_started[task_index] = true;
                for clock in [
                    Some(arrival),
                    Some(slot.service),
                    Some(slot.deadline),
                    slot.jitter,
                ]
                .into_iter()
                .flatten()
                {
                    funding::spend(self.funding, 1)?;
                    funding::push(
                        self.funding,
                        &mut resets,
                        ClockReset {
                            clock,
                            value: self.boxed_zero()?,
                        },
                    )?;
                }
                funding::spend(self.funding, target.jobs.len())?;
                let position = target
                    .jobs
                    .iter()
                    .position(|job| job.task_index > task_index)
                    .unwrap_or(target.jobs.len());
                funding::reserve(self.funding, &mut target.jobs, 1)?;
                funding::transition_clone_work(self.funding, step.transition())?;
                target.jobs.insert(
                    position,
                    LiveJob {
                        task_index,
                        slot: slot_number,
                        release: step.transition().clone(),
                        phase: if slot.jitter.is_some() {
                            JobPhase::Pending
                        } else {
                            JobPhase::Ready
                        },
                        started: false,
                    },
                );
            }
            if let Some(task_index) = overflow {
                funding::transition_clone_work(self.funding, step.transition())?;
                funding::push(
                    self.funding,
                    &mut result.overflows,
                    Overflow {
                        transition: step.transition().clone(),
                        task_index,
                        guard: condition,
                    },
                )?;
                continue;
            }
            funding::spend(self.funding, self.plan.mode_switches.len())?;
            for switch in &self.plan.mode_switches {
                funding::spend(
                    self.funding,
                    switch
                        .operation
                        .len()
                        .saturating_add(step.operation().len())
                        .saturating_add(1),
                )?;
            }
            if self
                .plan
                .mode_switches
                .iter()
                .any(|switch| switch.operation == step.operation())
            {
                target.mode = CriticalityMode::Hi;
            }
            let mut activations = Vec::new();
            for task in activated {
                funding::spend(self.funding, 1)?;
                funding::spend(self.funding, target.jobs.len())?;
                let position = target
                    .jobs
                    .iter()
                    .rposition(|job| job.task_index == task)
                    .ok_or(TaskAutomatonRefusal::Layout)?;
                funding::push(
                    self.funding,
                    &mut activations,
                    self.template(
                        &target,
                        position,
                        TaskTransitionAction::Activate,
                        Some(step.transition()),
                    )?,
                )?;
            }
            funding::sort_owned(self.funding, &mut activations, |left, right| {
                funding::spend(
                    self.funding,
                    left.task.len().saturating_add(right.task.len()),
                )?;
                Ok(left.task.cmp(&right.task))
            })?;
            let (_, source_key) = funding::eval(self.funding, |ctx| {
                self.source
                    .system()
                    .state_key(step.post(), IdentityLimits::default(), ctx)
            })?;
            funding::transition_clone_work(self.funding, step.transition())?;
            funding::push(
                self.funding,
                &mut result.edges,
                TaskEdge {
                    kind: EdgeKind::Source {
                        transition: step.transition().clone(),
                        activations,
                    },
                    guard: condition,
                    resets,
                    carries,
                    subtractions: Vec::new(),
                    target: TaskLocation {
                        source: step.post().clone(),
                        source_key,
                        control: target,
                    },
                },
            )?;
        }
        Ok(result)
    }
}
