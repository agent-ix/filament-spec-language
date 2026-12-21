// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent urgent scheduler guards and finite control updates.

use ix_trace_rs::implements;

use super::funding::{self, Checked};

use filament_checked::model::task::SchedulingPolicy;
use filament_exact::Rational;
use fsl_eval::simulation::model::{
    BoundedSubtraction, ClockAtom, ClockReset, EdgeKind, Guard, JobPhase, TaskAutomatonRefusal,
    TaskControl, TaskEdge, TaskLocation, TaskTemplate,
};
use fsl_foundation::task_transition::TaskTransitionAction;

use super::guard;
use super::kernel::TaskKernel;
use super::plan;

impl TaskKernel<'_, '_, '_> {
    #[implements("FR-249-AC-3")]
    pub(super) fn rank(&self, control: &TaskControl, position: usize) -> Checked<u64> {
        funding::spend(self.funding, 1)?;
        funding::spend(self.funding, position.saturating_add(1))?;
        let job = control
            .jobs
            .get(position)
            .ok_or(TaskAutomatonRefusal::Layout)?;
        u64::try_from(
            control.jobs[..position]
                .iter()
                .filter(|other| other.task_index == job.task_index)
                .count(),
        )
        .map_err(|_| TaskAutomatonRefusal::Layout)
        .map_err(Into::into)
    }

    #[implements("FR-249-AC-3")]
    pub(super) fn template(
        &self,
        control: &TaskControl,
        position: usize,
        action: TaskTransitionAction,
        source_transition: Option<&filament_semantic_value::model_transition::ModelTransition>,
    ) -> Checked<TaskTemplate> {
        funding::spend(self.funding, 1)?;
        funding::spend(self.funding, 1)?;
        let job = control
            .jobs
            .get(position)
            .ok_or(TaskAutomatonRefusal::Layout)?;
        let task = self
            .plan
            .task_set
            .tasks()
            .get(job.task_index)
            .ok_or(TaskAutomatonRefusal::Layout)?;
        funding::spend(
            self.funding,
            self.plan
                .task_set
                .name()
                .len()
                .saturating_add(task.name().len()),
        )?;
        funding::transition_clone_work(self.funding, &job.release)?;
        if let Some(transition) = source_transition {
            funding::transition_clone_work(self.funding, transition)?;
        }
        Ok(TaskTemplate {
            action,
            task_set: self.plan.task_set.name().to_owned(),
            task: task.name().to_owned(),
            task_index: job.task_index,
            job_rank: self.rank(control, position)?,
            slot: job.slot,
            release: job.release.clone(),
            source_transition: source_transition.cloned(),
            priority: task.priority(),
        })
    }

    pub(super) fn work(&self, task: usize) -> Checked<&Rational> {
        funding::spend(self.funding, 1)?;
        self.plan
            .task_set
            .tasks()
            .get(task)
            .and_then(plan::fixed_work)
            .ok_or_else(|| {
                TaskAutomatonRefusal::Uncertified(
                    fsl_eval::simulation::model::CertificationRefusal::NotFixedWork,
                )
            })
            .map_err(Into::into)
    }

    fn before(&self, control: &TaskControl, a: usize, b: usize) -> Checked<Guard> {
        funding::spend(self.funding, 1)?;
        let left = control.jobs.get(a).ok_or(TaskAutomatonRefusal::Layout)?;
        let right = control.jobs.get(b).ok_or(TaskAutomatonRefusal::Layout)?;
        if left.task_index == right.task_index {
            return Ok(if a < b {
                guard::truth(self.funding)?
            } else {
                guard::falsity(self.funding)?
            });
        }
        let tasks = self.plan.task_set.tasks();
        let left_task = tasks
            .get(left.task_index)
            .ok_or(TaskAutomatonRefusal::Layout)?;
        let right_task = tasks
            .get(right.task_index)
            .ok_or(TaskAutomatonRefusal::Layout)?;
        match self.plan.policy {
            SchedulingPolicy::FixedPriority | SchedulingPolicy::Amc => {
                Ok(if left_task.priority() < right_task.priority() {
                    guard::truth(self.funding)?
                } else {
                    guard::falsity(self.funding)?
                })
            }
            SchedulingPolicy::Edf => {
                funding::spend(
                    self.funding,
                    left_task
                        .name()
                        .len()
                        .saturating_add(right_task.name().len()),
                )?;
                let left_clock = self.slot(left.task_index, left.slot)?.deadline;
                let right_clock = self.slot(right.task_index, right.slot)?.deadline;
                Ok(guard::atoms(
                    self.funding,
                    vec![ClockAtom {
                        left: right_clock,
                        right: left_clock,
                        strict: left_task.name() >= right_task.name(),
                        bound: self
                            .boxed_difference(right_task.deadline(), left_task.deadline())?,
                    }],
                )?)
            }
        }
    }

    fn best(&self, control: &TaskControl, candidate: usize) -> Checked<Guard> {
        funding::spend(self.funding, 1)?;
        let mut result = guard::truth(self.funding)?;
        for (position, job) in control.jobs.iter().enumerate() {
            funding::spend(self.funding, 1)?;
            if position != candidate && job.phase != JobPhase::Pending {
                result = guard::and(
                    self.funding,
                    &result,
                    &self.before(control, candidate, position)?,
                )?;
            }
        }
        Ok(result)
    }

    fn scheduler_edge(
        &self,
        at: &TaskLocation,
        position: usize,
        action: TaskTransitionAction,
        condition: Guard,
        target: TaskControl,
    ) -> Checked<TaskEdge> {
        funding::spend(self.funding, 1)?;
        funding::spend(self.funding, 1)?;
        Ok(TaskEdge {
            kind: EdgeKind::Scheduler(self.template(at.control(), position, action, None)?),
            guard: condition,
            resets: Vec::new(),
            carries: Vec::new(),
            subtractions: Vec::new(),
            target: TaskLocation {
                source: at.source().clone(),
                source_key: at.source_key().clone(),
                control: target,
            },
        })
    }

    #[implements("FR-249-AC-1")]
    pub(super) fn scheduler_edges(&self, at: &TaskLocation) -> Checked<Vec<TaskEdge>> {
        funding::spend(self.funding, 1)?;
        self.certification()?;
        let control = at.control();
        if control.missed {
            return Err(TaskAutomatonRefusal::PostMiss.into());
        }
        let mut result = Vec::new();
        let mut prior_miss = guard::falsity(self.funding)?;
        for (position, job) in control.jobs.iter().enumerate() {
            funding::spend(self.funding, 1)?;
            if job.phase == JobPhase::Pending {
                let mut target = funding::control(self.funding, control)?;
                target.jobs[position].phase = JobPhase::Ready;
                funding::push(
                    self.funding,
                    &mut result,
                    self.scheduler_edge(
                        at,
                        position,
                        TaskTransitionAction::Release,
                        guard::truth(self.funding)?,
                        target,
                    )?,
                )?;
            }
            let slot = self.slot(job.task_index, job.slot)?;
            let task = self
                .plan
                .task_set
                .tasks()
                .get(job.task_index)
                .ok_or(TaskAutomatonRefusal::Layout)?;
            let mut conditions = vec![ClockAtom {
                left: 0,
                right: slot.deadline,
                strict: false,
                bound: self.boxed_negated(task.deadline())?,
            }];
            if job.phase == JobPhase::Running {
                funding::push(
                    self.funding,
                    &mut conditions,
                    ClockAtom {
                        left: slot.service,
                        right: 0,
                        strict: true,
                        bound: self.boxed_copy(self.work(job.task_index)?)?,
                    },
                )?;
            }
            let raw = guard::atoms(self.funding, conditions)?;
            let mut target = funding::control(self.funding, control)?;
            target.missed = true;
            funding::push(
                self.funding,
                &mut result,
                self.scheduler_edge(
                    at,
                    position,
                    TaskTransitionAction::DeadlineMiss,
                    guard::and(self.funding, &raw, &guard::not(self.funding, &prior_miss)?)?,
                    target,
                )?,
            )?;
            guard::or_move(self.funding, &mut prior_miss, raw)?;
        }
        let no_miss = guard::not(self.funding, &prior_miss)?;
        funding::spend(self.funding, control.jobs.len())?;
        let running = control
            .jobs
            .iter()
            .position(|job| job.phase == JobPhase::Running);
        let mut completion = guard::falsity(self.funding)?;
        if let Some(position) = running {
            let job = &control.jobs[position];
            let slot = self.slot(job.task_index, job.slot)?;
            let work = self.work(job.task_index)?;
            completion = guard::atoms(
                self.funding,
                vec![ClockAtom {
                    left: 0,
                    right: slot.service,
                    strict: false,
                    bound: self.boxed_negated(work)?,
                }],
            )?;
            let mut target = funding::control(self.funding, control)?;
            target.jobs.remove(position);
            let mut edge = self.scheduler_edge(
                at,
                position,
                TaskTransitionAction::Complete,
                guard::and(self.funding, &completion, &no_miss)?,
                target,
            )?;
            let template =
                self.template(control, position, TaskTransitionAction::Complete, None)?;
            for (other_position, other) in control.jobs.iter().enumerate() {
                funding::spend(self.funding, 1)?;
                if other_position == position || !other.started {
                    continue;
                }
                let service = self.slot(other.task_index, other.slot)?.service;
                let ceiling = self
                    .clocks()
                    .get(service.checked_sub(1).ok_or(TaskAutomatonRefusal::Layout)?)
                    .ok_or(TaskAutomatonRefusal::Layout)?
                    .ceiling
                    .clone();
                funding::spend(
                    self.funding,
                    template.task_set.len().saturating_add(template.task.len()),
                )?;
                funding::transition_clone_work(self.funding, &template.release)?;
                funding::push(
                    self.funding,
                    &mut edge.subtractions,
                    BoundedSubtraction {
                        clock: service,
                        amount: self.boxed_copy(work)?,
                        ceiling,
                        template: template.clone(),
                    },
                )?;
            }
            funding::push(self.funding, &mut result, edge)?;
        }
        let no_completion = guard::and(
            self.funding,
            &no_miss,
            &guard::not(self.funding, &completion)?,
        )?;
        if let Some(position) = running {
            let job = &control.jobs[position];
            let service = self.slot(job.task_index, job.slot)?.service;
            let mut outranked = guard::falsity(self.funding)?;
            for (other, candidate) in control.jobs.iter().enumerate() {
                funding::spend(self.funding, 1)?;
                if other != position && candidate.phase != JobPhase::Pending {
                    guard::or_move(self.funding, &mut outranked, self.best(control, other)?)?;
                }
            }
            for positive in [false, true] {
                funding::spend(self.funding, 1)?;
                let mut target = funding::control(self.funding, control)?;
                target.jobs[position].phase = JobPhase::Ready;
                target.jobs[position].started = positive;
                let atom = if positive {
                    ClockAtom {
                        left: 0,
                        right: service,
                        strict: true,
                        bound: self.boxed_zero()?,
                    }
                } else {
                    ClockAtom {
                        left: service,
                        right: 0,
                        strict: false,
                        bound: self.boxed_zero()?,
                    }
                };
                let condition = guard::and(
                    self.funding,
                    &guard::and(self.funding, &outranked, &no_completion)?,
                    &guard::atoms(self.funding, vec![atom])?,
                )?;
                funding::push(
                    self.funding,
                    &mut result,
                    self.scheduler_edge(
                        at,
                        position,
                        TaskTransitionAction::Preempt,
                        condition,
                        target,
                    )?,
                )?;
            }
        } else {
            for (position, job) in control.jobs.iter().enumerate() {
                funding::spend(self.funding, 1)?;
                if job.phase == JobPhase::Pending {
                    continue;
                }
                let service = self.slot(job.task_index, job.slot)?.service;
                let selected = guard::and(self.funding, &self.best(control, position)?, &no_miss)?;
                let mut target = funding::control(self.funding, control)?;
                target.jobs[position].phase = JobPhase::Running;
                target.jobs[position].started = true;
                if job.started {
                    for positive in [false, true] {
                        funding::spend(self.funding, 1)?;
                        let (action, atom) = if positive {
                            (
                                TaskTransitionAction::Resume,
                                ClockAtom {
                                    left: 0,
                                    right: service,
                                    strict: true,
                                    bound: self.boxed_zero()?,
                                },
                            )
                        } else {
                            (
                                TaskTransitionAction::Dispatch,
                                ClockAtom {
                                    left: service,
                                    right: 0,
                                    strict: false,
                                    bound: self.boxed_zero()?,
                                },
                            )
                        };
                        funding::push(
                            self.funding,
                            &mut result,
                            self.scheduler_edge(
                                at,
                                position,
                                action,
                                guard::and(
                                    self.funding,
                                    &selected,
                                    &guard::atoms(self.funding, vec![atom])?,
                                )?,
                                funding::control(self.funding, &target)?,
                            )?,
                        )?;
                    }
                } else {
                    let mut edge = self.scheduler_edge(
                        at,
                        position,
                        TaskTransitionAction::Dispatch,
                        selected,
                        target,
                    )?;
                    funding::push(
                        self.funding,
                        &mut edge.resets,
                        ClockReset {
                            clock: service,
                            value: self.boxed_zero()?,
                        },
                    )?;
                    funding::push(self.funding, &mut result, edge)?;
                }
            }
        }
        Ok(result)
    }
}
