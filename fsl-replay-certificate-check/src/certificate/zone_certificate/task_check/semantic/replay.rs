// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent concrete task sequence replay, including post-miss continuation.
//!
//! Certificate lowering stops at the first miss. This executor instead keeps
//! concrete native jobs and continues scheduling after its one miss latch.
//! It never invokes certificate admission to reject a replayable bounded path.

use ix_trace_rs::implements;
use std::cmp::Ordering;
use std::sync::Arc;

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::Rational;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    AllowancePhase, ModelSimState, TaskProductJob, TaskProductPlan, TaskProductReplayRefusal,
    TaskProductStateKeyRefusal, TaskProductTrace, TimedState, TimedSystem,
};
use fsl_eval::simulation::StateKey;
use fsl_foundation::task_transition::{
    TaskProductTransition, TaskTransitionAction, TaskTransitionIdentity,
};

use super::funding::{self, Funding, Stop};
use super::kernel::zero;
use super::replay_resources::Diagnostic;

/// Borrowed adapters to the original replay caller's resource policies.
/// None of these operations may create a meter, ledger, cancellation token,
/// default identity limit, or a replacement source budget.
pub(in super::super) trait ReplayResources: Funding {
    type Stop;

    fn denied(&self) -> Self::Stop;
    fn allocation(&self) -> Self::Stop;
    fn source_key(
        &self,
        source: &TimedSystem<'_, '_>,
        state: &ModelSimState,
    ) -> Result<StateKey, ReplayStop<Self::Stop>>;
    /// The original native transition's canonical JSON object spelling.
    fn identity(&self, value: &ModelTransition) -> Result<String, Self::Stop>;
    /// Exact reduced numerator/denominator spelling, including `/1`.
    fn rational(&self, value: &Rational) -> Result<String, Self::Stop>;
    fn debug(&self, value: Diagnostic<'_>) -> Result<String, Self::Stop>;
    fn add(&self, left: &Rational, right: &Rational) -> Result<Rational, Self::Stop>;
    fn sub(&self, left: &Rational, right: &Rational) -> Result<Rational, Self::Stop>;
    fn compare(&self, left: &Rational, right: &Rational) -> Result<Ordering, Self::Stop>;
    fn copy_rational(&self, value: &Rational) -> Result<Rational, Self::Stop>;
}

/// The execution refusal remains the native replay refusal. A denied resource
/// retains the original caller's typed stop rather than becoming a transition.
#[derive(Debug)]
pub(in super::super) enum ReplayStop<E> {
    Product(TaskProductReplayRefusal),
    StateKey(TaskProductStateKeyRefusal),
    Resource(E),
}

type Check<T, E> = Result<T, ReplayStop<E>>;

/// Internal execution registers. Slots, activation counts and pending indices
/// are algorithm storage; native jobs and transition identities remain shared.
struct Frame {
    source: Arc<TimedState>,
    elapsed: Rational,
    ages: Vec<Option<Rational>>,
    next: Vec<u64>,
    used_slots: Vec<(usize, u64, u64)>,
    live: Vec<TaskProductJob>,
    processor: Option<usize>,
    changes: Vec<(usize, ModelTransition)>,
    high: bool,
    miss: bool,
}

struct Candidate {
    source: ModelTransition,
    after: Frame,
    activations: Vec<TaskTransitionIdentity>,
}

struct Replay<'k, 's, 'a, 'r, R> {
    source: &'k TimedSystem<'s, 'a>,
    plan: &'k TaskProductPlan<'a>,
    source_ceilings: &'k [Rational],
    resources: &'r R,
}

/// Execute an honest finite prefix or check its supplied positive-time loop.
/// Refutation settlement (one miss before loop entry) belongs to the caller.
/// `post_keys` contains the actual wire steps; a synthetic final terminal
/// marker alone may have no recorded post-state.
#[implements("FR-237-AC-10", "FR-237-AC-11", "FR-237-AC-12", "FR-237-AC-16")]
pub(in super::super) fn replay<R: ReplayResources>(
    source: &TimedSystem<'_, '_>,
    plan: &TaskProductPlan<'_>,
    source_ceilings: &[Rational],
    trace: &TaskProductTrace,
    post_keys: &[&StateKey],
    resources: &R,
) -> Check<(), R::Stop> {
    Replay {
        source,
        plan,
        source_ceilings,
        resources,
    }
    .run(trace, post_keys)
}

impl<R: ReplayResources> Replay<'_, '_, '_, '_, R> {
    fn retain_source(&self, value: TimedState) -> Check<Arc<TimedState>, R::Stop> {
        self.charge(1)?;
        if !Funding::retain(
            self.resources,
            size_of::<TimedState>() + 2 * size_of::<usize>(),
        ) {
            return Err(ReplayStop::Resource(self.resources.denied()));
        }
        Ok(Arc::new(value))
    }

    fn admitted<T>(&self, result: Result<T, Stop>) -> Check<T, R::Stop> {
        result.map_err(|stop| match stop {
            Stop::Allocation | Stop::IdentityCopy(_) => {
                ReplayStop::Resource(self.resources.allocation())
            }
            Stop::Work => ReplayStop::Resource(self.resources.denied()),
            Stop::Automaton(_) | Stop::Plan(_) | Stop::Key(_) => {
                ReplayStop::Product(TaskProductReplayRefusal::Transition)
            }
        })
    }

    fn charge(&self, count: usize) -> Check<(), R::Stop> {
        self.admitted(funding::spend(self.resources, count))
    }

    fn push<T>(&self, target: &mut Vec<T>, value: T) -> Check<(), R::Stop> {
        self.admitted(funding::push(self.resources, target, value))
    }

    fn text(&self, target: &mut String, value: &str) -> Check<(), R::Stop> {
        self.admitted(funding::text(self.resources, target, value))
    }

    fn shown(&self, value: Diagnostic<'_>) -> Check<String, R::Stop> {
        self.resources.debug(value).map_err(ReplayStop::Resource)
    }

    fn rational(&self, value: &Rational) -> Check<String, R::Stop> {
        self.resources.rational(value).map_err(ReplayStop::Resource)
    }

    fn add(&self, left: &Rational, right: &Rational) -> Check<Rational, R::Stop> {
        self.resources
            .add(left, right)
            .map_err(ReplayStop::Resource)
    }

    fn sub(&self, left: &Rational, right: &Rational) -> Check<Rational, R::Stop> {
        self.resources
            .sub(left, right)
            .map_err(ReplayStop::Resource)
    }

    fn cmp(&self, left: &Rational, right: &Rational) -> Check<Ordering, R::Stop> {
        self.resources
            .compare(left, right)
            .map_err(ReplayStop::Resource)
    }

    fn copy_rational(&self, value: &Rational) -> Check<Rational, R::Stop> {
        self.resources
            .copy_rational(value)
            .map_err(ReplayStop::Resource)
    }

    fn sort<T>(
        &self,
        values: &mut [T],
        compare: impl Fn(&T, &T) -> Check<Ordering, R::Stop>,
    ) -> Check<(), R::Stop> {
        for start in 1..values.len() {
            self.charge(1)?;
            let mut at = start;
            while at > 0 {
                self.charge(1)?;
                if compare(&values[at - 1], &values[at])?.is_le() {
                    break;
                }
                self.charge(1)?;
                values.swap(at - 1, at);
                at -= 1;
            }
        }
        Ok(())
    }

    fn identity_text(&self, value: &ModelTransition) -> Check<String, R::Stop> {
        self.resources.identity(value).map_err(ReplayStop::Resource)
    }

    fn member(
        &self,
        step: Option<usize>,
        member: &str,
        supplied: String,
        recomputed: String,
    ) -> Check<(), R::Stop> {
        self.charge(
            member
                .len()
                .saturating_add(supplied.len())
                .saturating_add(recomputed.len()),
        )?;
        Err(ReplayStop::Product(TaskProductReplayRefusal::Member {
            step,
            member: member.to_owned(),
            supplied,
            recomputed,
        }))
    }

    fn initial(&self, index: usize) -> Check<Frame, R::Stop> {
        self.charge(1)?;
        let source = self
            .source
            .initial()
            .map_err(|stop| {
                ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop.into()))
            })?
            .into_iter()
            .nth(index)
            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::InitialState))?;
        let count = self.plan.tasks.len();
        Ok(Frame {
            source: self.retain_source(source)?,
            elapsed: zero(),
            ages: self.admitted(funding::filled(self.resources, count, None))?,
            next: self.admitted(funding::filled(self.resources, count, 0))?,
            used_slots: Vec::new(),
            live: Vec::new(),
            processor: None,
            changes: Vec::new(),
            high: false,
            miss: false,
        })
    }

    fn copy(&self, frame: &Frame) -> Check<Frame, R::Stop> {
        self.charge(1)?;
        let mut live = Vec::new();
        for job in &frame.live {
            self.admitted(funding::identity_work(self.resources, &job.release))?;
            self.push(
                &mut live,
                TaskProductJob {
                    task_index: job.task_index,
                    slot: job.slot,
                    generation: job.generation,
                    occurrence: job.occurrence,
                    release: job.release.clone(),
                    demand: self.copy_rational(&job.demand)?,
                    jitter: self.copy_rational(&job.jitter)?,
                    deadline: self.copy_rational(&job.deadline)?,
                    activated_at: self.copy_rational(&job.activated_at)?,
                    service: self.copy_rational(&job.service)?,
                    ready: job.ready,
                    allowance_phase: job.allowance_phase,
                },
            )?;
        }
        let mut ages = Vec::new();
        for age in &frame.ages {
            self.charge(1)?;
            self.push(
                &mut ages,
                match age {
                    Some(age) => Some(self.copy_rational(age)?),
                    None => None,
                },
            )?;
        }
        let mut changes = Vec::new();
        for (index, source) in &frame.changes {
            self.admitted(funding::identity_work(self.resources, source))?;
            self.push(&mut changes, (*index, source.clone()))?;
        }
        Ok(Frame {
            source: Arc::clone(&frame.source),
            elapsed: self.copy_rational(&frame.elapsed)?,
            ages,
            next: self.admitted(funding::map(self.resources, &frame.next, |value| *value))?,
            used_slots: self.admitted(funding::map(
                self.resources,
                &frame.used_slots,
                |value| *value,
            ))?,
            live,
            processor: frame.processor,
            changes,
            high: frame.high,
            miss: frame.miss,
        })
    }

    fn task(&self, index: usize) -> Check<&filament_checked::model::task::Task, R::Stop> {
        self.plan
            .task_set
            .tasks()
            .get(index)
            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))
    }

    fn transition(
        &self,
        job: &TaskProductJob,
        action: TaskTransitionAction,
    ) -> Check<TaskTransitionIdentity, R::Stop> {
        self.charge(1)?;
        let task = self.task(job.task_index)?;
        self.charge(
            task.name()
                .len()
                .saturating_add(self.plan.task_set.name().len()),
        )?;
        self.admitted(funding::identity_work(self.resources, &job.release))?;
        Ok(TaskTransitionIdentity {
            action,
            task_set: self.plan.task_set.name().to_owned(),
            task: task.name().to_owned(),
            job: job.occurrence,
            slot: job.slot,
            generation: job.generation,
            release: job.release.clone(),
            source_transition: None,
            demand: self.copy_rational(&job.demand)?,
            jitter: self.copy_rational(&job.jitter)?,
            deadline: self.copy_rational(&job.deadline)?,
            priority: task.priority(),
            budget_delta: None,
        })
    }

    fn static_identity(
        &self,
        step: usize,
        identity: &TaskTransitionIdentity,
    ) -> Check<(), R::Stop> {
        self.charge(
            identity
                .task_set
                .len()
                .saturating_add(self.plan.task_set.name().len()),
        )?;
        if identity.task_set != self.plan.task_set.name() {
            return self.member(
                Some(step),
                "/transition/taskset",
                identity.task_set.clone(),
                self.plan.task_set.name().to_owned(),
            );
        }
        let mut selected = None;
        for task in self.plan.task_set.tasks() {
            self.charge(
                task.name()
                    .len()
                    .saturating_add(identity.task.len())
                    .saturating_add(1),
            )?;
            if task.name() == identity.task {
                selected = Some(task);
                break;
            }
        }
        let Some(task) = selected else {
            return self.member(
                Some(step),
                "/transition/task",
                identity.task.clone(),
                "a task declared by the task set".to_owned(),
            );
        };
        if identity.action == TaskTransitionAction::BudgetChange
            && task.criticality() != Criticality::Hi
        {
            return self.member(
                Some(step),
                "/transition/task",
                identity.task.clone(),
                format!("{} is not a hi task", task.name()),
            );
        }
        if identity.priority != task.priority() {
            return self.member(
                Some(step),
                "/transition/priority",
                self.shown(Diagnostic::Priority(&identity.priority))?,
                self.shown(Diagnostic::Priority(&task.priority()))?,
            );
        }
        Ok(())
    }

    fn compare(
        &self,
        step: usize,
        supplied: &TaskTransitionIdentity,
        derived: &TaskTransitionIdentity,
    ) -> Check<(), R::Stop> {
        macro_rules! field {
            ($name:literal, $field:ident, $kind:ident) => {{
                self.charge(1)?;
                if supplied.$field != derived.$field {
                    return self.member(
                        Some(step),
                        concat!("/transition/", $name),
                        self.shown(Diagnostic::$kind(&supplied.$field))?,
                        self.shown(Diagnostic::$kind(&derived.$field))?,
                    );
                }
            }};
        }
        self.charge(
            supplied
                .task_set
                .len()
                .saturating_add(derived.task_set.len()),
        )?;
        field!("taskset", task_set, Text);
        self.charge(supplied.task.len().saturating_add(derived.task.len()))?;
        field!("task", task, Text);
        field!("job", job, Count);
        field!("slot", slot, Count);
        field!("generation", generation, Count);
        self.admitted(funding::identity_work(self.resources, &supplied.release))?;
        self.admitted(funding::identity_work(self.resources, &derived.release))?;
        field!("release", release, Transition);
        for value in [&supplied.source_transition, &derived.source_transition]
            .into_iter()
            .flatten()
        {
            self.admitted(funding::identity_work(self.resources, value))?;
        }
        field!("source_transition", source_transition, OptionalTransition);
        for (name, a, b) in [
            ("demand", &supplied.demand, &derived.demand),
            ("jitter", &supplied.jitter, &derived.jitter),
            ("deadline", &supplied.deadline, &derived.deadline),
        ] {
            self.charge(1)?;
            if !self.cmp(a, b)?.is_eq() {
                return self.member(
                    Some(step),
                    &format!("/transition/{name}"),
                    self.rational(a)?,
                    self.rational(b)?,
                );
            }
        }
        field!("priority", priority, Priority);
        if let (Some(left), Some(right)) = (&supplied.budget_delta, &derived.budget_delta) {
            self.cmp(left, right)?;
        }
        field!("budget_delta", budget_delta, Budget);
        Ok(())
    }

    fn order(&self, a: &TaskProductJob, b: &TaskProductJob) -> Check<Ordering, R::Stop> {
        self.charge(1)?;
        let (left, right) = (self.task(a.task_index)?, self.task(b.task_index)?);
        let leading = match self.plan.policy {
            SchedulingPolicy::FixedPriority | SchedulingPolicy::Amc => {
                left.priority().cmp(&right.priority())
            }
            SchedulingPolicy::Edf => {
                self.charge(left.name().len().saturating_add(right.name().len()))?;
                self.cmp(&a.deadline, &b.deadline)?
                    .then_with(|| left.name().cmp(right.name()))
            }
        };
        if !leading.is_eq() {
            return Ok(leading);
        }
        Ok(self
            .cmp(&a.activated_at, &b.activated_at)?
            .then_with(|| a.occurrence.cmp(&b.occurrence)))
    }

    fn exhausted(&self, job: &TaskProductJob) -> Check<bool, R::Stop> {
        self.charge(1)?;
        let task = self.task(job.task_index)?;
        if task.criticality() == Criticality::Hi && job.allowance_phase == AllowancePhase::Lo {
            if let Wcet::Dual { lo, .. } = task.wcet() {
                return Ok(self.cmp(&job.service, lo)?.is_ge());
            }
        }
        Ok(false)
    }

    fn scheduler(&self, frame: &Frame) -> Check<Option<(TaskTransitionIdentity, Frame)>, R::Stop> {
        self.charge(1)?;
        if let Some((index, source)) = frame.changes.first() {
            let job = frame
                .live
                .get(*index)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            let Wcet::Dual { lo, hi } = self.task(job.task_index)?.wcet() else {
                return Ok(None);
            };
            let mut next = self.copy(frame)?;
            next.live[*index].allowance_phase = AllowancePhase::Hi;
            self.charge(next.changes.len())?;
            next.changes.remove(0);
            let mut identity = self.transition(job, TaskTransitionAction::BudgetChange)?;
            self.admitted(funding::identity_work(self.resources, source))?;
            identity.source_transition = Some(source.clone());
            identity.budget_delta = Some(self.sub(hi, lo)?);
            return Ok(Some((identity, next)));
        }
        if !frame.miss {
            for job in &frame.live {
                self.charge(1)?;
                if self.cmp(&frame.elapsed, &job.deadline)?.is_ge()
                    && self.cmp(&job.service, &job.demand)?.is_lt()
                {
                    let mut next = self.copy(frame)?;
                    next.miss = true;
                    return Ok(Some((
                        self.transition(job, TaskTransitionAction::DeadlineMiss)?,
                        next,
                    )));
                }
            }
        }
        if let Some(index) = frame.processor {
            let job = frame
                .live
                .get(index)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            if self.cmp(&job.service, &job.demand)?.is_ge() {
                let Some(generation) = job.generation.checked_add(1) else {
                    return Ok(None);
                };
                let mut next = self.copy(frame)?;
                self.charge(next.live.len())?;
                next.live.remove(index);
                next.processor = None;
                let mut found = false;
                for (task, slot, counter) in &mut next.used_slots {
                    self.charge(1)?;
                    if (*task, *slot) == (job.task_index, job.slot) {
                        *counter = generation;
                        found = true;
                        break;
                    }
                }
                if !found {
                    self.push(&mut next.used_slots, (job.task_index, job.slot, generation))?;
                }
                return Ok(Some((
                    self.transition(job, TaskTransitionAction::Complete)?,
                    next,
                )));
            }
            if self.exhausted(job)? {
                let mut next = self.copy(frame)?;
                next.processor = None;
                return Ok(Some((
                    self.transition(job, TaskTransitionAction::Preempt)?,
                    next,
                )));
            }
        }
        let mut best = None;
        for (index, job) in frame.live.iter().enumerate() {
            self.charge(1)?;
            if !job.ready || self.exhausted(job)? {
                continue;
            }
            if let Some(previous) = best {
                if !self.order(job, &frame.live[previous])?.is_lt() {
                    continue;
                }
            }
            best = Some(index);
        }
        let Some(best) = best else {
            return Ok(None);
        };
        let mut next = self.copy(frame)?;
        if let Some(current) = frame.processor {
            if current == best || !self.order(&frame.live[best], &frame.live[current])?.is_lt() {
                return Ok(None);
            }
            next.processor = None;
            return Ok(Some((
                self.transition(&frame.live[current], TaskTransitionAction::Preempt)?,
                next,
            )));
        }
        next.processor = Some(best);
        let action = if frame.live[best].service.is_zero() {
            TaskTransitionAction::Dispatch
        } else {
            TaskTransitionAction::Resume
        };
        Ok(Some((self.transition(&frame.live[best], action)?, next)))
    }

    fn delay(&self, frame: &Frame, amount: &Rational) -> Check<Option<Frame>, R::Stop> {
        self.charge(1)?;
        if !amount.is_zero() && self.scheduler(frame)?.is_some() {
            return Ok(None);
        }
        for (index, job) in frame.live.iter().enumerate() {
            self.charge(1)?;
            if !frame.miss
                && self.cmp(&job.deadline, &frame.elapsed)?.is_gt()
                && self
                    .cmp(amount, &self.sub(&job.deadline, &frame.elapsed)?)?
                    .is_gt()
            {
                return Ok(None);
            }
            let release = self.add(&job.activated_at, &job.jitter)?;
            if !job.ready
                && self.cmp(&release, &frame.elapsed)?.is_gt()
                && self
                    .cmp(amount, &self.sub(&release, &frame.elapsed)?)?
                    .is_gt()
            {
                return Ok(None);
            }
            if frame.processor == Some(index) && self.cmp(&job.service, &job.demand)?.is_lt() {
                if self
                    .cmp(amount, &self.sub(&job.demand, &job.service)?)?
                    .is_gt()
                {
                    return Ok(None);
                }
                if self.task(job.task_index)?.criticality() == Criticality::Hi
                    && job.allowance_phase == AllowancePhase::Lo
                {
                    if let Wcet::Dual { lo, .. } = self.task(job.task_index)?.wcet() {
                        if self.cmp(&job.service, lo)?.is_lt()
                            && self.cmp(amount, &self.sub(lo, &job.service)?)?.is_gt()
                        {
                            return Ok(None);
                        }
                    }
                }
            }
        }
        let Some(source) = self
            .source
            .delay(&frame.source, amount)
            .map_err(|stop| ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop)))?
        else {
            return Ok(None);
        };
        let mut next = self.copy(frame)?;
        next.source = self.retain_source(source)?;
        next.elapsed = self.add(&frame.elapsed, amount)?;
        for (task, age) in next.ages.iter_mut().enumerate() {
            self.charge(1)?;
            if let Some(age) = age {
                *age = self.add(age, amount)?;
                if matches!(self.task(task)?.arrival(), Arrival::Periodic { .. })
                    && self
                        .cmp(age, super::plan::spacing(self.task(task)?))?
                        .is_gt()
                {
                    return Ok(None);
                }
            }
        }
        for (index, job) in next.live.iter_mut().enumerate() {
            self.charge(1)?;
            if frame.processor == Some(index) {
                job.service = self.add(&job.service, amount)?;
            }
            job.ready = self
                .cmp(&next.elapsed, &self.add(&job.activated_at, &job.jitter)?)?
                .is_ge();
        }
        Ok(Some(next))
    }

    fn sources(&self, frame: &Frame) -> Check<Vec<Candidate>, R::Stop> {
        self.charge(1)?;
        let mut candidates = Vec::new();
        if !frame.changes.is_empty() {
            return Ok(candidates);
        }
        let steps = self
            .source
            .steps(&frame.source)
            .map_err(|_| ReplayStop::Product(TaskProductReplayRefusal::UnresolvedChoice))?;
        for (step, reached) in steps {
            self.charge(1)?;
            let mut next = self.copy(frame)?;
            next.source = self.retain_source(reached)?;
            let mut switches = false;
            for switch in &self.plan.mode_switches {
                self.charge(
                    switch
                        .operation
                        .len()
                        .saturating_add(step.operation().len())
                        .saturating_add(1),
                )?;
                switches |= switch.operation == step.operation();
            }
            if !frame.high && switches {
                next.high = true;
                let mut pending = Vec::new();
                for (index, job) in frame.live.iter().enumerate() {
                    self.charge(1)?;
                    if self.task(job.task_index)?.criticality() == Criticality::Hi {
                        self.push(&mut pending, index)?;
                    }
                }
                self.sort(&mut pending, |a, b| {
                    let left = &frame.live[*a];
                    let right = &frame.live[*b];
                    let tasks = self.plan.task_set.tasks();
                    self.charge(
                        tasks[left.task_index]
                            .name()
                            .len()
                            .saturating_add(tasks[right.task_index].name().len())
                            .saturating_add(1),
                    )?;
                    let names = tasks[left.task_index]
                        .name()
                        .cmp(tasks[right.task_index].name());
                    if !names.is_eq() {
                        return Ok(names);
                    }
                    Ok(self
                        .cmp(&left.activated_at, &right.activated_at)?
                        .then_with(|| left.occurrence.cmp(&right.occurrence)))
                })?;
                for index in pending {
                    self.admitted(funding::identity_work(self.resources, step.transition()))?;
                    self.push(&mut next.changes, (index, step.transition().clone()))?;
                }
            }
            let mut activations = Vec::new();
            let mut enabled = true;
            for release in &self.plan.releases {
                self.charge(
                    release
                        .operation
                        .len()
                        .saturating_add(step.operation().len())
                        .saturating_add(1),
                )?;
                if release.operation != step.operation() {
                    continue;
                }
                let mut selected = None;
                for (index, task) in self.plan.task_set.tasks().iter().enumerate() {
                    self.charge(
                        task.name()
                            .len()
                            .saturating_add(release.task.name().len())
                            .saturating_add(1),
                    )?;
                    if task.name() == release.task.name() {
                        selected = Some(index);
                        break;
                    }
                }
                let task_index =
                    selected.ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
                let task = self.task(task_index)?;
                if let Some(age) = &frame.ages[task_index] {
                    let spacing = super::plan::spacing(task);
                    if match task.arrival() {
                        Arrival::Periodic { .. } => !self.cmp(age, spacing)?.is_eq(),
                        Arrival::Sporadic { .. } => self.cmp(age, spacing)?.is_lt(),
                    } {
                        enabled = false;
                        break;
                    }
                }
                if !task.jitter().is_zero() {
                    return Err(ReplayStop::Product(
                        TaskProductReplayRefusal::UnresolvedChoice,
                    ));
                }
                let mut available = None;
                for slot in 0..self.plan.tasks[task_index].max_jobs {
                    self.charge(frame.live.len().saturating_add(1))?;
                    if !frame
                        .live
                        .iter()
                        .any(|job| job.task_index == task_index && job.slot == slot)
                    {
                        available = Some(slot);
                        break;
                    }
                }
                let Some(slot) = available else {
                    enabled = false;
                    break;
                };
                let mut generation = 0;
                for (owner, occupied, counter) in &frame.used_slots {
                    self.charge(1)?;
                    if (*owner, *occupied) == (task_index, slot) {
                        generation = *counter;
                        break;
                    }
                }
                let occurrence = frame.next[task_index];
                next.next[task_index] = occurrence.checked_add(1).ok_or(ReplayStop::Product(
                    TaskProductReplayRefusal::UnresolvedChoice,
                ))?;
                next.ages[task_index] = Some(zero());
                let demand = match task.wcet() {
                    Wcet::Single(value) => value,
                    Wcet::Dual { hi, .. } => hi,
                };
                self.admitted(funding::identity_work(self.resources, step.transition()))?;
                let job = TaskProductJob {
                    task_index,
                    slot,
                    generation,
                    occurrence,
                    release: step.transition().clone(),
                    demand: self.copy_rational(demand)?,
                    jitter: self.copy_rational(task.jitter())?,
                    deadline: self.add(&frame.elapsed, task.deadline())?,
                    activated_at: self.copy_rational(&frame.elapsed)?,
                    service: zero(),
                    ready: true,
                    allowance_phase: if task.criticality() == Criticality::Hi && next.high {
                        AllowancePhase::Hi
                    } else {
                        AllowancePhase::Lo
                    },
                };
                let mut identity = self.transition(&job, TaskTransitionAction::Activate)?;
                self.admitted(funding::identity_work(self.resources, step.transition()))?;
                identity.source_transition = Some(step.transition().clone());
                self.push(&mut activations, identity)?;
                self.push(&mut next.live, job)?;
            }
            if !enabled {
                continue;
            }
            self.sort(&mut activations, |a, b| {
                self.charge(a.task.len().saturating_add(b.task.len()).saturating_add(1))?;
                Ok(a.task.cmp(&b.task))
            })?;
            self.admitted(funding::identity_work(self.resources, step.transition()))?;
            self.push(
                &mut candidates,
                Candidate {
                    source: step.transition().clone(),
                    after: next,
                    activations,
                },
            )?;
        }
        Ok(candidates)
    }

    fn source_key(&self, frame: &Frame) -> Check<String, R::Stop> {
        let key = self
            .resources
            .source_key(self.source, frame.source.discrete())?;
        self.charge(key.as_bytes().len().saturating_mul(2))?;
        let mut text = key.hex();
        for (place, value) in frame.source.clocks().values().iter().enumerate() {
            self.charge(1)?;
            self.text(&mut text, "|")?;
            let source_place = self
                .source
                .places()
                .get(place)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            if !self.source.live(source_place, frame.source.discrete()) {
                self.text(&mut text, "-")?;
                continue;
            }
            let ceiling = self
                .source_ceilings
                .get(source_place.clock().index())
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            if self.cmp(value, ceiling)?.is_gt() {
                self.text(&mut text, ">")?;
            } else {
                self.text(&mut text, "=")?;
                self.text(&mut text, &self.rational(value)?)?;
            }
        }
        Ok(text)
    }

    fn number(&self, target: &mut String, value: impl std::fmt::Display) -> Check<(), R::Stop> {
        self.charge(20)?;
        self.text(target, &value.to_string())
    }

    fn post_key(&self, frame: &Frame) -> Check<StateKey, R::Stop> {
        let mut text = self.source_key(frame)?;
        self.text(&mut text, "|")?;
        for (index, age) in frame.ages.iter().enumerate() {
            self.number(&mut text, index)?;
            self.text(&mut text, ":")?;
            self.text(
                &mut text,
                &match age {
                    Some(age) => self.rational(age)?,
                    None => "-".to_owned(),
                },
            )?;
            self.text(&mut text, ";")?;
        }
        let mut jobs = self.admitted(funding::refs(self.resources, &frame.live))?;
        self.admitted(funding::sort(self.resources, &mut jobs, |a, b| {
            (a.task_index, a.slot).cmp(&(b.task_index, b.slot))
        }))?;
        for job in jobs {
            self.text(&mut text, "|")?;
            self.number(&mut text, job.task_index)?;
            self.text(&mut text, ":")?;
            self.number(&mut text, job.slot)?;
            self.text(&mut text, ":")?;
            for value in [
                &job.demand,
                &job.jitter,
                &self.sub(&job.deadline, &frame.elapsed)?,
                &job.service,
            ] {
                self.text(&mut text, &self.rational(value)?)?;
                self.text(&mut text, ":")?;
            }
            self.text(
                &mut text,
                if job.allowance_phase == AllowancePhase::Hi {
                    "h:"
                } else {
                    "l:"
                },
            )?;
            self.text(&mut text, if job.ready { "r:" } else { "p:" })?;
            let running = frame
                .processor
                .and_then(|index| frame.live.get(index))
                .is_some_and(|running| {
                    (running.task_index, running.slot) == (job.task_index, job.slot)
                });
            self.text(&mut text, if running { "x:" } else { "-:" })?;
            self.text(&mut text, &self.identity_text(&job.release)?)?;
        }
        self.text(&mut text, if frame.high { "h" } else { "l" })?;
        for (index, source) in &frame.changes {
            let job = frame
                .live
                .get(*index)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            self.text(&mut text, ":")?;
            self.number(&mut text, job.task_index)?;
            self.text(&mut text, "@")?;
            self.number(&mut text, job.slot)?;
            self.text(&mut text, "#")?;
            self.number(&mut text, job.generation)?;
            self.text(&mut text, "@")?;
            self.number(&mut text, job.occurrence)?;
            self.text(&mut text, ":")?;
            self.text(&mut text, &self.identity_text(source)?)?;
        }
        self.text(&mut text, if frame.miss { "!" } else { "." })?;
        Ok(StateKey::from_canonical_bytes(text.into_bytes()))
    }

    fn loop_key(&self, frame: &Frame) -> Check<String, R::Stop> {
        let mut text = self.source_key(frame)?;
        self.text(&mut text, if frame.high { "|h" } else { "|l" })?;
        for (index, source) in &frame.changes {
            let job = frame
                .live
                .get(*index)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            self.text(&mut text, ":")?;
            self.number(&mut text, job.task_index)?;
            self.text(&mut text, "@")?;
            self.number(&mut text, job.slot)?;
            self.text(&mut text, "#")?;
            self.number(&mut text, job.generation)?;
            self.text(&mut text, "@")?;
            self.number(&mut text, job.occurrence)?;
            self.text(&mut text, ":")?;
            self.text(&mut text, &self.identity_text(source)?)?;
        }
        for (task, age) in frame.ages.iter().enumerate() {
            self.number(&mut text, task)?;
            self.text(&mut text, ":")?;
            self.text(
                &mut text,
                &match age {
                    Some(age) => self.rational(age)?,
                    None => "-".to_owned(),
                },
            )?;
            self.text(&mut text, ";")?;
        }
        let mut rows = Vec::new();
        for (index, job) in frame.live.iter().enumerate() {
            self.charge(1)?;
            let mut row = String::new();
            self.number(&mut row, job.task_index)?;
            for value in [
                &job.demand,
                &job.jitter,
                &self.sub(&job.deadline, &frame.elapsed)?,
                &job.service,
            ] {
                self.text(&mut row, ":")?;
                self.text(&mut row, &self.rational(value)?)?;
            }
            self.text(&mut row, ":")?;
            match self.task(job.task_index)?.priority() {
                Some(value) => self.number(&mut row, value)?,
                None => self.text(&mut row, "-")?,
            }
            self.text(
                &mut row,
                if job.allowance_phase == AllowancePhase::Hi {
                    ":hi:"
                } else {
                    ":lo:"
                },
            )?;
            self.text(&mut row, if job.ready { "r:" } else { "p:" })?;
            self.text(
                &mut row,
                if frame.processor == Some(index) {
                    "x:"
                } else {
                    "-:"
                },
            )?;
            self.text(&mut row, &self.identity_text(&job.release)?)?;
            self.push(&mut rows, row)?;
        }
        self.sort(&mut rows, |a, b| {
            self.charge(a.len().saturating_add(b.len()).saturating_add(1))?;
            Ok(a.cmp(b))
        })?;
        for row in rows {
            self.text(&mut text, "|")?;
            self.text(&mut text, &row)?;
        }
        self.text(&mut text, if frame.miss { "!" } else { "." })?;
        Ok(text)
    }

    fn run(&self, trace: &TaskProductTrace, keys: &[&StateKey]) -> Check<(), R::Stop> {
        self.charge(1)?;
        let synthetic = matches!(
            trace.steps.last().map(|step| &step.transition),
            Some(TaskProductTransition::TerminalStutter)
        );
        if keys.len() != trace.steps.len()
            && !(synthetic && keys.len().checked_add(1) == Some(trace.steps.len()))
        {
            return Err(ReplayStop::Product(TaskProductReplayRefusal::Transition));
        }
        let mut state = self.initial(trace.initial_state)?;
        let mut entry = if trace.lasso_entry == Some(0) {
            Some((self.loop_key(&state)?, self.copy_rational(&state.elapsed)?))
        } else {
            None
        };
        let mut at = 0;
        while at < trace.steps.len() {
            self.charge(1)?;
            let recorded = &trace.steps[at];
            let Some(delayed) = self.delay(&state, &recorded.delay)? else {
                return self.member(
                    Some(at),
                    "/delay",
                    self.rational(&recorded.delay)?,
                    "a delay the rebuilt product admits".to_owned(),
                );
            };
            state = delayed;
            let consumed = match &recorded.transition {
                TaskProductTransition::TerminalStutter => {
                    let quiescent =
                        self.source
                            .is_quiescent(state.source.discrete())
                            .map_err(|stop| {
                                ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop))
                            })?;
                    let source = self.source.steps(&state.source).map_err(|stop| {
                        ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop))
                    })?;
                    if !self.cmp(&recorded.delay, &zero())?.is_gt() {
                        return self.member(
                            Some(at),
                            "/delay",
                            self.rational(&recorded.delay)?,
                            "a positive terminal-stutter delay".to_owned(),
                        );
                    }
                    if !quiescent
                        || !source.is_empty()
                        || !state.live.is_empty()
                        || at + 1 != trace.steps.len()
                        || trace.lasso_entry != Some(at)
                    {
                        return self.member(
                            Some(at),
                            "/transition",
                            "terminal-stutter".to_owned(),
                            "loop entry is not terminal".to_owned(),
                        );
                    }
                    1
                }
                TaskProductTransition::Source(identity) => {
                    let candidates = self.sources(&state)?;
                    let mut selected = None;
                    let mut activating = None;
                    for (index, candidate) in candidates.iter().enumerate() {
                        self.admitted(funding::identity_work(self.resources, &candidate.source))?;
                        if &candidate.source == identity {
                            if candidate.activations.is_empty() {
                                selected = Some(index);
                                break;
                            }
                            activating = Some(index);
                        }
                    }
                    if let Some(index) = selected {
                        state = self.copy(&candidates[index].after)?;
                    } else if let Some(index) = activating {
                        let first = &candidates[index].activations[0];
                        return self.member(
                            Some(at),
                            "/transition/type",
                            "transition".to_owned(),
                            format!("task-transition activate {}#{}", first.task, first.job),
                        );
                    } else {
                        return self.member(
                            Some(at),
                            "/transition",
                            "transition".to_owned(),
                            "no enabled source transition".to_owned(),
                        );
                    }
                    1
                }
                TaskProductTransition::Task(identity)
                    if identity.action == TaskTransitionAction::Activate =>
                {
                    self.static_identity(at, identity)?;
                    let candidates = self.sources(&state)?;
                    let mut first = None;
                    let mut named = None;
                    let mut exact = None;
                    for (index, candidate) in candidates.iter().enumerate() {
                        for activation in &candidate.activations {
                            self.charge(
                                activation
                                    .task
                                    .len()
                                    .saturating_add(identity.task.len())
                                    .saturating_add(1),
                            )?;
                            first.get_or_insert(index);
                            if activation.task == identity.task {
                                named.get_or_insert(index);
                                if activation.job == identity.job {
                                    exact.get_or_insert(index);
                                }
                            }
                        }
                    }
                    let Some(index) = exact.or(named).or(first) else {
                        return self.member(
                            Some(at),
                            "/transition",
                            "activate".to_owned(),
                            "no enabled activation".to_owned(),
                        );
                    };
                    let chosen = &candidates[index];
                    for (offset, derived) in chosen.activations.iter().enumerate() {
                        self.charge(1)?;
                        let index = at
                            .checked_add(offset)
                            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
                        let Some(step) = trace.steps.get(index) else {
                            return self.member(
                                Some(index),
                                "/transition",
                                "end of trace".to_owned(),
                                format!("activate {}#{}", derived.task, derived.job),
                            );
                        };
                        let TaskProductTransition::Task(supplied) = &step.transition else {
                            return self.member(
                                Some(index),
                                "/transition",
                                self.shown(Diagnostic::Step(&step.transition))?,
                                format!("activate {}#{}", derived.task, derived.job),
                            );
                        };
                        if supplied.action != TaskTransitionAction::Activate {
                            return self.member(
                                Some(index),
                                "/transition",
                                self.shown(Diagnostic::Step(&step.transition))?,
                                format!("activate {}#{}", derived.task, derived.job),
                            );
                        }
                        if offset > 0 {
                            if !step.delay.is_zero() {
                                return self.member(
                                    Some(index),
                                    "/delay",
                                    self.rational(&step.delay)?,
                                    "0".to_owned(),
                                );
                            }
                            self.static_identity(index, supplied)?;
                        }
                        self.compare(index, supplied, derived)?;
                    }
                    state = self.copy(&chosen.after)?;
                    chosen.activations.len()
                }
                TaskProductTransition::Task(supplied) => {
                    self.static_identity(at, supplied)?;
                    let Some((derived, next)) = self.scheduler(&state)? else {
                        return self.member(
                            Some(at),
                            "/transition",
                            self.shown(Diagnostic::Action(&supplied.action))?,
                            "no enabled step with this action".to_owned(),
                        );
                    };
                    if supplied.action != derived.action {
                        return self.member(
                            Some(at),
                            "/transition",
                            self.shown(Diagnostic::Action(&supplied.action))?,
                            "no enabled step with this action".to_owned(),
                        );
                    }
                    self.compare(at, supplied, &derived)?;
                    state = next;
                    1
                }
            };
            for offset in 0..consumed {
                self.charge(1)?;
                let index = at + offset;
                if let Some(recorded) = keys.get(index) {
                    let actual = self.post_key(&state)?;
                    self.charge(
                        actual
                            .as_bytes()
                            .len()
                            .saturating_add(recorded.as_bytes().len()),
                    )?;
                    if &actual != *recorded {
                        self.charge(
                            actual
                                .as_bytes()
                                .len()
                                .saturating_add(recorded.as_bytes().len())
                                .saturating_mul(2),
                        )?;
                        return self.member(
                            Some(index),
                            "/post_state",
                            recorded.hex(),
                            actual.hex(),
                        );
                    }
                }
                if trace.lasso_entry == Some(index + 1) {
                    entry = Some((self.loop_key(&state)?, self.copy_rational(&state.elapsed)?));
                }
            }
            at = at
                .checked_add(consumed)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
        }
        if trace.lasso_entry.is_some() && !synthetic {
            let Some((start, elapsed)) = entry else {
                return Err(ReplayStop::Product(TaskProductReplayRefusal::Transition));
            };
            let end = self.loop_key(&state)?;
            self.charge(start.len().saturating_add(end.len()))?;
            if start != end {
                return self.member(
                    Some(trace.steps.len().saturating_sub(1)),
                    "/post_state",
                    "the last loop step's state".to_owned(),
                    "does not return to the loop entry".to_owned(),
                );
            }
            let elapsed = self.sub(&state.elapsed, &elapsed)?;
            if !self.cmp(&elapsed, &zero())?.is_gt() {
                return self.member(
                    None,
                    "/loop",
                    format!("loop elapsed {}", self.rational(&elapsed)?),
                    "a positive loop elapsed time".to_owned(),
                );
            }
        }
        Ok(())
    }
}
