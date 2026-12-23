// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent concrete task sequence replay, including post-miss continuation.
//!
//! Certificate lowering stops at the first miss. This executor instead keeps
//! concrete native jobs and continues scheduling after its one miss latch.
//! It never invokes certificate admission to reject a replayable bounded path.

use ix_trace_rs::implements;
use std::cell::{OnceCell, RefCell};
use std::cmp::Ordering;
use std::sync::Arc;

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::{Rational, StorageBox};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    AllowancePhase, ModelKeyEncoder, ModelSimState, ModelSystem, TaskProductJob, TaskProductPlan,
    TaskProductReplayRefusal, TaskProductStateKeyRefusal, TimedState, TimedSystem,
};
use fsl_eval::simulation::StateKey;
use fsl_foundation::task_transition::{
    TaskProductTransition, TaskTransitionAction, TaskTransitionIdentity,
};

use super::funding::{self, Funding, Stop};
use super::replay_resources::{Diagnostic, TaskReplayResourceRefusal};

/// Borrowed adapters to the original replay caller's resource policies.
/// None of these operations may create a counter, ledger, cancellation token,
/// default identity limit, or a replacement source budget.
pub(in super::super) trait ReplayResources: Funding {
    type Stop;

    fn denied(&self) -> Self::Stop;
    fn allocation(&self) -> Self::Stop;
    fn size_overflow(&self) -> Self::Stop;
    fn prepare_key<'s, 'a>(
        &self,
        source: &'s ModelSystem<'a>,
    ) -> Result<ModelKeyEncoder<'s, 'a>, ReplayStop<Self::Stop>>;
    fn source_key(
        &self,
        encoder: &mut ModelKeyEncoder<'_, '_>,
        state: &ModelSimState,
    ) -> Result<Vec<u8>, ReplayStop<Self::Stop>>;
    /// The original native transition's canonical JSON object spelling.
    fn identity(&self, value: &ModelTransition) -> Result<String, Self::Stop>;
    /// Exact reduced numerator/denominator spelling, including `/1`.
    fn rational(&self, value: &Rational) -> Result<String, Self::Stop>;
    fn debug(&self, value: Diagnostic<'_>) -> Result<String, Self::Stop>;
    fn add(&self, left: &Rational, right: &Rational) -> Result<Rational, Self::Stop>;
    fn sub(&self, left: &Rational, right: &Rational) -> Result<Rational, Self::Stop>;
    fn compare(&self, left: &Rational, right: &Rational) -> Result<Ordering, Self::Stop>;
    fn copy_rational(&self, value: &Rational) -> Result<Rational, Self::Stop>;
    /// A kernel stop of exact arithmetic or of a model evaluation.
    fn kernel(&self, stop: filament_exact::Stop) -> Self::Stop;
    /// A canonical stop record returned by a model-key operation.
    fn stopped(&self, record: fsl_foundation::stop_record::StopRecord) -> Self::Stop;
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

/// Borrowed native steps: admission need not clone an immutable input path.
pub(super) struct Sequence<'a> {
    pub initial_state: usize,
    pub steps: Vec<Step<'a>>,
    pub lasso_entry: Option<usize>,
}

pub(super) struct Step<'a> {
    pub delay: &'a Rational,
    pub transition: &'a TaskProductTransition,
}

/// Internal execution registers. Slots, activation counts and pending indices
/// are algorithm storage; native jobs and transition identities remain shared.
struct Frame {
    source: Arc<TimedState>,
    elapsed: Rational,
    ages: Vec<Option<Rational>>,
    next: Vec<u64>,
    used_slots: Vec<(usize, u64, u64)>,
    live: Vec<TaskProductJob>,
    release_keys: Vec<OnceCell<String>>,
    discrete_key: OnceCell<String>,
    processor: Option<usize>,
    changes: Vec<(usize, ModelTransition)>,
    high: bool,
    miss: bool,
}

struct Candidate {
    source: ModelTransition,
    reached: Arc<TimedState>,
    jobs: Vec<TaskProductJob>,
    changes: Vec<(usize, ModelTransition)>,
    high: bool,
    activations: Vec<usize>,
}

struct Scheduled {
    index: usize,
    action: TaskTransitionAction,
}

/// A generated key can be retained or compared without retaining a duplicate.
enum KeyOutput<'a> {
    Text(String),
    Compare {
        expected: &'a [u8],
        at: usize,
        equal: bool,
    },
}

struct Replay<'k, 's, 'a, 'r, R> {
    source: &'k TimedSystem<'s, 'a>,
    plan: &'k TaskProductPlan<'a>,
    source_ceilings: &'k [StorageBox<Rational>],
    resources: &'r R,
    encoder: RefCell<Option<ModelKeyEncoder<'s, 'a>>>,
}

/// Execute an honest finite prefix or check its supplied positive-time loop.
/// Refutation settlement (one miss before loop entry) belongs to the caller.
/// `post_keys` contains the actual wire steps; a synthetic final terminal
/// marker alone may have no recorded post-state.
#[implements("FR-237-AC-10", "FR-237-AC-11", "FR-237-AC-12", "FR-237-AC-16")]
pub(super) fn replay<R: ReplayResources>(
    source: &TimedSystem<'_, '_>,
    plan: &TaskProductPlan<'_>,
    source_ceilings: &[StorageBox<Rational>],
    trace: &Sequence<'_>,
    post_keys: &[&StateKey],
    resources: &R,
) -> Check<(), R::Stop> {
    Replay {
        source,
        plan,
        source_ceilings,
        resources,
        encoder: RefCell::new(None),
    }
    .run(trace, post_keys)
}

impl<R: ReplayResources> Replay<'_, '_, '_, '_, R> {
    fn retain_source(&self, value: TimedState) -> Check<Arc<TimedState>, R::Stop> {
        self.spend(1)?;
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
            Stop::Allocation => ReplayStop::Resource(self.resources.allocation()),
            Stop::Work => ReplayStop::Resource(self.resources.denied()),
            Stop::Kernel(stop) => ReplayStop::Resource(self.resources.kernel(stop)),
            Stop::Stopped(stop) => ReplayStop::Resource(self.resources.stopped(stop)),
            Stop::SourceKey(fsl_eval::simulation::model::ModelKeyError::Stopped(stop)) => {
                ReplayStop::Resource(self.resources.stopped(stop))
            }
            Stop::SourceKey(_) => ReplayStop::Product(TaskProductReplayRefusal::Transition),
            Stop::Automaton(_) | Stop::Plan(_) | Stop::Key(_) => {
                ReplayStop::Product(TaskProductReplayRefusal::Transition)
            }
        })
    }

    fn spend(&self, count: usize) -> Check<(), R::Stop> {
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

    fn kernel<T>(&self, result: Result<T, filament_exact::Stop>) -> Check<T, R::Stop> {
        result.map_err(|stop| ReplayStop::Resource(self.resources.kernel(stop)))
    }

    fn zero(&self) -> Check<Rational, R::Stop> {
        self.kernel(super::kernel::zero(self.resources.route()))
    }

    fn boxed(&self, value: Rational) -> Check<StorageBox<Rational>, R::Stop> {
        self.kernel(crate::certificate::exact_ops::boxed(
            value,
            self.resources.route(),
        ))
    }

    /// One model evaluation over the caller's context.
    fn eval<T>(&self, body: impl FnOnce(&mut fsl_eval::context::EvalContext<'_>) -> T) -> T {
        funding::eval(self.resources, body)
    }

    #[implements("FR-237-AC-16")]
    fn sort<T>(
        &self,
        values: &mut [T],
        compare: impl Fn(&T, &T) -> Check<Ordering, R::Stop>,
    ) -> Check<(), R::Stop> {
        for start in 1..values.len() {
            self.spend(1)?;
            let mut at = start;
            while at > 0 {
                self.spend(1)?;
                if compare(self.entry(values, at - 1)?, self.entry(values, at)?)?.is_le() {
                    break;
                }
                self.spend(1)?;
                values.swap(at - 1, at);
                at -= 1;
            }
        }
        Ok(())
    }

    #[implements("FR-237-AC-12")]
    fn entry<'v, T>(&self, values: &'v [T], index: usize) -> Check<&'v T, R::Stop> {
        values
            .get(index)
            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))
    }

    #[implements("FR-237-AC-12")]
    fn entry_mut<'v, T>(&self, values: &'v mut [T], index: usize) -> Check<&'v mut T, R::Stop> {
        values
            .get_mut(index)
            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))
    }

    fn identity_text(&self, value: &ModelTransition) -> Check<String, R::Stop> {
        self.resources.identity(value).map_err(ReplayStop::Resource)
    }

    #[implements("FR-237-AC-16")]
    fn clone_transition(&self, value: &ModelTransition) -> Check<ModelTransition, R::Stop> {
        self.admitted(funding::transition_clone_work(self.resources, value))?;
        if !self.resources.retain(value.retained_bytes()) {
            return Err(ReplayStop::Resource(self.resources.denied()));
        }
        Ok(value.clone())
    }

    #[implements("FR-237-AC-16")]
    fn member(
        &self,
        step: Option<usize>,
        member: &str,
        supplied: String,
        recomputed: String,
    ) -> Check<(), R::Stop> {
        self.spend(supplied.len().saturating_add(recomputed.len()))?;
        let mut pointer = String::new();
        self.text(&mut pointer, member)?;
        Err(ReplayStop::Product(TaskProductReplayRefusal::Member {
            step,
            member: pointer,
            supplied,
            recomputed,
        }))
    }

    #[implements("FR-237-AC-16")]
    fn activation(&self, job: &TaskProductJob, transition: bool) -> Check<String, R::Stop> {
        self.shown(Diagnostic::Activation {
            task: self.task(job.task_index)?.name(),
            occurrence: job.occurrence,
            transition,
        })
    }

    #[implements("FR-237-AC-16")]
    fn message(&self, parts: &[&str]) -> Check<String, R::Stop> {
        let mut text = String::new();
        for part in parts {
            self.spend(1)?;
            self.text(&mut text, part)?;
        }
        Ok(text)
    }

    #[implements("FR-237-AC-16")]
    fn initial(&self, index: usize) -> Check<Frame, R::Stop> {
        self.spend(1)?;
        let source = self
            .eval(|ctx| self.source.initial(ctx))
            .map_err(|stop| {
                ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop.into()))
            })?
            .into_iter()
            .nth(index)
            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::InitialState))?;
        let count = self.plan.tasks.len();
        Ok(Frame {
            source: self.retain_source(source)?,
            elapsed: self.zero()?,
            ages: self.admitted(funding::filled_with(self.resources, count, || None))?,
            next: self.admitted(funding::filled(self.resources, count, 0))?,
            used_slots: Vec::new(),
            live: Vec::new(),
            release_keys: Vec::new(),
            discrete_key: OnceCell::new(),
            processor: None,
            changes: Vec::new(),
            high: false,
            miss: false,
        })
    }

    fn task(&self, index: usize) -> Check<&filament_checked::model::task::Task, R::Stop> {
        self.plan
            .task_set
            .tasks()
            .get(index)
            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))
    }

    #[implements("FR-237-AC-16")]
    fn static_identity(
        &self,
        step: usize,
        identity: &TaskTransitionIdentity,
    ) -> Check<(), R::Stop> {
        self.spend(
            identity
                .task_set
                .len()
                .saturating_add(self.plan.task_set.name().len()),
        )?;
        if identity.task_set != self.plan.task_set.name() {
            return self.member(
                Some(step),
                "/transition/taskset",
                self.message(&[&identity.task_set])?,
                self.message(&[self.plan.task_set.name()])?,
            );
        }
        let mut selected = None;
        for task in self.plan.task_set.tasks() {
            self.spend(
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
                self.message(&[&identity.task])?,
                self.message(&["a task declared by the task set"])?,
            );
        };
        if identity.action == TaskTransitionAction::BudgetChange
            && task.criticality() != Criticality::Hi
        {
            return self.member(
                Some(step),
                "/transition/task",
                self.message(&[&identity.task])?,
                self.message(&[task.name(), " is not a hi task"])?,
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

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn compare(
        &self,
        step: usize,
        supplied: &TaskTransitionIdentity,
        job: &TaskProductJob,
        source_transition: Option<&ModelTransition>,
        budget_delta: Option<&Rational>,
    ) -> Check<(), R::Stop> {
        let task = self.task(job.task_index)?;
        macro_rules! field {
            ($name:literal, $field:ident, $actual:expr, $kind:ident) => {{
                self.spend(1)?;
                let actual = $actual;
                if supplied.$field != actual {
                    return self.member(
                        Some(step),
                        concat!("/transition/", $name),
                        self.shown(Diagnostic::$kind(&supplied.$field))?,
                        self.shown(Diagnostic::$kind(&actual))?,
                    );
                }
            }};
        }
        self.spend(
            supplied
                .task_set
                .len()
                .saturating_add(self.plan.task_set.name().len()),
        )?;
        field!("taskset", task_set, self.plan.task_set.name(), Text);
        self.spend(supplied.task.len().saturating_add(task.name().len()))?;
        field!("task", task, task.name(), Text);
        field!("job", job, job.occurrence, Count);
        field!("slot", slot, job.slot, Count);
        field!("generation", generation, job.generation, Count);
        if !self.admitted(funding::same_transition(
            self.resources,
            &supplied.release,
            &job.release,
        ))? {
            return self.member(
                Some(step),
                "/transition/release",
                self.shown(Diagnostic::Transition(&supplied.release))?,
                self.shown(Diagnostic::Transition(&job.release))?,
            );
        }
        self.spend(1)?;
        let same_source = match (supplied.source_transition.as_ref(), source_transition) {
            (None, None) => true,
            (Some(left), Some(right)) => {
                self.admitted(funding::same_transition(self.resources, left, right))?
            }
            _ => false,
        };
        if !same_source {
            return self.member(
                Some(step),
                "/transition/source_transition",
                self.shown(Diagnostic::OptionalTransition(&supplied.source_transition))?,
                self.shown(Diagnostic::BorrowedTransition(source_transition))?,
            );
        }
        for (member, a, b) in [
            ("/transition/demand", &supplied.demand, &job.demand),
            ("/transition/jitter", &supplied.jitter, &job.jitter),
            ("/transition/deadline", &supplied.deadline, &job.deadline),
        ] {
            self.spend(1)?;
            if !self.cmp(a, b)?.is_eq() {
                return self.member(Some(step), member, self.rational(a)?, self.rational(b)?);
            }
        }
        field!("priority", priority, task.priority(), Priority);
        self.spend(1)?;
        let same_budget = match (supplied.budget_delta.as_ref(), budget_delta) {
            (None, None) => true,
            (Some(left), Some(right)) => self.cmp(left, right)?.is_eq(),
            _ => false,
        };
        if !same_budget {
            return self.member(
                Some(step),
                "/transition/budget_delta",
                self.shown(Diagnostic::BorrowedBudget(supplied.budget_delta.as_deref()))?,
                self.shown(Diagnostic::BorrowedBudget(budget_delta))?,
            );
        }
        Ok(())
    }

    fn order(&self, a: &TaskProductJob, b: &TaskProductJob) -> Check<Ordering, R::Stop> {
        self.spend(1)?;
        let (left, right) = (self.task(a.task_index)?, self.task(b.task_index)?);
        let leading = match self.plan.policy {
            SchedulingPolicy::FixedPriority | SchedulingPolicy::Amc => {
                left.priority().cmp(&right.priority())
            }
            SchedulingPolicy::Edf => {
                self.spend(left.name().len().saturating_add(right.name().len()))?;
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
        self.spend(1)?;
        let task = self.task(job.task_index)?;
        if task.criticality() == Criticality::Hi && job.allowance_phase == AllowancePhase::Lo {
            if let Wcet::Dual { lo, .. } = task.wcet() {
                return Ok(self.cmp(&job.service, lo)?.is_ge());
            }
        }
        Ok(false)
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn scheduler(&self, frame: &Frame) -> Check<Option<Scheduled>, R::Stop> {
        self.spend(1)?;
        if let Some((index, source)) = frame.changes.first() {
            let job = frame
                .live
                .get(*index)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            let Wcet::Dual { .. } = self.task(job.task_index)?.wcet() else {
                return Ok(None);
            };
            let _ = source;
            return Ok(Some(Scheduled {
                index: *index,
                action: TaskTransitionAction::BudgetChange,
            }));
        }
        if !frame.miss {
            // Coincident misses are ordered by (task name, occurrence), the
            // same order the search uses, never by release order.
            let mut first: Option<(usize, &str, u64)> = None;
            for (index, job) in frame.live.iter().enumerate() {
                self.spend(1)?;
                if self.cmp(&frame.elapsed, &job.deadline)?.is_ge()
                    && self.cmp(&job.service, &job.demand)?.is_lt()
                {
                    let name = self.task(job.task_index)?.name();
                    if first.is_none_or(|(_, kept, occurrence)| {
                        (name, job.occurrence) < (kept, occurrence)
                    }) {
                        first = Some((index, name, job.occurrence));
                    }
                }
            }
            if let Some((index, _, _)) = first {
                return Ok(Some(Scheduled {
                    index,
                    action: TaskTransitionAction::DeadlineMiss,
                }));
            }
        }
        if let Some(index) = frame.processor {
            let job = frame
                .live
                .get(index)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            if self.cmp(&job.service, &job.demand)?.is_ge() {
                let Some(_) = job.generation.checked_add(1) else {
                    return Ok(None);
                };
                return Ok(Some(Scheduled {
                    index,
                    action: TaskTransitionAction::Complete,
                }));
            }
            if self.exhausted(job)? {
                return Ok(Some(Scheduled {
                    index,
                    action: TaskTransitionAction::Preempt,
                }));
            }
        }
        let mut best = None;
        for (index, job) in frame.live.iter().enumerate() {
            self.spend(1)?;
            if !job.ready || self.exhausted(job)? {
                continue;
            }
            if let Some(previous) = best {
                if !self.order(job, self.entry(&frame.live, previous)?)?.is_lt() {
                    continue;
                }
            }
            best = Some(index);
        }
        let Some(best) = best else {
            return Ok(None);
        };
        if let Some(current) = frame.processor {
            if current == best
                || !self
                    .order(
                        self.entry(&frame.live, best)?,
                        self.entry(&frame.live, current)?,
                    )?
                    .is_lt()
            {
                return Ok(None);
            }
            return Ok(Some(Scheduled {
                index: current,
                action: TaskTransitionAction::Preempt,
            }));
        }
        let action = if self.entry(&frame.live, best)?.service.is_zero() {
            TaskTransitionAction::Dispatch
        } else {
            TaskTransitionAction::Resume
        };
        Ok(Some(Scheduled {
            index: best,
            action,
        }))
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn scheduled_budget(
        &self,
        frame: &Frame,
        selected: &Scheduled,
    ) -> Check<Option<Rational>, R::Stop> {
        let job = self.entry(&frame.live, selected.index)?;
        if selected.action == TaskTransitionAction::BudgetChange {
            let Wcet::Dual { lo, hi } = self.task(job.task_index)?.wcet() else {
                return Err(ReplayStop::Product(TaskProductReplayRefusal::Transition));
            };
            return Ok(Some(self.sub(hi, lo)?));
        }
        Ok(None)
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn commit_scheduler(&self, frame: &mut Frame, selected: Scheduled) -> Check<(), R::Stop> {
        self.spend(1)?;
        match selected.action {
            TaskTransitionAction::BudgetChange => {
                self.entry_mut(&mut frame.live, selected.index)?
                    .allowance_phase = AllowancePhase::Hi;
                self.spend(frame.changes.len())?;
                frame.changes.remove(0);
            }
            TaskTransitionAction::DeadlineMiss => frame.miss = true,
            TaskTransitionAction::Complete => {
                self.spend(frame.live.len().saturating_mul(2))?;
                let job = frame.live.remove(selected.index);
                frame.release_keys.remove(selected.index);
                frame.processor = None;
                let generation = job
                    .generation
                    .checked_add(1)
                    .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
                let mut found = false;
                for (task, slot, counter) in &mut frame.used_slots {
                    self.spend(1)?;
                    if (*task, *slot) == (job.task_index, job.slot) {
                        *counter = generation;
                        found = true;
                        break;
                    }
                }
                if !found {
                    self.push(
                        &mut frame.used_slots,
                        (job.task_index, job.slot, generation),
                    )?;
                }
            }
            TaskTransitionAction::Preempt => frame.processor = None,
            TaskTransitionAction::Dispatch | TaskTransitionAction::Resume => {
                frame.processor = Some(selected.index)
            }
            TaskTransitionAction::Activate | TaskTransitionAction::Release => {
                return Err(ReplayStop::Product(TaskProductReplayRefusal::Transition))
            }
        }
        Ok(())
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn delay(&self, frame: &mut Frame, amount: &Rational) -> Check<bool, R::Stop> {
        self.spend(1)?;
        if !amount.is_zero() && self.scheduler(frame)?.is_some() {
            return Ok(false);
        }
        for (index, job) in frame.live.iter().enumerate() {
            self.spend(1)?;
            if !frame.miss
                && self.cmp(&job.deadline, &frame.elapsed)?.is_gt()
                && self
                    .cmp(amount, &self.sub(&job.deadline, &frame.elapsed)?)?
                    .is_gt()
            {
                return Ok(false);
            }
            let release = self.add(&job.activated_at, &job.jitter)?;
            if !job.ready
                && self.cmp(&release, &frame.elapsed)?.is_gt()
                && self
                    .cmp(amount, &self.sub(&release, &frame.elapsed)?)?
                    .is_gt()
            {
                return Ok(false);
            }
            if frame.processor == Some(index) && self.cmp(&job.service, &job.demand)?.is_lt() {
                if self
                    .cmp(amount, &self.sub(&job.demand, &job.service)?)?
                    .is_gt()
                {
                    return Ok(false);
                }
                if self.task(job.task_index)?.criticality() == Criticality::Hi
                    && job.allowance_phase == AllowancePhase::Lo
                {
                    if let Wcet::Dual { lo, .. } = self.task(job.task_index)?.wcet() {
                        if self.cmp(&job.service, lo)?.is_lt()
                            && self.cmp(amount, &self.sub(lo, &job.service)?)?.is_gt()
                        {
                            return Ok(false);
                        }
                    }
                }
            }
        }
        let Some(source) = self
            .eval(|ctx| self.source.delay(&frame.source, amount, ctx))
            .map_err(|stop| ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop)))?
        else {
            return Ok(false);
        };
        frame.source = self.retain_source(source)?;
        frame.elapsed = self.add(&frame.elapsed, amount)?;
        for (task, age) in frame.ages.iter_mut().enumerate() {
            self.spend(1)?;
            if let Some(age) = age {
                *age = self.add(age, amount)?;
                if matches!(self.task(task)?.arrival(), Arrival::Periodic { .. })
                    && self
                        .cmp(age, super::plan::spacing(self.task(task)?))?
                        .is_gt()
                {
                    return Ok(false);
                }
            }
        }
        for (index, job) in frame.live.iter_mut().enumerate() {
            self.spend(1)?;
            if frame.processor == Some(index) {
                job.service = self.boxed(self.add(&job.service, amount)?)?;
            }
            job.ready = self
                .cmp(&frame.elapsed, &self.add(&job.activated_at, &job.jitter)?)?
                .is_ge();
        }
        Ok(true)
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn sources(&self, frame: &Frame) -> Check<Vec<Candidate>, R::Stop> {
        self.spend(1)?;
        let mut candidates = Vec::new();
        if !frame.changes.is_empty() {
            return Ok(candidates);
        }
        let steps = self
            .eval(|ctx| self.source.steps(&frame.source, ctx))
            .map_err(|stop| ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop)))?;
        for (step, reached) in steps {
            self.spend(1)?;
            let reached = self.retain_source(reached)?;
            let mut changes = Vec::new();
            let mut jobs = Vec::new();
            let mut switches = false;
            for switch in &self.plan.mode_switches {
                self.spend(
                    switch
                        .operation
                        .len()
                        .saturating_add(step.operation().len())
                        .saturating_add(1),
                )?;
                switches |= switch.operation == step.operation();
            }
            if !frame.high && switches {
                let mut pending = Vec::new();
                for (index, job) in frame.live.iter().enumerate() {
                    self.spend(1)?;
                    if self.task(job.task_index)?.criticality() == Criticality::Hi {
                        self.push(&mut pending, index)?;
                    }
                }
                self.sort(&mut pending, |a, b| {
                    let left = self.entry(&frame.live, *a)?;
                    let right = self.entry(&frame.live, *b)?;
                    let tasks = self.plan.task_set.tasks();
                    let left_task = self.entry(tasks, left.task_index)?;
                    let right_task = self.entry(tasks, right.task_index)?;
                    self.spend(
                        left_task
                            .name()
                            .len()
                            .saturating_add(right_task.name().len())
                            .saturating_add(1),
                    )?;
                    let names = left_task.name().cmp(right_task.name());
                    if !names.is_eq() {
                        return Ok(names);
                    }
                    Ok(self
                        .cmp(&left.activated_at, &right.activated_at)?
                        .then_with(|| left.occurrence.cmp(&right.occurrence)))
                })?;
                for index in pending {
                    self.push(
                        &mut changes,
                        (index, self.clone_transition(step.transition())?),
                    )?;
                }
            }
            let mut activations = Vec::new();
            let mut enabled = true;
            for release in &self.plan.releases {
                self.spend(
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
                    self.spend(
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
                if let Some(age) = self.entry(&frame.ages, task_index)? {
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
                for slot in 0..self.entry(&self.plan.tasks, task_index)?.max_jobs {
                    self.spend(frame.live.len().saturating_add(1))?;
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
                    self.spend(1)?;
                    if (*owner, *occupied) == (task_index, slot) {
                        generation = *counter;
                        break;
                    }
                }
                let occurrence = *self.entry(&frame.next, task_index)?;
                occurrence.checked_add(1).ok_or(ReplayStop::Product(
                    TaskProductReplayRefusal::UnresolvedChoice,
                ))?;
                let demand = match task.wcet() {
                    Wcet::Single(value) => value,
                    Wcet::Dual { hi, .. } => hi,
                };
                let job = TaskProductJob {
                    task_index,
                    slot,
                    generation,
                    occurrence,
                    release: self.clone_transition(step.transition())?,
                    demand: self.boxed(self.copy_rational(demand)?)?,
                    jitter: self.boxed(self.copy_rational(task.jitter())?)?,
                    deadline: self.boxed(self.add(&frame.elapsed, task.deadline())?)?,
                    activated_at: self.boxed(self.copy_rational(&frame.elapsed)?)?,
                    service: self.boxed(self.zero()?)?,
                    ready: true,
                    allowance_phase: if task.criticality() == Criticality::Hi
                        && (frame.high || switches)
                    {
                        AllowancePhase::Hi
                    } else {
                        AllowancePhase::Lo
                    },
                };
                self.push(&mut activations, jobs.len())?;
                self.push(&mut jobs, job)?;
            }
            if !enabled {
                continue;
            }
            self.sort(&mut activations, |a, b| {
                let (a, b) = (
                    self.task(self.entry(&jobs, *a)?.task_index)?.name(),
                    self.task(self.entry(&jobs, *b)?.task_index)?.name(),
                );
                self.spend(a.len().saturating_add(b.len()).saturating_add(1))?;
                Ok(a.cmp(b))
            })?;
            self.push(
                &mut candidates,
                Candidate {
                    source: self.clone_transition(step.transition())?,
                    reached,
                    jobs,
                    changes,
                    high: frame.high || switches,
                    activations,
                },
            )?;
        }
        Ok(candidates)
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn commit_source(&self, frame: &mut Frame, chosen: Candidate) -> Check<(), R::Stop> {
        self.spend(1)?;
        frame.source = chosen.reached;
        // Even an activation that preserves the source spelling has crossed a
        // native source-state boundary. No cached identity crosses that commit.
        frame.discrete_key = OnceCell::new();
        frame.high = chosen.high;
        frame.changes = chosen.changes;
        for job in chosen.jobs {
            self.spend(1)?;
            *self.entry_mut(&mut frame.next, job.task_index)? =
                job.occurrence.checked_add(1).ok_or(ReplayStop::Product(
                    TaskProductReplayRefusal::UnresolvedChoice,
                ))?;
            *self.entry_mut(&mut frame.ages, job.task_index)? = Some(self.zero()?);
            self.push(&mut frame.live, job)?;
            self.push(&mut frame.release_keys, OnceCell::new())?;
        }
        Ok(())
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn emit(&self, target: &mut KeyOutput<'_>, value: &str) -> Check<(), R::Stop> {
        match target {
            KeyOutput::Text(text) => self.text(text, value),
            KeyOutput::Compare {
                expected,
                at,
                equal,
            } => {
                self.spend(1)?;
                let end = at
                    .checked_add(value.len())
                    .ok_or(ReplayStop::Resource(self.resources.size_overflow()))?;
                let recorded = expected
                    .get(*at..end)
                    .unwrap_or_else(|| expected.get(*at..).unwrap_or_default());
                // This sink emits no duplicate bytes. Use the same native
                // paired-byte comparison as transition identity admission;
                // fragment construction and retained cache bytes are funded
                // by their respective encoders, including on a mismatch.
                *equal &= self
                    .admitted(funding::compare_bytes(
                        self.resources,
                        value.as_bytes(),
                        recorded,
                    ))?
                    .is_eq();
                *at = end;
                Ok(())
            }
        }
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn source_key(&self, frame: &Frame, text: &mut KeyOutput<'_>) -> Check<(), R::Stop> {
        self.spend(1)?;
        if frame.discrete_key.get().is_none() {
            let key = {
                let mut encoder = self.encoder.borrow_mut();
                if encoder.is_none() {
                    *encoder = Some(self.resources.prepare_key(self.source.system())?);
                }
                self.resources.source_key(
                    encoder
                        .as_mut()
                        .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?,
                    frame.source.discrete(),
                )?
            };
            let _ = frame.discrete_key.set(self.hex(&key)?);
        }
        self.emit(
            text,
            frame
                .discrete_key
                .get()
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?,
        )?;
        for (place, value) in frame.source.clocks().values().iter().enumerate() {
            self.spend(1)?;
            self.emit(text, "|")?;
            let source_place = self
                .source
                .places()
                .get(place)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            let live = self
                .eval(|ctx| self.source.live(source_place, frame.source.discrete(), ctx))
                .map_err(|stop| {
                    ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop.into()))
                })?;
            if !live {
                self.emit(text, "-")?;
                continue;
            }
            let ceiling = self
                .source_ceilings
                .get(source_place.clock().index())
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            if self.cmp(value, ceiling)?.is_gt() {
                self.emit(text, ">")?;
            } else {
                self.emit(text, "=")?;
                self.emit(text, &self.rational(value)?)?;
            }
        }
        Ok(())
    }

    #[implements("FR-237-AC-16")]
    fn release_key<'f>(&self, frame: &'f Frame, index: usize) -> Check<&'f str, R::Stop> {
        self.spend(1)?;
        let cache = frame
            .release_keys
            .get(index)
            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
        if cache.get().is_none() {
            let text = self.identity_text(&self.entry(&frame.live, index)?.release)?;
            let _ = cache.set(text);
        }
        cache
            .get()
            .map(String::as_str)
            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))
    }

    #[implements("FR-237-AC-16")]
    fn number(&self, target: &mut String, value: impl TryInto<u64>) -> Check<(), R::Stop> {
        let value = value
            .try_into()
            .map_err(|_| ReplayStop::Resource(self.resources.size_overflow()))?;
        self.text(target, &self.shown(Diagnostic::Count(&value))?)
    }

    #[implements("FR-237-AC-16")]
    fn hex(&self, bytes: &[u8]) -> Check<String, R::Stop> {
        const DIGITS: &[u8; 16] = b"0123456789abcdef";
        let length = bytes
            .len()
            .checked_mul(2)
            .ok_or(ReplayStop::Resource(self.resources.size_overflow()))?;
        if !self.resources.retain(length) {
            return Err(ReplayStop::Resource(self.resources.denied()));
        }
        let mut text = String::new();
        text.try_reserve_exact(length)
            .map_err(|_| ReplayStop::Resource(self.resources.allocation()))?;
        for byte in bytes {
            // One examined input byte and two emitted ASCII bytes. No
            // intermediate shared StateKey or duplicate byte copy is needed.
            self.spend(3)?;
            text.push(char::from(*self.entry(DIGITS, usize::from(*byte >> 4))?));
            text.push(char::from(*self.entry(DIGITS, usize::from(*byte & 15))?));
        }
        Ok(text)
    }

    #[implements("FR-237-AC-16")]
    fn key_number(&self, target: &mut KeyOutput<'_>, value: u64) -> Check<(), R::Stop> {
        self.emit(target, &self.shown(Diagnostic::Count(&value))?)
    }

    #[implements("FR-237-AC-12", "FR-237-AC-16")]
    fn post_key(&self, frame: &Frame, text: &mut KeyOutput<'_>) -> Check<(), R::Stop> {
        self.source_key(frame, text)?;
        self.emit(text, "|")?;
        for (index, age) in frame.ages.iter().enumerate() {
            self.key_number(text, index as u64)?;
            self.emit(text, ":")?;
            match age {
                Some(age) => self.emit(text, &self.rational(age)?)?,
                None => self.emit(text, "-")?,
            }
            self.emit(text, ";")?;
        }
        let mut jobs = Vec::new();
        for index in 0..frame.live.len() {
            self.push(&mut jobs, index)?;
        }
        self.admitted(funding::sort(self.resources, &mut jobs, |a, b| {
            let (a, b) = (&frame.live[*a], &frame.live[*b]);
            (a.task_index, a.slot).cmp(&(b.task_index, b.slot))
        }))?;
        for index in jobs {
            let job = self.entry(&frame.live, index)?;
            self.emit(text, "|")?;
            self.key_number(text, job.task_index as u64)?;
            self.emit(text, ":")?;
            self.key_number(text, job.slot)?;
            self.emit(text, ":")?;
            for value in [
                &*job.demand,
                &*job.jitter,
                &self.sub(&job.deadline, &frame.elapsed)?,
                &*job.service,
            ] {
                self.emit(text, &self.rational(value)?)?;
                self.emit(text, ":")?;
            }
            self.emit(
                text,
                if job.allowance_phase == AllowancePhase::Hi {
                    "h:"
                } else {
                    "l:"
                },
            )?;
            self.emit(text, if job.ready { "r:" } else { "p:" })?;
            let running = frame
                .processor
                .and_then(|index| frame.live.get(index))
                .is_some_and(|running| {
                    (running.task_index, running.slot) == (job.task_index, job.slot)
                });
            self.emit(text, if running { "x:" } else { "-:" })?;
            self.emit(text, self.release_key(frame, index)?)?;
        }
        self.emit(text, if frame.high { "h" } else { "l" })?;
        for (index, source) in &frame.changes {
            let job = frame
                .live
                .get(*index)
                .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
            self.emit(text, ":")?;
            self.key_number(text, job.task_index as u64)?;
            self.emit(text, "@")?;
            self.key_number(text, job.slot)?;
            self.emit(text, "#")?;
            self.key_number(text, job.generation)?;
            self.emit(text, "@")?;
            self.key_number(text, job.occurrence)?;
            self.emit(text, ":")?;
            self.emit(text, &self.identity_text(source)?)?;
        }
        self.emit(text, if frame.miss { "!" } else { "." })?;
        Ok(())
    }

    #[implements("FR-237-AC-10", "FR-237-AC-16")]
    fn loop_key(&self, frame: &Frame) -> Check<String, R::Stop> {
        let mut output = KeyOutput::Text(String::new());
        self.source_key(frame, &mut output)?;
        let KeyOutput::Text(mut text) = output else {
            return Err(ReplayStop::Product(TaskProductReplayRefusal::Transition));
        };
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
            self.spend(1)?;
            let mut row = String::new();
            self.number(&mut row, job.task_index)?;
            for value in [
                &*job.demand,
                &*job.jitter,
                &self.sub(&job.deadline, &frame.elapsed)?,
                &*job.service,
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
            self.text(&mut row, self.release_key(frame, index)?)?;
            self.push(&mut rows, row)?;
        }
        self.sort(&mut rows, |a, b| {
            self.spend(a.len().saturating_add(b.len()).saturating_add(1))?;
            Ok(a.cmp(b))
        })?;
        for row in rows {
            self.text(&mut text, "|")?;
            self.text(&mut text, &row)?;
        }
        self.text(&mut text, if frame.miss { "!" } else { "." })?;
        Ok(text)
    }

    #[implements("FR-237-AC-10", "FR-237-AC-11", "FR-237-AC-12", "FR-237-AC-16")]
    fn run(&self, trace: &Sequence<'_>, keys: &[&StateKey]) -> Check<(), R::Stop> {
        self.spend(1)?;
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
            self.spend(1)?;
            let recorded = self.entry(&trace.steps, at)?;
            if !self.delay(&mut state, recorded.delay)? {
                return self.member(
                    Some(at),
                    "/delay",
                    self.rational(recorded.delay)?,
                    self.message(&["a delay the rebuilt product admits"])?,
                );
            }
            let consumed = match &recorded.transition {
                TaskProductTransition::TerminalStutter => {
                    let quiescent = self
                        .eval(|ctx| self.source.is_quiescent(state.source.discrete(), ctx))
                        .map_err(|stop| {
                            ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop))
                        })?;
                    let source = self
                        .eval(|ctx| self.source.steps(&state.source, ctx))
                        .map_err(|stop| {
                            ReplayStop::Product(TaskProductReplayRefusal::TimedSource(stop))
                        })?;
                    if !self.cmp(recorded.delay, &self.zero()?)?.is_gt() {
                        return self.member(
                            Some(at),
                            "/delay",
                            self.rational(recorded.delay)?,
                            self.message(&["a positive terminal-stutter delay"])?,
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
                            self.message(&["terminal-stutter"])?,
                            self.message(&["loop entry is not terminal"])?,
                        );
                    }
                    1
                }
                TaskProductTransition::Source(identity) => {
                    let mut candidates = self.sources(&state)?;
                    let mut selected = None;
                    let mut activating = None;
                    for (index, candidate) in candidates.iter().enumerate() {
                        if self.admitted(funding::same_transition(
                            self.resources,
                            &candidate.source,
                            identity,
                        ))? {
                            if candidate.activations.is_empty() {
                                selected = Some(index);
                                break;
                            }
                            activating = Some(index);
                        }
                    }
                    if let Some(index) = selected {
                        self.spend(candidates.len())?;
                        self.commit_source(&mut state, candidates.remove(index))?;
                    } else if let Some(index) = activating {
                        let candidate = self.entry(&candidates, index)?;
                        let activation = self.entry(&candidate.activations, 0)?;
                        let first = self.entry(&candidate.jobs, *activation)?;
                        return self.member(
                            Some(at),
                            "/transition/type",
                            self.message(&["transition"])?,
                            self.activation(first, true)?,
                        );
                    } else {
                        return self.member(
                            Some(at),
                            "/transition",
                            self.message(&["transition"])?,
                            self.message(&["no enabled source transition"])?,
                        );
                    }
                    1
                }
                TaskProductTransition::Task(identity)
                    if identity.action == TaskTransitionAction::Activate =>
                {
                    self.static_identity(at, identity)?;
                    let mut candidates = self.sources(&state)?;
                    let mut first = None;
                    let mut named = None;
                    let mut exact = None;
                    for (index, candidate) in candidates.iter().enumerate() {
                        for activation in &candidate.activations {
                            let activation = self.entry(&candidate.jobs, *activation)?;
                            let task = self.task(activation.task_index)?.name();
                            self.spend(
                                task.len()
                                    .saturating_add(identity.task.len())
                                    .saturating_add(1),
                            )?;
                            first.get_or_insert(index);
                            if task == identity.task {
                                named.get_or_insert(index);
                                if activation.occurrence == identity.job {
                                    exact.get_or_insert(index);
                                }
                            }
                        }
                    }
                    let Some(index) = exact.or(named).or(first) else {
                        return self.member(
                            Some(at),
                            "/transition",
                            self.message(&["activate"])?,
                            self.message(&["no enabled activation"])?,
                        );
                    };
                    let chosen = self.entry(&candidates, index)?;
                    for (offset, derived) in chosen.activations.iter().enumerate() {
                        let derived = self.entry(&chosen.jobs, *derived)?;
                        self.spend(1)?;
                        let index = at
                            .checked_add(offset)
                            .ok_or(ReplayStop::Product(TaskProductReplayRefusal::Transition))?;
                        let Some(step) = trace.steps.get(index) else {
                            return self.member(
                                Some(index),
                                "/transition",
                                self.message(&["end of trace"])?,
                                self.activation(derived, false)?,
                            );
                        };
                        let TaskProductTransition::Task(supplied) = &step.transition else {
                            return self.member(
                                Some(index),
                                "/transition",
                                self.shown(Diagnostic::Step(step.transition))?,
                                self.activation(derived, false)?,
                            );
                        };
                        if supplied.action != TaskTransitionAction::Activate {
                            return self.member(
                                Some(index),
                                "/transition",
                                self.shown(Diagnostic::Step(step.transition))?,
                                self.activation(derived, false)?,
                            );
                        }
                        if offset > 0 {
                            if !step.delay.is_zero() {
                                return self.member(
                                    Some(index),
                                    "/delay",
                                    self.rational(step.delay)?,
                                    self.message(&["0"])?,
                                );
                            }
                            self.static_identity(index, supplied)?;
                        }
                        self.compare(index, supplied, derived, Some(&chosen.source), None)?;
                    }
                    let consumed = chosen.activations.len();
                    self.spend(candidates.len())?;
                    self.commit_source(&mut state, candidates.remove(index))?;
                    consumed
                }
                TaskProductTransition::Task(supplied) => {
                    self.static_identity(at, supplied)?;
                    let Some(selected) = self.scheduler(&state)? else {
                        return self.member(
                            Some(at),
                            "/transition",
                            self.shown(Diagnostic::Action(&supplied.action))?,
                            self.message(&["no enabled step with this action"])?,
                        );
                    };
                    let budget = self.scheduled_budget(&state, &selected)?;
                    if supplied.action != selected.action {
                        return self.member(
                            Some(at),
                            "/transition",
                            self.shown(Diagnostic::Action(&supplied.action))?,
                            self.message(&["no enabled step with this action"])?,
                        );
                    }
                    let source = if selected.action == TaskTransitionAction::BudgetChange {
                        Some(&self.entry(&state.changes, 0)?.1)
                    } else {
                        None
                    };
                    self.compare(
                        at,
                        supplied,
                        self.entry(&state.live, selected.index)?,
                        source,
                        budget.as_ref(),
                    )?;
                    self.commit_scheduler(&mut state, selected)?;
                    1
                }
            };
            for offset in 0..consumed {
                self.spend(1)?;
                let index = at + offset;
                if let Some(recorded) = keys.get(index) {
                    let mut compared = KeyOutput::Compare {
                        expected: recorded.as_bytes(),
                        at: 0,
                        equal: true,
                    };
                    self.post_key(&state, &mut compared)?;
                    let KeyOutput::Compare { at, equal, .. } = compared else {
                        return Err(ReplayStop::Product(TaskProductReplayRefusal::Transition));
                    };
                    self.spend(1)?;
                    if !equal || at != recorded.as_bytes().len() {
                        let mut rendered = KeyOutput::Text(String::new());
                        self.post_key(&state, &mut rendered)?;
                        let KeyOutput::Text(actual) = rendered else {
                            return Err(ReplayStop::Product(TaskProductReplayRefusal::Transition));
                        };
                        return self.member(
                            Some(index),
                            "/post_state",
                            self.hex(recorded.as_bytes())?,
                            self.hex(actual.as_bytes())?,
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
            self.spend(start.len().saturating_add(end.len()))?;
            if start != end {
                return self.member(
                    Some(trace.steps.len().saturating_sub(1)),
                    "/post_state",
                    self.message(&["the last loop step's state"])?,
                    self.message(&["does not return to the loop entry"])?,
                );
            }
            let elapsed = self.sub(&state.elapsed, &elapsed)?;
            if !self.cmp(&elapsed, &self.zero()?)?.is_gt() {
                return self.member(
                    None,
                    "/loop",
                    self.message(&["loop elapsed ", &self.rational(&elapsed)?])?,
                    self.message(&["a positive loop elapsed time"])?,
                );
            }
        }
        Ok(())
    }
}
