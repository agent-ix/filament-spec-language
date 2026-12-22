// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-249's checked input lowering for a task-derived timed subject.

use ix_trace_rs::implements;
use std::cmp::Ordering;
use std::collections::BTreeMap;

use filament_checked::model::task::{
    Arrival, CheckedModeSwitch as ModeSwitch, CheckedRelease as Release, CheckedScheduleClaim,
    CheckedTaskSet as TaskSet, Criticality, SchedulingPolicy, Task, Wcet,
};
use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::{Rational, Stop, StorageBox};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval_kernel::try_sort_by;
use fsl_foundation::task_transition::{
    TaskProductTransition, TaskTransitionAction, TaskTransitionIdentity,
};

use super::{GuardedStep, ModelKeyError, TimedState, TimedStop, TimedSystem};
use crate::context::EvalContext;
use crate::temporal::Numbers;

/// One checked release binding retained by the task-product lowering.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductRelease<'a> {
    /// The checked `release S.t on M::o;` declaration.
    pub release: &'a Release,
    /// The checked task selected by that declaration.
    pub task: &'a Task,
    /// The canonical operation spelling used by timed source transitions.
    pub operation: String,
}

/// One checked mode-switch binding resolved to this timed subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductModeSwitch<'a> {
    /// The checked declaration.
    pub declaration: &'a ModeSwitch,
    /// The canonical operation spelling used by timed source transitions.
    pub operation: String,
}

/// One checked task lowered to a bounded family of product slots. `releases`
/// indexes [`TaskProductPlan::releases`] so multiple source operations share
/// the task's one arrival phase and slot bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductTask {
    /// The task's source-order index in its checked task set.
    pub task_index: usize,
    /// The candidate number of simultaneously live instances, `ceil(D/T)+1`.
    pub max_jobs: u64,
    /// Indices of source operations that activate this task, in declaration
    /// order.
    pub releases: Vec<usize>,
}

/// An auxiliary unit-rate clock introduced by the task-product lowering.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductClock {
    /// The exact name used to associate FR-418 constraints with this clock.
    pub name: String,
    /// The clock's role in the checked task automaton.
    pub kind: TaskProductClockKind,
    /// The task-set source-order index that owns the clock.
    pub task_index: usize,
    /// The finite task slot, for jitter, service and deadline clocks.
    pub slot: Option<u64>,
}

/// The task-product role of an auxiliary clock.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskProductClockKind {
    /// Nominal activation spacing for one task.
    Arrival,
    /// Selected release delay for one pending job slot.
    Jitter,
    /// Unit-rate execution received by one running job slot.
    Service,
    /// Time since nominal activation for one job slot.
    Deadline,
}

impl crate::simulation::SubjectTransition for TaskTransitionIdentity {
    type Fairness = filament_semantic_value::fairness::FairnessConstraint;
}

impl crate::simulation::SubjectTransition for TaskProductTransition {
    type Fairness = filament_semantic_value::fairness::FairnessConstraint;

    fn formula_lasso_trace_position(prefix: &[Self]) -> Option<u64> {
        prefix
            .iter()
            .position(|step| {
                matches!(
                    step,
                    Self::Task(identity)
                        if identity.action == TaskTransitionAction::DeadlineMiss
                )
            })
            .and_then(|position| u64::try_from(position).ok())
    }
}

/// Checked task-set inputs joined to one timed model for FR-249 lowering.
///
/// This is the typed boundary between S3's checked declarations and EN-6's
/// derived subject. Release declarations remain in source order; the plan
/// carries the selected checked policy and no caller-supplied scheduler
/// semantics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductPlan<'a> {
    /// The selected checked task set.
    pub task_set: &'a TaskSet,
    /// The exact checked claim whose identity selects the policy.
    pub claim: &'a CheckedScheduleClaim,
    /// The policy derived from the checked claim.
    pub policy: SchedulingPolicy,
    /// The model alias whose timed transitions drive this product.
    pub model: String,
    /// The selected task set's source release bindings, in source order.
    pub releases: Vec<TaskProductRelease<'a>>,
    /// Checked high-mode switches for this source model, in declaration order.
    pub mode_switches: Vec<TaskProductModeSwitch<'a>>,
    /// The finite per-task slot families used by FR-249 lowering.
    pub tasks: Vec<TaskProductTask>,
}

/// The exact job demand selected by a checked task's bounds, when the
/// fixed-work premises hold. This is a projection over the provider record.
pub(crate) fn fixed_work(task: &Task) -> Option<&Rational> {
    match (task.wcet(), task.criticality()) {
        (Wcet::Single(wcet), Criticality::Lo)
            if task.bcet() == wcet && positive(wcet) =>
        {
            Some(wcet)
        }
        (Wcet::Dual { lo, hi }, Criticality::Hi)
            if task.bcet() == lo && lo == hi && positive(lo) =>
        {
            Some(lo)
        }
        _ => None,
    }
}

/// Whether `value` is above zero: a rational's denominator is positive, so
/// its sign is its numerator's.
fn positive(value: &Rational) -> bool {
    !value.is_zero() && !value.numerator().is_negative()
}

/// A selected task claim lowered over an existing dense timed model.
///
/// The wrapper keeps the source timed subject and checked task plan together
/// so EN-6 and replay rebuild from the same model, task set and policy.
pub struct TaskProductSystem<'s, 'a> {
    source: TimedSystem<'s, 'a>,
    plan: TaskProductPlan<'a>,
    source_clock_maxima: Vec<StorageBox<Rational>>,
}

/// One live task instance in the concrete task-product state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductJob {
    /// The task's source-order index in its checked task set.
    pub task_index: usize,
    /// The bounded storage slot occupied by this instance.
    pub slot: u64,
    /// The number of times this slot was reused.
    pub generation: u64,
    /// The zero-based activation occurrence for this task.
    pub occurrence: u64,
    /// Source operation whose checked release activated this job.
    pub release: ModelTransition,
    /// The exact selected demand retained by this job.
    pub demand: StorageBox<Rational>,
    /// The selected release jitter retained by this job.
    pub jitter: StorageBox<Rational>,
    /// Absolute deadline measured from nominal activation.
    pub deadline: StorageBox<Rational>,
    /// Nominal activation time.
    pub activated_at: StorageBox<Rational>,
    /// Work already received from the processor.
    pub service: StorageBox<Rational>,
    /// Whether the job is currently available to the scheduler.
    pub ready: bool,
    /// The execution allowance available to this live job.
    pub allowance_phase: AllowancePhase,
}

/// Which execution budget a HI task job may consume.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AllowancePhase {
    /// The job may execute through `C(LO)` only.
    Lo,
    /// The high-mode switch granted the job `C(HI)`.
    Hi,
}

/// The task set's monotone criticality mode.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CriticalityMode {
    /// Initial mode.
    Lo,
    /// Entered on the checked high-mode source operation.
    Hi,
}

#[derive(Clone, Debug)]
struct PendingBudgetChange {
    task_index: usize,
    slot: u64,
    generation: u64,
    occurrence: u64,
    source_transition: ModelTransition,
}

/// A concrete source-plus-scheduler state for task-product replay.
#[derive(Clone, Debug)]
pub struct TaskProductState {
    source: TimedState,
    now: StorageBox<Rational>,
    arrivals: Vec<Option<StorageBox<Rational>>>,
    occurrences: Vec<u64>,
    generations: BTreeMap<(usize, u64), u64>,
    jobs: Vec<TaskProductJob>,
    running: Option<(usize, u64)>,
    missed: bool,
    criticality_mode: CriticalityMode,
    pending_budget_changes: Vec<PendingBudgetChange>,
}

impl TaskProductState {
    /// The underlying timed-model state.
    pub fn source(&self) -> &TimedState {
        &self.source
    }

    /// Each task's last nominal activation time, absent before its first.
    pub fn arrivals(&self) -> &[Option<StorageBox<Rational>>] {
        &self.arrivals
    }

    /// Current absolute task-product time.
    pub fn now(&self) -> &Rational {
        &self.now
    }

    /// Live task jobs in activation order.
    pub fn jobs(&self) -> &[TaskProductJob] {
        &self.jobs
    }

    /// The monotone criticality mode derived from checked source declarations.
    pub fn criticality_mode(&self) -> CriticalityMode {
        self.criticality_mode
    }

    /// The running job's task index and finite slot, if any.
    pub fn running(&self) -> Option<(usize, u64)> {
        self.running
    }

    /// Whether a live job has reached its absolute deadline with positive
    /// remaining demand.
    pub fn deadline_missed(&self) -> bool {
        self.missed
    }
}

/// A source transition synchronized with zero or more task activations.
#[derive(Clone, Debug)]
pub struct TaskProductSourceStep {
    /// The source-model transition.
    pub source: GuardedStep,
    /// The resulting concrete task-product state.
    pub state: TaskProductState,
    /// One activation identity per checked release declaration on the source
    /// operation.
    pub activations: Vec<TaskTransitionIdentity>,
    /// The step selected a concrete demand endpoint from an interval. Search
    /// may replay this path, but must retain an unresolved frontier for the
    /// unenumerated values in that interval.
    pub unresolved_demand: bool,
}

impl TaskProductSourceStep {
    /// The transition identities replay records for this synchronized move.
    /// An operation releasing several tasks has one activation identity per
    /// released task; an operation releasing none keeps its source identity.
    pub fn transitions(&self) -> Vec<TaskProductTransition> {
        if self.activations.is_empty() {
            vec![TaskProductTransition::Source(
                self.source.transition().clone(),
            )]
        } else {
            self.activations
                .iter()
                .cloned()
                .map(|identity| TaskProductTransition::Task(Box::new(identity)))
                .collect()
        }
    }
}

/// A zero-time scheduler transition in the task-product replay path.
#[derive(Clone, Debug)]
pub struct TaskProductDerivedStep {
    /// The identity and provenance of the derived action.
    pub identity: TaskTransitionIdentity,
    /// The resulting task-product state.
    pub state: TaskProductState,
}

impl TaskProductDerivedStep {
    /// The FR-364 replay transition carried by this scheduler move.
    pub fn transition(&self) -> TaskProductTransition {
        TaskProductTransition::Task(Box::new(self.identity.clone()))
    }
}

/// One exact-delay move in a task-derived trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductTraceStep {
    /// The exact time before the transition.
    pub delay: StorageBox<Rational>,
    /// The source or task transition identity.
    pub transition: TaskProductTransition,
}

/// A replayable prefix over a task-product subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductTrace {
    /// The source subject's initial-state index.
    pub initial_state: usize,
    /// The exact-delay transition prefix.
    pub steps: Vec<TaskProductTraceStep>,
    /// The start position of a finite, positive-delay divergent loop, when
    /// the witness uses one.
    pub lasso_entry: Option<usize>,
}

/// Why a task-product trace failed exact replay.
#[derive(Clone, Debug, thiserror::Error)]
pub enum TaskProductReplayRefusal {
    /// The source subject has no initial state at the recorded index.
    #[error("the task-product trace names no initial state")]
    InitialState,
    /// A recorded member differs from the one the rebuilt product derives
    /// (FSpec FR-364 "Comparison with the re-derived step").
    #[error("the task-product trace differs from the rebuilt product at {member}")]
    Member {
        /// The recorded step the pointer is relative to; `None` for a
        /// root-level pointer such as `/loop`.
        step: Option<usize>,
        /// The JSON pointer of the differing member, relative to the step.
        member: String,
        /// The supplied value.
        supplied: String,
        /// The value the rebuilt product derives.
        recomputed: String,
    },
    /// The recorded source or scheduler transition is not enabled.
    #[error("the task-product transition is not enabled at its recorded state")]
    Transition,
    /// Source expansion or delay evaluation stopped before replay completed.
    #[error("the timed source stopped while replaying the task product")]
    TimedSource(super::TimedStop),
    /// A source activation selected continuous task data outside the exact
    /// fixed-work, zero-jitter replay slice.
    #[error("the task product has an unresolved demand or jitter choice")]
    UnresolvedChoice,
}

/// Why a concrete task-product state could not be keyed for bounded search.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TaskProductStateKeyRefusal {
    /// The source model state has no canonical timed-state key.
    #[error("the timed source state has no canonical key")]
    Source(#[from] fsl_foundation::diagnostic::EncodingRefusal),
    /// A checked task transition identity has no canonical wire value.
    #[error("a checked task transition has no canonical identity")]
    TransitionIdentity,
    /// A bounded comparison or rendering stopped under the caller's bounds.
    #[error("keying the task-product state stopped")]
    Stopped(Stop),
}

impl From<Stop> for TaskProductStateKeyRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// Why a concrete task-product move could not be expanded exactly.
#[derive(Clone, Debug, thiserror::Error)]
pub enum TaskProductMoveRefusal {
    /// A non-zero jitter interval requires a selected concrete jitter value.
    #[error("the task release jitter needs an explicit concrete choice")]
    VariableJitter,
    /// Source-model step expansion stopped before returning successors.
    #[error("the timed source could not enumerate its enabled steps")]
    TimedSource(super::TimedStop),
    /// A task's unbounded activation occurrence counter overflowed.
    #[error("the task activation occurrence counter overflowed")]
    OccurrenceOverflow,
}

impl<'s, 'a> TaskProductSystem<'s, 'a> {
    /// Selects `claim_name` from the checked package and lowers its task
    /// releases over `source`'s dense timed model.
    ///
    /// # Errors
    ///
    /// [`TaskProductPlanRefusal`] when the source is not dense-time or the
    /// checked task claim and release bindings do not resolve to the source,
    /// and the stop of reading them under the bounds of `ctx`.
    #[implements("FR-249-AC-8")]
    #[implements("FR-940-AC-76")]
    pub fn new(
        source: TimedSystem<'s, 'a>,
        claim_name: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TaskProductPlanRefusal> {
        let plan = TaskProductPlan::new(&source, claim_name, ctx)?;
        let source_clock_maxima =
            source_clock_maxima(&source, ctx).map_err(TaskProductPlanRefusal::Stopped)?;
        Ok(Self {
            source: source.with_task_source_memo(),
            plan,
            source_clock_maxima,
        })
    }

    /// Lower the original task premises already selected by the shared frontend.
    ///
    /// # Errors
    /// Retains the same dense-time task plan and canonical operation refusals,
    /// and the stop of reading them under the bounds of `ctx`.
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    pub fn from_selection(
        source: TimedSystem<'s, 'a>,
        selected: super::TaskProductSelection<'a>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TaskProductPlanRefusal> {
        let (checked, claim, task_set, _) = selected;
        let plan = TaskProductPlan::from_selection(&source, checked, claim, task_set, ctx)?;
        let source_clock_maxima =
            source_clock_maxima(&source, ctx).map_err(TaskProductPlanRefusal::Stopped)?;
        Ok(Self {
            source: source.with_task_source_memo(),
            plan,
            source_clock_maxima,
        })
    }

    /// The checked source timed system.
    pub fn source(&self) -> &TimedSystem<'s, 'a> {
        &self.source
    }

    /// The checked task plan and derived scheduler policy.
    pub fn plan(&self) -> &TaskProductPlan<'a> {
        &self.plan
    }

    /// The largest constant each source clock field is compared with, in the
    /// model's clock field order.
    pub(super) fn source_clock_maxima(&self) -> &[StorageBox<Rational>] {
        &self.source_clock_maxima
    }

    /// Initial source-plus-scheduler states. Task clocks start at zero and no
    /// task job exists until a checked source release transition occurs.
    pub fn initial(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<TaskProductState>, super::TimedStop> {
        let sources = self.source.initial(ctx).map_err(super::TimedStop::from)?;
        let now = held_zero(ctx)?;
        let mut initial = Vec::with_capacity(sources.len());
        for source in sources {
            ctx.bounds().poll().map_err(super::TimedStop::from)?;
            initial.push(TaskProductState {
                source,
                now: now.clone(),
                arrivals: vec![None; self.plan.tasks.len()],
                occurrences: vec![0; self.plan.tasks.len()],
                generations: BTreeMap::new(),
                jobs: Vec::new(),
                running: None,
                missed: false,
                criticality_mode: CriticalityMode::Lo,
                pending_budget_changes: Vec::new(),
            });
        }
        Ok(initial)
    }

    /// Advances source and scheduler time together by an admissible delay.
    /// The currently running job alone receives service; every deadline and
    /// activation phase advances with the unit-rate clocks.
    ///
    /// # Errors
    ///
    /// The source's [`TimedStop`], and the stop of the bounded arithmetic
    /// under `ctx` as [`TimedStop`].
    pub fn delay(
        &self,
        state: &TaskProductState,
        delay: &Rational,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<TaskProductState>, super::TimedStop> {
        // Scheduler actions are urgent: dispatch, preemption, completion and
        // deadline-miss transitions happen at their enabling instant. Do not
        // let a concrete delay skip an enabled action and invent a miss.
        if !delay.is_zero() && !self.scheduler_steps(state, ctx)?.is_empty() {
            return Ok(None);
        }
        if self.delay_passes_boundary(state, delay, ctx)? {
            return Ok(None);
        }
        let Some(source) = self.source.delay(&state.source, delay, ctx)? else {
            return Ok(None);
        };
        let numbers = Numbers::of(ctx);
        let now = numbers.add(&state.now, delay)?;
        for (task_index, last) in state.arrivals.iter().enumerate() {
            ctx.bounds().poll().map_err(super::TimedStop::from)?;
            let Some(last) = last else {
                continue;
            };
            let task = &self.plan.task_set.tasks()[task_index];
            let Arrival::Periodic { period } = &task.arrival() else {
                continue;
            };
            let due = numbers.add(last, period)?;
            if numbers.order(&due, &now)? == Ordering::Less {
                return Ok(None);
            }
        }
        let mut reached = state.clone();
        reached.source = source;
        reached.now = held(now, ctx)?;
        for job in &mut reached.jobs {
            ctx.bounds().poll().map_err(super::TimedStop::from)?;
            if state.running == Some((job.task_index, job.slot)) {
                job.service = held(numbers.add(&job.service, delay)?, ctx)?;
            }
            let ready_at = numbers.add(&job.activated_at, &job.jitter)?;
            job.ready = numbers.order(&reached.now, &ready_at)? != Ordering::Less;
        }
        Ok(Some(reached))
    }

    /// Whether `delay` passes the earliest instant at which a scheduler
    /// action becomes enabled: a deadline, a release after jitter, a
    /// completion or the end of a `lo` allowance.
    fn delay_passes_boundary(
        &self,
        state: &TaskProductState,
        delay: &Rational,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, Stop> {
        let numbers = Numbers::of(ctx);
        let mut earliest: Option<Rational> = None;
        let mut offer = |boundary: Rational| -> Result<(), Stop> {
            let earlier = match &earliest {
                Some(held) => numbers.order(&boundary, held)? == Ordering::Less,
                None => true,
            };
            if earlier {
                earliest = Some(boundary);
            }
            Ok(())
        };
        for job in &state.jobs {
            ctx.bounds().poll()?;
            // Once the first miss is latched, deadline transitions are
            // disabled for the rest of this counterexample continuation.
            // Later deadlines therefore do not split or forbid its delays.
            if !state.missed && numbers.order(&job.deadline, &state.now)? == Ordering::Greater {
                offer(numbers.sub(&job.deadline, &state.now)?)?;
            }
            let ready_at = numbers.add(&job.activated_at, &job.jitter)?;
            if !job.ready && numbers.order(&ready_at, &state.now)? == Ordering::Greater {
                offer(numbers.sub(&ready_at, &state.now)?)?;
            }
            if state.running == Some((job.task_index, job.slot))
                && numbers.order(&job.service, &job.demand)? == Ordering::Less
            {
                offer(numbers.sub(&job.demand, &job.service)?)?;
                let task = &self.plan.task_set.tasks()[job.task_index];
                if task.criticality() == Criticality::Hi
                    && job.allowance_phase == AllowancePhase::Lo
                {
                    if let Wcet::Dual { lo, .. } = &task.wcet() {
                        if numbers.order(&job.service, lo)? == Ordering::Less {
                            offer(numbers.sub(lo, &job.service)?)?;
                        }
                    }
                }
            }
        }
        match &earliest {
            Some(boundary) => Ok(numbers.order(delay, boundary)? == Ordering::Greater),
            None => Ok(false),
        }
    }

    /// Exact positive delay boundaries at which a source transition, task
    /// arrival, job completion or deadline can change the product's enabled
    /// moves. A symbolic EN-6 provider uses these as its concrete replay
    /// refinement points while maintaining zones over the corresponding
    /// clocks.
    ///
    /// # Errors
    ///
    /// The source's [`TimedStop`], and the stop of the bounded arithmetic
    /// under `ctx` as [`TimedStop`].
    pub fn next_event_delays(
        &self,
        state: &TaskProductState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Rational>, super::TimedStop> {
        let admissible = self.source.admissible_delays(&state.source, ctx)?;
        let windows = self.source.scheduled_windows(&state.source, ctx)?;
        let numbers = Numbers::of(ctx);
        let mut delays: Vec<Rational> = Vec::new();
        let mut offer = |delay: Rational| -> Result<(), Stop> {
            ctx.bounds().poll()?;
            if !delay.is_zero() && !delay.numerator().is_negative() {
                for held in &delays {
                    ctx.bounds().poll()?;
                    if numbers.order(held, &delay)? == Ordering::Equal {
                        return Ok(());
                    }
                }
                delays.push(delay);
            }
            Ok(())
        };
        if let Some((bound, _)) = admissible.upper() {
            offer(numbers.copy(bound)?)?;
        }
        for window in windows {
            ctx.bounds().poll().map_err(super::TimedStop::from)?;
            for interval in window.intervals {
                ctx.bounds().poll().map_err(super::TimedStop::from)?;
                let (lower, _) = interval.lower();
                offer(numbers.copy(lower)?)?;
                if let Some((upper, _)) = interval.upper() {
                    offer(numbers.copy(upper)?)?;
                }
            }
        }
        for (task_index, last) in state.arrivals.iter().enumerate() {
            ctx.bounds().poll().map_err(super::TimedStop::from)?;
            let Some(last) = last else {
                continue;
            };
            let task = &self.plan.task_set.tasks()[task_index];
            let interarrival = match &task.arrival() {
                Arrival::Periodic { period } => period,
                Arrival::Sporadic { min_interarrival } => min_interarrival,
            };
            offer(numbers.sub(&numbers.add(last, interarrival)?, &state.now)?)?;
        }
        for job in &state.jobs {
            ctx.bounds().poll().map_err(super::TimedStop::from)?;
            if !state.missed {
                offer(numbers.sub(&job.deadline, &state.now)?)?;
            }
            if state.running == Some((job.task_index, job.slot)) {
                offer(numbers.sub(&job.demand, &job.service)?)?;
                let task = &self.plan.task_set.tasks()[job.task_index];
                if task.criticality() == Criticality::Hi
                    && job.allowance_phase == AllowancePhase::Lo
                {
                    if let Wcet::Dual { lo, .. } = &task.wcet() {
                        if numbers.order(&job.service, lo)? == Ordering::Less {
                            offer(numbers.sub(lo, &job.service)?)?;
                        }
                    }
                }
            }
            let ready_at = numbers.add(&job.activated_at, &job.jitter)?;
            offer(numbers.sub(&ready_at, &state.now)?)?;
        }
        try_sort_by(&mut delays, |left, right| {
            ctx.bounds().poll()?;
            numbers.order(left, right)
        })?;
        Ok(delays)
    }

    /// A finite observational key for concrete task-product search. Source
    /// clocks retain their exact rational values through the largest checked
    /// unary guard or invariant bound; values above that bound cannot change
    /// source enabledness or delay admissibility and share an overflow class.
    /// Absolute task time, job occurrence and slot generation are quotiented
    /// out; relative task phases, live slots, selected work and scheduler
    /// control remain in the key. Replay traces retain their exact states.
    ///
    /// # Errors
    ///
    /// [`TaskProductStateKeyRefusal`] for a source state or transition with
    /// no canonical identity, and the stop of a bounded comparison or
    /// rendering under `ctx`.
    pub fn state_key(
        &self,
        state: &TaskProductState,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, TaskProductStateKeyRefusal> {
        let numbers = Numbers::of(ctx);
        let (_, source_key) = self.source.system().state_key(
            state.source.discrete(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )?;
        let mut key = source_key.hex();
        self.push_source_clocks(&mut key, state, &numbers, ctx)?;
        // The vector reflects source-transition ordering; that order does
        // not change future scheduling, so key live jobs by their stable
        // task slot to merge equivalent release interleavings.
        let mut jobs: Vec<_> = state.jobs.iter().collect();
        try_sort_by(&mut jobs, |left, right| {
            ctx.bounds().poll()?;
            Ok((left.task_index, left.slot).cmp(&(right.task_index, right.slot)))
        })
        .map_err(TaskProductStateKeyRefusal::Stopped)?;
        let rational_text = |value: &Rational| -> Result<String, Stop> {
            let mut text = String::new();
            push_rational_key(&mut text, value, &numbers)?;
            Ok(text)
        };
        let mut arrivals = Vec::with_capacity(state.arrivals.len());
        for arrival in &state.arrivals {
            ctx.bounds().poll().map_err(TaskProductStateKeyRefusal::Stopped)?;
            arrivals.push(match arrival {
                Some(last) => Some(rational_text(&numbers.sub(&state.now, last)?)?),
                None => None,
            });
        }
        let mut keyed_jobs = Vec::with_capacity(jobs.len());
        for job in &jobs {
            ctx.bounds().poll().map_err(TaskProductStateKeyRefusal::Stopped)?;
            keyed_jobs.push(super::task_key::TaskKeyJob {
                task: job.task_index,
                rank: None,
                slot: job.slot,
                concrete: vec![
                    rational_text(&job.demand)?,
                    rational_text(&job.jitter)?,
                    rational_text(&numbers.sub(&job.deadline, &state.now)?)?,
                    rational_text(&job.service)?,
                ],
                high_allowance: job.allowance_phase == AllowancePhase::Hi,
                ready: job.ready,
                running: state.running == Some((job.task_index, job.slot)),
                started: None,
                release: &job.release,
            });
        }
        // One writer shared with FR-418's symbolic node key.
        let control = super::task_key::TaskKeyControl {
            arrivals,
            jobs: keyed_jobs,
            queue: None,
            high_mode: state.criticality_mode == CriticalityMode::Hi,
            pending: state
                .pending_budget_changes
                .iter()
                .map(|pending| super::task_key::TaskKeyPending {
                    task: pending.task_index,
                    index: pending.slot,
                    generation_occurrence: Some((pending.generation, pending.occurrence)),
                    source_transition: &pending.source_transition,
                })
                .collect(),
            missed: state.missed,
        };
        super::task_key::write_task_control(&mut key, &control)
            .map_err(|_| TaskProductStateKeyRefusal::TransitionIdentity)?;
        Ok(key.into_bytes())
    }

    /// Each source clock's key part: `-` for a dead clock, `>` above the
    /// field's largest compared constant, else `=` and its exact value.
    fn push_source_clocks(
        &self,
        key: &mut String,
        state: &TaskProductState,
        numbers: &Numbers<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), TaskProductStateKeyRefusal> {
        for (place, value) in self
            .source
            .places()
            .iter()
            .zip(state.source.clocks().values())
        {
            ctx.bounds().poll().map_err(TaskProductStateKeyRefusal::Stopped)?;
            key.push('|');
            let live = self
                .source
                .live(place, state.source.discrete(), ctx)
                .map_err(|stop| match stop.into_kernel_stop() {
                    Ok(stop) => TaskProductStateKeyRefusal::Stopped(stop),
                    Err(_) => TaskProductStateKeyRefusal::Source(
                        fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(
                            "timed source clock place".to_owned(),
                        ),
                    ),
                })?;
            if !live {
                key.push('-');
                continue;
            }
            let Some(maximum) = self.source_clock_maxima.get(place.clock().index()) else {
                return Err(TaskProductStateKeyRefusal::TransitionIdentity);
            };
            if numbers.order(value, maximum)? == Ordering::Greater {
                // No source guard or invariant distinguishes clock values
                // beyond the largest checked constant for this field.
                key.push('>');
            } else {
                key.push('=');
                push_rational_key(key, value, numbers)?;
            }
        }
        Ok(())
    }

    /// The task-product lasso equivalence used by FR-364 replay. It keeps
    /// source control and refined clock regions, arrival phases, and the
    /// multiset of live job semantics, while alpha-renaming live slots,
    /// generations and occurrences. Each job remains a separate row, so
    /// equal jobs are never merged.
    ///
    /// # Errors
    ///
    /// As [`Self::state_key`].
    pub fn lasso_state_key(
        &self,
        state: &TaskProductState,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, TaskProductStateKeyRefusal> {
        let numbers = Numbers::of(ctx);
        let (_, source_key) = self.source.system().state_key(
            state.source.discrete(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )?;
        let mut key = source_key.hex();
        self.push_source_clocks(&mut key, state, &numbers, ctx)?;
        key.push('|');
        key.push(match state.criticality_mode {
            CriticalityMode::Lo => 'l',
            CriticalityMode::Hi => 'h',
        });
        for pending in &state.pending_budget_changes {
            ctx.bounds().poll().map_err(TaskProductStateKeyRefusal::Stopped)?;
            key.push(':');
            key.push_str(&pending.task_index.to_string());
            key.push('@');
            key.push_str(&pending.slot.to_string());
            key.push('#');
            key.push_str(&pending.generation.to_string());
            key.push('@');
            key.push_str(&pending.occurrence.to_string());
            let identity = crate::simulation::model::canonical_json(&pending.source_transition)
                .ok_or(TaskProductStateKeyRefusal::TransitionIdentity)?;
            key.push(':');
            key.push_str(
                &serde_json::to_string(&identity)
                    .map_err(|_| TaskProductStateKeyRefusal::TransitionIdentity)?,
            );
        }
        for (task_index, arrival) in state.arrivals.iter().enumerate() {
            ctx.bounds().poll().map_err(TaskProductStateKeyRefusal::Stopped)?;
            key.push_str(&task_index.to_string());
            key.push(':');
            match arrival {
                Some(last) => {
                    push_rational_key(&mut key, &numbers.sub(&state.now, last)?, &numbers)?;
                }
                None => key.push('-'),
            }
            key.push(';');
        }
        let mut jobs = Vec::with_capacity(state.jobs.len());
        for job in &state.jobs {
            ctx.bounds().poll().map_err(TaskProductStateKeyRefusal::Stopped)?;
            let task = self
                .plan
                .task_set
                .tasks()
                .get(job.task_index)
                .ok_or(TaskProductStateKeyRefusal::TransitionIdentity)?;
            let release = crate::simulation::model::canonical_json(&job.release)
                .ok_or(TaskProductStateKeyRefusal::TransitionIdentity)?;
            let mut row = job.task_index.to_string();
            for value in [
                &*job.demand,
                &*job.jitter,
                &numbers.sub(&job.deadline, &state.now)?,
                &*job.service,
            ] {
                ctx.bounds().poll().map_err(TaskProductStateKeyRefusal::Stopped)?;
                row.push(':');
                row.push_str(&rational_display(value, &numbers)?);
            }
            row.push_str(&format!(
                ":{}:{}:{}:{}:{}",
                task.priority()
                    .map_or_else(|| "-".to_owned(), |value| value.to_string()),
                match job.allowance_phase {
                    AllowancePhase::Lo => "lo",
                    AllowancePhase::Hi => "hi",
                },
                if job.ready { 'r' } else { 'p' },
                if state.running == Some((job.task_index, job.slot)) {
                    'x'
                } else {
                    '-'
                },
                serde_json::to_string(&release)
                    .map_err(|_| TaskProductStateKeyRefusal::TransitionIdentity)?
            ));
            jobs.push(row);
        }
        try_sort_by(&mut jobs, |left, right| {
            ctx.bounds().poll()?;
            Ok(left.cmp(right))
        })
        .map_err(TaskProductStateKeyRefusal::Stopped)?;
        for job in jobs {
            ctx.bounds().poll().map_err(TaskProductStateKeyRefusal::Stopped)?;
            key.push('|');
            key.push_str(&job);
        }
        key.push(if state.missed { '!' } else { '.' });
        Ok(key.into_bytes())
    }

    /// Every enabled source transition, synchronized with the checked task
    /// activations attached to its operation. Exact fixed work and zero
    /// jitter are handled directly; interval choices are returned as typed
    /// refusals for the bounded task-search path.
    ///
    /// # Errors
    ///
    /// [`TaskProductMoveRefusal`]; the stop of the bounded arithmetic under
    /// `ctx` is the source's [`TimedStop`].
    pub fn source_steps(
        &self,
        state: &TaskProductState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<TaskProductSourceStep>, TaskProductMoveRefusal> {
        if !state.pending_budget_changes.is_empty() {
            return Ok(Vec::new());
        }
        let steps = self
            .source
            .steps(&state.source, ctx)
            .map_err(TaskProductMoveRefusal::TimedSource)?;
        let stopped = |stop: Stop| TaskProductMoveRefusal::TimedSource(TimedStop::from(stop));
        let numbers = Numbers::of(ctx);
        let mut found = Vec::new();
        for (source, reached) in steps {
            ctx.bounds()
                .poll()
                .map_err(|stop| TaskProductMoveRefusal::TimedSource(TimedStop::from(stop)))?;
            let mut next = state.clone();
            next.source = reached;
            let enters_hi = state.criticality_mode == CriticalityMode::Lo
                && self.plan.switches_mode_on(source.operation());
            if enters_hi {
                next.criticality_mode = CriticalityMode::Hi;
                let mut preexisting = Vec::new();
                for job in &state.jobs {
                    ctx.bounds().poll().map_err(stopped)?;
                    if self.plan.task_set.tasks()[job.task_index].criticality() == Criticality::Hi {
                        preexisting.push(job);
                    }
                }
                try_sort_by(&mut preexisting, |left, right| {
                    ctx.bounds().poll()?;
                    let by_name = self.plan.task_set.tasks()[left.task_index]
                        .name()
                        .cmp(self.plan.task_set.tasks()[right.task_index].name());
                    if by_name.is_ne() {
                        return Ok(by_name);
                    }
                    let by_activation = numbers.order(&left.activated_at, &right.activated_at)?;
                    Ok(by_activation.then_with(|| left.occurrence.cmp(&right.occurrence)))
                })
                .map_err(stopped)?;
                next.pending_budget_changes.reserve(preexisting.len());
                for job in preexisting {
                    ctx.bounds().poll().map_err(stopped)?;
                    next.pending_budget_changes.push(PendingBudgetChange {
                        task_index: job.task_index,
                        slot: job.slot,
                        generation: job.generation,
                        occurrence: job.occurrence,
                        source_transition: source.transition().clone(),
                    });
                }
            }
            let mut activations = Vec::new();
            let mut enabled = true;
            let mut unresolved_demand = false;
            for release in self.plan.releases_for_operation(source.operation()) {
                ctx.bounds().poll().map_err(stopped)?;
                let mut bound = None;
                for candidate in &self.plan.tasks {
                    ctx.bounds().poll().map_err(stopped)?;
                    if self.plan.task_set.tasks()[candidate.task_index].name()
                        == release.task.name()
                    {
                        bound = Some(candidate);
                        break;
                    }
                }
                let Some(bound) = bound else {
                    continue;
                };
                let task = &self.plan.task_set.tasks()[bound.task_index];
                let interarrival = match &task.arrival() {
                    Arrival::Periodic { period } => period,
                    Arrival::Sporadic { min_interarrival } => min_interarrival,
                };
                if let Some(last) = state
                    .arrivals
                    .get(bound.task_index)
                    .and_then(Option::as_ref)
                {
                    let elapsed = numbers.sub(&state.now, last).map_err(stopped)?;
                    let spacing = numbers.order(&elapsed, interarrival).map_err(stopped)?;
                    let spacing_holds = match &task.arrival() {
                        Arrival::Periodic { .. } => spacing == Ordering::Equal,
                        Arrival::Sporadic { .. } => spacing != Ordering::Less,
                    };
                    if !spacing_holds {
                        enabled = false;
                        break;
                    }
                }
                let demand = match fixed_work(task) {
                    Some(work) => work,
                    None => {
                        // The upper endpoint is one concrete admitted demand
                        // choice. EN-6 explores it as a replayable path and
                        // separately marks the remaining interval unresolved;
                        // it cannot use this endpoint to prove closure.
                        unresolved_demand = true;
                        match &task.wcet() {
                            Wcet::Single(work) => work,
                            Wcet::Dual { hi, .. } => hi,
                        }
                    }
                };
                let demand = held(numbers.copy(demand).map_err(stopped)?, ctx).map_err(stopped)?;
                if !task.jitter().is_zero() {
                    return Err(TaskProductMoveRefusal::VariableJitter);
                }
                let mut slot = None;
                for candidate in 0..bound.max_jobs {
                    ctx.bounds().poll().map_err(stopped)?;
                    let mut occupied = false;
                    for job in &state.jobs {
                        ctx.bounds().poll().map_err(stopped)?;
                        occupied |= job.task_index == bound.task_index && job.slot == candidate;
                    }
                    if !occupied {
                        slot = Some(candidate);
                        break;
                    }
                }
                let Some(slot) = slot else {
                    enabled = false;
                    break;
                };
                let generation = state
                    .generations
                    .get(&(bound.task_index, slot))
                    .copied()
                    .unwrap_or(0);
                let occurrence = state.occurrences[bound.task_index];
                let deadline = numbers.add(&state.now, task.deadline()).map_err(stopped)?;
                let deadline = held(deadline, ctx).map_err(stopped)?;
                let jitter = held(numbers.copy(task.jitter()).map_err(stopped)?, ctx)
                    .map_err(stopped)?;
                let identity = TaskTransitionIdentity {
                    action: TaskTransitionAction::Activate,
                    task_set: self.plan.task_set.name().to_owned(),
                    task: task.name().to_owned(),
                    job: occurrence,
                    slot,
                    generation,
                    release: source.transition().clone(),
                    source_transition: Some(source.transition().clone()),
                    demand: demand.clone(),
                    jitter: jitter.clone(),
                    deadline: deadline.clone(),
                    priority: task.priority(),
                    budget_delta: None,
                };
                next.arrivals[bound.task_index] = Some(state.now.clone());
                next.occurrences[bound.task_index] = occurrence
                    .checked_add(1)
                    .ok_or(TaskProductMoveRefusal::OccurrenceOverflow)?;
                next.generations
                    .insert((bound.task_index, slot), generation);
                next.jobs.push(TaskProductJob {
                    task_index: bound.task_index,
                    slot,
                    generation,
                    occurrence,
                    demand,
                    jitter,
                    deadline,
                    activated_at: state.now.clone(),
                    release: source.transition().clone(),
                    service: held(numbers.zero().map_err(stopped)?, ctx).map_err(stopped)?,
                    ready: true,
                    allowance_phase: if task.criticality() == Criticality::Hi
                        && next.criticality_mode == CriticalityMode::Hi
                    {
                        AllowancePhase::Hi
                    } else {
                        AllowancePhase::Lo
                    },
                });
                activations.push(identity);
            }
            if enabled {
                // One source move can release several tasks. The wire trace
                // represents that atomic move as activation steps ordered by
                // task name, regardless of declaration order.
                try_sort_by(&mut activations, |left, right| {
                    ctx.bounds().poll()?;
                    Ok(left.task.cmp(&right.task))
                })
                .map_err(stopped)?;
                found.push(TaskProductSourceStep {
                    source,
                    state: next,
                    activations,
                    unresolved_demand,
                });
            }
        }
        Ok(found)
    }

    /// Whether a currently enabled source release is blocked only because
    /// its task has occupied every finite candidate slot. Such a boundary is
    /// search-frontier evidence; it cannot be used to close a task lasso.
    ///
    /// # Errors
    ///
    /// The source's [`TimedStop`], and the stop of a bounded comparison
    /// under `ctx` as [`TimedStop`].
    pub fn queue_cap_blocked(
        &self,
        state: &TaskProductState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        if !state.pending_budget_changes.is_empty() {
            return Ok(false);
        }
        let steps = self.source.steps(&state.source, ctx)?;
        let numbers = Numbers::of(ctx);
        for (source, _) in steps {
            ctx.bounds().poll().map_err(TimedStop::from)?;
            for release in self.plan.releases_for_operation(source.operation()) {
                ctx.bounds().poll().map_err(TimedStop::from)?;
                let mut bound = None;
                for candidate in &self.plan.tasks {
                    ctx.bounds().poll().map_err(TimedStop::from)?;
                    if self.plan.task_set.tasks()[candidate.task_index].name()
                        == release.task.name()
                    {
                        bound = Some(candidate);
                        break;
                    }
                }
                let Some(bound) = bound else {
                    continue;
                };
                let task = &self.plan.task_set.tasks()[bound.task_index];
                if let Some(last) = state
                    .arrivals
                    .get(bound.task_index)
                    .and_then(Option::as_ref)
                {
                    let interarrival = match &task.arrival() {
                        Arrival::Periodic { period } => period,
                        Arrival::Sporadic { min_interarrival } => min_interarrival,
                    };
                    let elapsed = numbers.sub(&state.now, last)?;
                    if numbers.order(&elapsed, interarrival)? == Ordering::Less {
                        continue;
                    }
                }
                let mut live_jobs = 0_u64;
                for job in &state.jobs {
                    ctx.bounds().poll().map_err(TimedStop::from)?;
                    if job.task_index == bound.task_index {
                        live_jobs = live_jobs.saturating_add(1);
                    }
                }
                if live_jobs >= bound.max_jobs {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Enabled zero-time scheduler actions: completion, deadline miss,
    /// preemption, dispatch and resumption in policy order.
    ///
    /// # Errors
    ///
    /// The stop of a bounded comparison or subtraction under `ctx`.
    pub fn scheduler_steps(
        &self,
        state: &TaskProductState,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<TaskProductDerivedStep>, Stop> {
        let numbers = Numbers::of(ctx);
        let below = |left: &Rational, right: &Rational| -> Result<bool, Stop> {
            Ok(numbers.order(left, right)? == Ordering::Less)
        };
        if let Some(pending) = state.pending_budget_changes.first() {
            let mut found = None;
            for (index, job) in state.jobs.iter().enumerate() {
                ctx.bounds().poll()?;
                if job.task_index == pending.task_index
                    && job.slot == pending.slot
                    && job.generation == pending.generation
                    && job.occurrence == pending.occurrence
                {
                    found = Some(index);
                    break;
                }
            }
            let Some(index) = found else {
                return Ok(Vec::new());
            };
            let job = &state.jobs[index];
            let delta = match &self.plan.task_set.tasks()[job.task_index].wcet() {
                Wcet::Dual { lo, hi } => held(numbers.sub(hi, lo)?, ctx)?,
                Wcet::Single(_) => return Ok(Vec::new()),
            };
            let mut reached = state.clone();
            reached.jobs[index].allowance_phase = AllowancePhase::Hi;
            reached.pending_budget_changes.remove(0);
            let mut identity = self.identity(job, TaskTransitionAction::BudgetChange);
            identity.source_transition = Some(pending.source_transition.clone());
            identity.budget_delta = Some(delta);
            return Ok(vec![TaskProductDerivedStep {
                identity,
                state: reached,
            }]);
        }
        if !state.missed {
            // Coincident misses are ordered by (task name, occurrence), never
            // by the order the jobs were released.
            let mut first: Option<&TaskProductJob> = None;
            for job in &state.jobs {
                ctx.bounds().poll()?;
                if below(&state.now, &job.deadline)? || !below(&job.service, &job.demand)? {
                    continue;
                }
                let rank = |job: &TaskProductJob| {
                    (
                        self.plan.task_set.tasks()[job.task_index].name(),
                        job.occurrence,
                    )
                };
                if first.is_none_or(|held| rank(job) < rank(held)) {
                    first = Some(job);
                }
            }
            if let Some(job) = first {
                let mut reached = state.clone();
                reached.missed = true;
                return Ok(vec![TaskProductDerivedStep {
                    identity: self.identity(job, TaskTransitionAction::DeadlineMiss),
                    state: reached,
                }]);
            }
        }
        if let Some((task_index, slot)) = state.running {
            let mut found = None;
            for (index, job) in state.jobs.iter().enumerate() {
                ctx.bounds().poll()?;
                if job.task_index == task_index && job.slot == slot {
                    found = Some(index);
                    break;
                }
            }
            if let Some(index) = found {
                let job = &state.jobs[index];
                if !below(&job.service, &job.demand)? {
                    let mut reached = state.clone();
                    reached.jobs.remove(index);
                    reached.running = None;
                    let Some(generation) = job.generation.checked_add(1) else {
                        return Ok(Vec::new());
                    };
                    reached.generations.insert((task_index, slot), generation);
                    return Ok(vec![TaskProductDerivedStep {
                        identity: self.identity(job, TaskTransitionAction::Complete),
                        state: reached,
                    }]);
                }
            }
        }
        if let Some((task_index, slot)) = state.running {
            let mut found = None;
            for (index, job) in state.jobs.iter().enumerate() {
                ctx.bounds().poll()?;
                if job.task_index == task_index && job.slot == slot {
                    found = Some(index);
                    break;
                }
            }
            let Some(index) = found else {
                return Ok(Vec::new());
            };
            let job = &state.jobs[index];
            let task = &self.plan.task_set.tasks()[task_index];
            let lo_spent = match &task.wcet() {
                Wcet::Dual { lo, .. } => !below(&job.service, lo)?,
                Wcet::Single(_) => false,
            };
            if task.criticality() == Criticality::Hi
                && job.allowance_phase == AllowancePhase::Lo
                && lo_spent
            {
                let mut reached = state.clone();
                reached.running = None;
                return Ok(vec![TaskProductDerivedStep {
                    identity: self.identity(job, TaskTransitionAction::Preempt),
                    state: reached,
                }]);
            }
        }
        let mut best: Option<&TaskProductJob> = None;
        for job in &state.jobs {
            ctx.bounds().poll()?;
            if !job.ready {
                continue;
            }
            let task = &self.plan.task_set.tasks()[job.task_index];
            let lo_spent = match &task.wcet() {
                Wcet::Dual { lo, .. } => !below(&job.service, lo)?,
                Wcet::Single(_) => false,
            };
            let eligible = task.criticality() != Criticality::Hi
                || job.allowance_phase == AllowancePhase::Hi
                || !lo_spent;
            if !eligible {
                continue;
            }
            let earlier = match best {
                Some(held) => {
                    ctx.bounds().poll()?;
                    self.job_order(job, held, &numbers)?.is_lt()
                }
                None => true,
            };
            if earlier {
                best = Some(job);
            }
        }
        let Some(best) = best else {
            return Ok(Vec::new());
        };
        if let Some(running) = state.running {
            if running == (best.task_index, best.slot) {
                return Ok(Vec::new());
            }
            let mut current = None;
            for job in &state.jobs {
                ctx.bounds().poll()?;
                if job.task_index == running.0 && job.slot == running.1 {
                    current = Some(job);
                    break;
                }
            }
            let Some(current) = current else {
                return Ok(Vec::new());
            };
            if self.job_order(best, current, &numbers)?.is_lt() {
                let mut reached = state.clone();
                reached.running = None;
                return Ok(vec![TaskProductDerivedStep {
                    identity: self.identity(current, TaskTransitionAction::Preempt),
                    state: reached,
                }]);
            }
            return Ok(Vec::new());
        }
        let action = if best.service.is_zero() {
            TaskTransitionAction::Dispatch
        } else {
            TaskTransitionAction::Resume
        };
        let mut reached = state.clone();
        reached.running = Some((best.task_index, best.slot));
        Ok(vec![TaskProductDerivedStep {
            identity: self.identity(best, action),
            state: reached,
        }])
    }

    /// Replays a source-plus-scheduler prefix from the rebuilt initial state.
    /// This is the concrete FR-237 seam for fixed-work, zero-jitter task
    /// products; every delay, source transition and derived action is
    /// re-evaluated against the checked model and task declarations.
    ///
    /// # Errors
    ///
    /// As [`Self::replay_trace_observed`].
    pub fn replay_trace(
        &self,
        trace: &TaskProductTrace,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TaskProductState, TaskProductReplayRefusal> {
        self.replay_trace_states(trace, ctx)?
            .pop()
            .ok_or(TaskProductReplayRefusal::InitialState)
    }

    /// Replays a source-plus-scheduler prefix and returns every state from
    /// its selected initial state through its last transition.
    ///
    /// # Errors
    ///
    /// As [`Self::replay_trace_observed`].
    pub fn replay_trace_states(
        &self,
        trace: &TaskProductTrace,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<TaskProductState>, TaskProductReplayRefusal> {
        self.replay_trace_observed(trace, ctx, |_, _| Ok(()))
    }

    /// Replays a prefix like [`Self::replay_trace_states`], calling `observe`
    /// with each recorded step's index and its post-state before the next
    /// step is derived, so a caller's post-state comparison refuses at the
    /// first failing step in step order (FSpec FR-364 "Comparison with the
    /// re-derived step").
    ///
    /// # Errors
    ///
    /// [`TaskProductReplayRefusal`] at the first step whose delay, derived
    /// identity or observed post-state differs from the rebuilt product's;
    /// a stop under `ctx` is [`TaskProductReplayRefusal::TimedSource`].
    pub fn replay_trace_observed(
        &self,
        trace: &TaskProductTrace,
        ctx: &mut EvalContext<'_>,
        mut observe: impl FnMut(usize, &TaskProductState) -> Result<(), TaskProductReplayRefusal>,
    ) -> Result<Vec<TaskProductState>, TaskProductReplayRefusal> {
        let stopped = |stop: Stop| TaskProductReplayRefusal::TimedSource(TimedStop::from(stop));
        let moved = |refusal: TaskProductMoveRefusal| match refusal {
            TaskProductMoveRefusal::TimedSource(stop) => {
                TaskProductReplayRefusal::TimedSource(stop)
            }
            TaskProductMoveRefusal::VariableJitter | TaskProductMoveRefusal::OccurrenceOverflow => {
                TaskProductReplayRefusal::UnresolvedChoice
            }
        };
        let keyed = |refusal: TaskProductStateKeyRefusal| match refusal {
            TaskProductStateKeyRefusal::Stopped(stop) => stopped(stop),
            TaskProductStateKeyRefusal::Source(_)
            | TaskProductStateKeyRefusal::TransitionIdentity => {
                TaskProductReplayRefusal::Transition
            }
        };
        let mut state = self
            .initial(ctx)
            .map_err(TaskProductReplayRefusal::TimedSource)?
            .into_iter()
            .nth(trace.initial_state)
            .ok_or(TaskProductReplayRefusal::InitialState)?;
        let mut positions = vec![state.clone()];
        let mut step_index = 0;
        while step_index < trace.steps.len() {
            ctx.bounds().poll().map_err(stopped)?;
            let recorded = &trace.steps[step_index];
            let delayed = self
                .delay(&state, &recorded.delay, ctx)
                .map_err(TaskProductReplayRefusal::TimedSource)?;
            let Some(delayed) = delayed else {
                return Err(member_refusal(
                    step_index,
                    "/delay",
                    rational_display(&recorded.delay, &Numbers::of(ctx)).map_err(stopped)?,
                    "a delay the rebuilt product admits",
                ));
            };
            state = delayed;
            let consumed = match &recorded.transition {
                TaskProductTransition::Task(identity)
                    if identity.action == TaskTransitionAction::Activate =>
                {
                    self.check_static(step_index, identity, ctx)?;
                    let moves = self.source_steps(&state, ctx).map_err(moved)?;
                    let candidate = Self::activation_move(&moves, identity).ok_or_else(|| {
                        member_refusal(
                            step_index,
                            "/transition",
                            "activate",
                            "no enabled activation",
                        )
                    })?;
                    let count = candidate.activations.len();
                    for (offset, derived) in candidate.activations.iter().enumerate() {
                        ctx.bounds().poll().map_err(stopped)?;
                        let at = step_index + offset;
                        let supplied = match trace.steps.get(at) {
                            Some(TaskProductTraceStep {
                                transition: TaskProductTransition::Task(supplied),
                                ..
                            }) if supplied.action == TaskTransitionAction::Activate => supplied,
                            other => {
                                return Err(member_refusal(
                                    at,
                                    "/transition",
                                    other.map_or_else(
                                        || "end of trace".to_owned(),
                                        |step| format!("{:?}", step.transition),
                                    ),
                                    format!("activate {}#{}", derived.task, derived.job),
                                ));
                            }
                        };
                        if offset > 0 {
                            let group_delay = &trace.steps[at].delay;
                            if !group_delay.is_zero() {
                                let shown = rational_display(group_delay, &Numbers::of(ctx))
                                    .map_err(stopped)?;
                                return Err(member_refusal(at, "/delay", shown, "0"));
                            }
                            self.check_static(at, supplied, ctx)?;
                        }
                        compare_identity(at, supplied, derived, &Numbers::of(ctx))?;
                    }
                    state = candidate.state.clone();
                    count
                }
                TaskProductTransition::TerminalStutter => {
                    let quiescent = self
                        .source
                        .is_quiescent(state.source.discrete(), ctx)
                        .map_err(TaskProductReplayRefusal::TimedSource)?;
                    let source_steps = self
                        .source
                        .steps(&state.source, ctx)
                        .map_err(TaskProductReplayRefusal::TimedSource)?;
                    if recorded.delay.is_zero() || recorded.delay.numerator().is_negative() {
                        return Err(member_refusal(
                            step_index,
                            "/delay",
                            rational_display(&recorded.delay, &Numbers::of(ctx))
                                .map_err(stopped)?,
                            "a positive terminal-stutter delay",
                        ));
                    }
                    if !quiescent
                        || !source_steps.is_empty()
                        || !state.jobs.is_empty()
                        || step_index + 1 != trace.steps.len()
                        || trace.lasso_entry != Some(step_index)
                    {
                        return Err(member_refusal(
                            step_index,
                            "/transition",
                            "terminal-stutter",
                            "loop entry is not terminal",
                        ));
                    }
                    // The common step prelude has already applied the
                    // positive terminal-stutter delay. This marker closes
                    // time divergence from a quiescent product state; it
                    // does not advance the clocks a second time.
                    1
                }
                TaskProductTransition::Source(identity) => {
                    let moves = self.source_steps(&state, ctx).map_err(moved)?;
                    let mut found = None;
                    let mut activating = None;
                    for step in &moves {
                        ctx.bounds().poll().map_err(stopped)?;
                        if step.activations.is_empty() && step.source.transition() == identity {
                            found = Some(step);
                            break;
                        }
                        if activating.is_none()
                            && !step.activations.is_empty()
                            && step.source.transition() == identity
                        {
                            activating = Some(step);
                        }
                    }
                    if let Some(found) = found {
                        state = found.state.clone();
                    } else if let Some(activating) = activating {
                        let first = &activating.activations[0];
                        return Err(member_refusal(
                            step_index,
                            "/transition/type",
                            "transition",
                            format!("task-transition activate {}#{}", first.task, first.job),
                        ));
                    } else {
                        return Err(member_refusal(
                            step_index,
                            "/transition",
                            "transition",
                            "no enabled source transition",
                        ));
                    }
                    1
                }
                TaskProductTransition::Task(identity) => {
                    self.check_static(step_index, identity, ctx)?;
                    let derived = self.scheduler_steps(&state, ctx).map_err(stopped)?;
                    let mut candidates = Vec::new();
                    for step in &derived {
                        ctx.bounds().poll().map_err(stopped)?;
                        if step.identity.action == identity.action {
                            candidates.push(step);
                        }
                    }
                    if candidates.is_empty() {
                        return Err(member_refusal(
                            step_index,
                            "/transition",
                            format!("{:?}", identity.action),
                            "no enabled step with this action",
                        ));
                    }
                    let mut chosen = candidates[0];
                    for candidate in &candidates {
                        ctx.bounds().poll().map_err(stopped)?;
                        if candidate.identity.task == identity.task
                            && candidate.identity.job == identity.job
                        {
                            chosen = candidate;
                            break;
                        }
                    }
                    compare_identity(step_index, identity, &chosen.identity, &Numbers::of(ctx))?;
                    state = chosen.state.clone();
                    1
                }
            };
            for offset in 0..consumed {
                ctx.bounds().poll().map_err(stopped)?;
                positions.push(state.clone());
                observe(step_index + offset, &state)?;
            }
            step_index += consumed;
        }
        if let Some(entry) = trace.lasso_entry {
            if matches!(
                trace.steps.last().map(|step| &step.transition),
                Some(TaskProductTransition::TerminalStutter)
            ) {
                return Ok(positions);
            }
            let start = positions
                .get(entry)
                .ok_or(TaskProductReplayRefusal::Transition)?;
            let last = trace.steps.len().saturating_sub(1);
            let entry_key = self.lasso_state_key(start, ctx).map_err(keyed)?;
            let exit_key = self.lasso_state_key(&state, ctx).map_err(keyed)?;
            if entry_key != exit_key {
                return Err(member_refusal(
                    last,
                    "/post_state",
                    "the last loop step's state",
                    "does not return to the loop entry",
                ));
            }
            let numbers = Numbers::of(ctx);
            let elapsed = numbers.sub(&state.now, &start.now).map_err(stopped)?;
            if elapsed.is_zero() || elapsed.numerator().is_negative() {
                let elapsed = rational_display(&elapsed, &numbers).map_err(stopped)?;
                return Err(TaskProductReplayRefusal::Member {
                    step: None,
                    member: "/loop".to_owned(),
                    supplied: format!("loop elapsed {elapsed}"),
                    recomputed: "a positive loop elapsed time".to_owned(),
                });
            }
        }
        Ok(positions)
    }

    /// The enabled activating move a recorded `activate` step belongs to: the
    /// move whose group holds that task's job, else the first move whose
    /// first activation names the task, else the first activating move.
    fn activation_move<'m>(
        moves: &'m [TaskProductSourceStep],
        supplied: &TaskTransitionIdentity,
    ) -> Option<&'m TaskProductSourceStep> {
        let activating = || moves.iter().filter(|step| !step.activations.is_empty());
        activating()
            .find(|step| {
                step.activations
                    .iter()
                    .any(|a| a.task == supplied.task && a.job == supplied.job)
            })
            .or_else(|| activating().find(|step| step.activations[0].task == supplied.task))
            .or_else(|| activating().next())
    }

    /// FSpec FR-364's static checks on a supplied task identity: the task
    /// set and task exist, a budget change names a `hi` task and the priority
    /// is the declared one.
    fn check_static(
        &self,
        step: usize,
        supplied: &TaskTransitionIdentity,
        ctx: &EvalContext<'_>,
    ) -> Result<(), TaskProductReplayRefusal> {
        let set = &self.plan.task_set;
        if supplied.task_set != set.name() {
            return Err(member_refusal(
                step,
                "/transition/taskset",
                &supplied.task_set,
                set.name(),
            ));
        }
        let mut found = None;
        for task in set.tasks() {
            ctx.bounds()
                .poll()
                .map_err(|stop| TaskProductReplayRefusal::TimedSource(TimedStop::from(stop)))?;
            if task.name() == supplied.task {
                found = Some(task);
                break;
            }
        }
        let Some(task) = found else {
            return Err(member_refusal(
                step,
                "/transition/task",
                &supplied.task,
                "a task declared by the task set",
            ));
        };
        if supplied.action == TaskTransitionAction::BudgetChange
            && task.criticality() != Criticality::Hi
        {
            return Err(member_refusal(
                step,
                "/transition/task",
                &supplied.task,
                format!("{} is not a hi task", task.name()),
            ));
        }
        if supplied.priority != task.priority() {
            return Err(member_refusal(
                step,
                "/transition/priority",
                format!("{:?}", supplied.priority),
                format!("{:?}", task.priority()),
            ));
        }
        Ok(())
    }

    fn identity(
        &self,
        job: &TaskProductJob,
        action: TaskTransitionAction,
    ) -> TaskTransitionIdentity {
        let task = &self.plan.task_set.tasks()[job.task_index];
        TaskTransitionIdentity {
            action,
            task_set: self.plan.task_set.name().to_owned(),
            task: task.name().to_owned(),
            job: job.occurrence,
            slot: job.slot,
            generation: job.generation,
            release: job.release.clone(),
            source_transition: None,
            demand: job.demand.clone(),
            jitter: job.jitter.clone(),
            deadline: job.deadline.clone(),
            priority: task.priority(),
            budget_delta: None,
        }
    }

    /// The policy's order of two live jobs: by priority, or by absolute
    /// deadline then task name, then by activation and occurrence.
    pub(super) fn job_order(
        &self,
        left: &TaskProductJob,
        right: &TaskProductJob,
        numbers: &Numbers<'_>,
    ) -> Result<Ordering, Stop> {
        let left_task = &self.plan.task_set.tasks()[left.task_index];
        let right_task = &self.plan.task_set.tasks()[right.task_index];
        let first = match self.plan.policy {
            SchedulingPolicy::FixedPriority | SchedulingPolicy::Amc => {
                left_task.priority().cmp(&right_task.priority())
            }
            SchedulingPolicy::Edf => numbers
                .order(&left.deadline, &right.deadline)?
                .then_with(|| left_task.name().cmp(right_task.name())),
        };
        if first.is_ne() {
            return Ok(first);
        }
        let by_activation = numbers.order(&left.activated_at, &right.activated_at)?;
        Ok(by_activation.then_with(|| left.occurrence.cmp(&right.occurrence)))
    }
}

/// Why checked task-product inputs could not be joined for a claim.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TaskProductPlanRefusal {
    /// The selected package does not contain the named checked schedule claim.
    #[error("the package does not contain the named checked task claim")]
    MissingClaim,
    /// The selected checked claim names no task set.
    #[error("the checked task claim has no checked task set")]
    MissingTaskSet,
    /// A release on the selected model does not map to one of its timed
    /// operation identities.
    #[error("a checked task release does not map to the selected timed model")]
    UnknownTimedOperation,
    /// The selected timed model has a tick source; FR-249 lowers only dense
    /// time task products.
    #[error("task automaton lowering requires a dense-time source")]
    RequiresDenseTime,
    /// A checked task's candidate slot bound does not fit the finite slot
    /// index used by the task product.
    #[error("a checked task's finite candidate slot bound overflows")]
    TaskQueueBoundOverflow,
    /// Reading the source's clock constants or a task's bounds stopped
    /// under the caller's bounds.
    #[error("the task-product plan stopped: {0}")]
    Stopped(ModelKeyError),
}

impl<'a> TaskProductPlan<'a> {
    /// Joins `claim_name` to the timed system's checked task set and release
    /// declarations. The task set and claim must already have passed S3.
    ///
    /// # Errors
    ///
    /// Returns [`TaskProductPlanRefusal`] when the selected model is not
    /// dense-time, the named checked claim or its checked task set is absent,
    /// or a release lacks its canonical operation identity, and the stop of
    /// computing a task's slot bound under the bounds of `ctx`.
    #[implements("FR-940-AC-76", "FR-249-AC-7")]
    pub fn new(
        timed: &TimedSystem<'_, 'a>,
        claim_name: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TaskProductPlanRefusal> {
        if !matches!(timed.source().source(), TimeSourceKind::Dense) {
            return Err(TaskProductPlanRefusal::RequiresDenseTime);
        }
        let checked = timed
            .system()
            .input()
            .task_sets_named(claim_name)
            .ok_or(TaskProductPlanRefusal::MissingClaim)?;
        let claim = checked
            .claims()
            .iter()
            .find(|claim| claim.name() == claim_name)
            .ok_or(TaskProductPlanRefusal::MissingClaim)?;
        let task_set = checked
            .task_sets()
            .iter()
            .find(|task_set| task_set.name() == claim.task_set())
            .ok_or(TaskProductPlanRefusal::MissingTaskSet)?;
        Self::from_selection(timed, checked, claim, task_set, ctx)
    }

    #[implements("FR-940-AC-76", "FR-940-AC-67", "FR-249-AC-7")]
    fn from_selection(
        timed: &TimedSystem<'_, 'a>,
        checked: &'a filament_checked::model::task::CheckedTaskSets,
        claim: &'a filament_checked::model::task::CheckedScheduleClaim,
        task_set: &'a filament_checked::model::task::CheckedTaskSet,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TaskProductPlanRefusal> {
        let numbers = Numbers::of(ctx);
        if !matches!(timed.source().source(), TimeSourceKind::Dense) {
            return Err(TaskProductPlanRefusal::RequiresDenseTime);
        }
        let selected_model = timed
            .system()
            .input()
            .model_identity(timed.model().model())
            .ok_or(TaskProductPlanRefusal::UnknownTimedOperation)?;
        let releases = checked
            .releases()
            .iter()
            .filter(|release| {
                release.task_set() == task_set.name()
                    && timed
                        .system()
                        .input()
                        .model_identity(release.operation().model())
                        == Some(selected_model)
                    && release.operation().key().package == timed.model().model_node().package()
            })
            .map(|release| {
                let task = task_set
                    .tasks()
                    .iter()
                    .find(|task| task.name() == release.task())
                    .ok_or(TaskProductPlanRefusal::MissingTaskSet)?;
                let declaring = release.operation().declaring();
                let operation_name = release.operation().name();
                let operation = timed
                    .system()
                    .operations()
                    .into_iter()
                    .find(|(owner, name, _)| owner == declaring && *name == operation_name)
                    .map(|(_, _, operation)| operation)
                    .ok_or(TaskProductPlanRefusal::UnknownTimedOperation)?
                    .to_owned();
                Ok(TaskProductRelease {
                    release,
                    task,
                    operation,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mode_switches = checked
            .mode_switches()
            .iter()
            .filter(|switch| {
                switch.task_set() == task_set.name()
                    && timed
                        .system()
                        .input()
                        .model_identity(switch.operation().model())
                        == Some(selected_model)
                    && switch.operation().key().package == timed.model().model_node().package()
            })
            .map(|declaration| {
                let declaring = declaration.operation().declaring();
                let operation_name = declaration.operation().name();
                let operation = timed
                    .system()
                    .operations()
                    .into_iter()
                    .find(|(owner, name, _)| owner == declaring && *name == operation_name)
                    .map(|(_, _, operation)| operation)
                    .ok_or(TaskProductPlanRefusal::UnknownTimedOperation)?
                    .to_owned();
                Ok(TaskProductModeSwitch {
                    declaration,
                    operation,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let tasks = task_set
            .tasks()
            .iter()
            .enumerate()
            .map(|(task_index, task)| {
                let interarrival = match &task.arrival() {
                    Arrival::Periodic { period } => period,
                    Arrival::Sporadic { min_interarrival } => min_interarrival,
                };
                let max_jobs = candidate_max_jobs(interarrival, task.deadline(), &numbers)
                    .map_err(|stop| TaskProductPlanRefusal::Stopped(ModelKeyError::Stopped(stop)))?
                    .ok_or(TaskProductPlanRefusal::TaskQueueBoundOverflow)?;
                let releases = releases
                    .iter()
                    .enumerate()
                    .filter_map(|(release_index, release)| {
                        (release.task.name() == task.name()).then_some(release_index)
                    })
                    .collect();
                Ok(TaskProductTask {
                    task_index,
                    max_jobs,
                    releases,
                })
            })
            .collect::<Result<Vec<_>, TaskProductPlanRefusal>>()?;
        let policy: SchedulingPolicy = claim.policy();
        Ok(Self {
            task_set,
            claim,
            policy,
            model: timed.model().model().to_owned(),
            releases,
            mode_switches,
            tasks,
        })
    }

    /// The releases activated by one source transition, in checked source
    /// declaration order. EN-6 uses this lookup while lowering each guarded
    /// source edge into the product's derived task edges.
    pub fn releases_for_operation<'p>(
        &'p self,
        operation: &'p str,
    ) -> impl Iterator<Item = &'p TaskProductRelease<'a>> + 'p {
        self.releases
            .iter()
            .filter(move |release| release.operation == operation)
    }

    /// Whether one checked source operation enters high mode for this product.
    pub fn switches_mode_on(&self, operation: &str) -> bool {
        self.mode_switches
            .iter()
            .any(|switch| switch.operation == operation)
    }

    /// Whether every task has the exact fixed-work demand required by the
    /// current FR-418 finite-product gate. The caller still has to prove
    /// complete source-plus-scheduler closure before constructing a holding
    /// certificate.
    pub fn has_fixed_work_demand(&self) -> bool {
        self.task_set
            .tasks()
            .iter()
            .all(|task| fixed_work(task).is_some())
    }

    /// Auxiliary clocks in FSpec FR-418 order: every active task's arrival
    /// clock, then each finite job slot's jitter, service and nominal-deadline
    /// clocks. Source-model clocks remain first in the enclosing timed
    /// subject. All returned clocks advance at unit rate.
    pub fn auxiliary_clocks(&self) -> Vec<TaskProductClock> {
        let mut clocks = Vec::new();
        for (task, bound) in self.task_set.tasks().iter().zip(&self.tasks) {
            if bound.releases.is_empty() {
                continue;
            }
            clocks.push(TaskProductClock {
                name: format!("{}.arrival", task.name()),
                kind: TaskProductClockKind::Arrival,
                task_index: bound.task_index,
                slot: None,
            });
        }
        for (task, bound) in self.task_set.tasks().iter().zip(&self.tasks) {
            if bound.releases.is_empty() || task.jitter().is_zero() {
                continue;
            }
            for slot in 0..bound.max_jobs {
                clocks.push(TaskProductClock {
                    name: format!("{}.slot{slot}.jitter", task.name()),
                    kind: TaskProductClockKind::Jitter,
                    task_index: bound.task_index,
                    slot: Some(slot),
                });
            }
        }
        for (task, bound) in self.task_set.tasks().iter().zip(&self.tasks) {
            if bound.releases.is_empty() {
                continue;
            }
            for slot in 0..bound.max_jobs {
                clocks.push(TaskProductClock {
                    name: format!("{}.slot{slot}.service", task.name()),
                    kind: TaskProductClockKind::Service,
                    task_index: bound.task_index,
                    slot: Some(slot),
                });
                clocks.push(TaskProductClock {
                    name: format!("{}.slot{slot}.deadline", task.name()),
                    kind: TaskProductClockKind::Deadline,
                    task_index: bound.task_index,
                    slot: Some(slot),
                });
            }
        }
        clocks
    }
}

/// The largest constant each source clock field's value is compared with, in
/// the field or in one a collection write carries it into.
///
/// # Errors
///
/// The stop of reading the constraints or of a bounded comparison or copy
/// under `ctx`.
pub(super) fn source_clock_maxima(
    source: &TimedSystem<'_, '_>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<StorageBox<Rational>>, ModelKeyError> {
    let numbers = Numbers::of(ctx);
    let zero = held_zero(ctx).map_err(ModelKeyError::Stopped)?;
    let mut maxima = vec![zero; source.model().clocks().len()];
    for constraint in source.compared_constraints_with_budget(ctx)? {
        if let Some(maximum) = maxima.get_mut(constraint.clock().index()) {
            let order = numbers.order(constraint.bound(), maximum);
            if order.map_err(ModelKeyError::Stopped)? == Ordering::Greater {
                let bound = numbers.copy(constraint.bound());
                *maximum = held(bound.map_err(ModelKeyError::Stopped)?, ctx)
                    .map_err(ModelKeyError::Stopped)?;
            }
        }
    }
    source.raise_by_carries_with_budget(
        &mut maxima,
        |after, before| Ok(numbers.order(after, before)? == Ordering::Greater),
        ctx,
    )?;
    Ok(maxima)
}

/// FR-419's finite candidate job cap, `ceil(D / T) + 1`.
/// `None` for a zero interarrival or a cap past `u64`.
fn candidate_max_jobs(
    interarrival: &Rational,
    deadline: &Rational,
    numbers: &Numbers<'_>,
) -> Result<Option<u64>, Stop> {
    let Some(periods) = numbers.div(deadline, interarrival)? else {
        return Ok(None);
    };
    let ceiling = numbers.ceiling(&periods)?;
    Ok(ceiling.to_u64().and_then(|ceiling| ceiling.checked_add(1)))
}

/// `value` held under the bounds of `ctx`.
fn held(value: Rational, ctx: &EvalContext<'_>) -> Result<StorageBox<Rational>, Stop> {
    StorageBox::admitted(value, ctx.bounds(), ctx.builder())
}

/// The time 0 held under the bounds of `ctx`.
fn held_zero(ctx: &EvalContext<'_>) -> Result<StorageBox<Rational>, Stop> {
    held(Numbers::of(ctx).zero()?, ctx)
}

/// `value` as `numerator/denominator` in decimal, the key spelling.
fn push_rational_key(
    key: &mut String,
    value: &Rational,
    numbers: &Numbers<'_>,
) -> Result<(), Stop> {
    key.push_str(&numbers.decimal(value.numerator())?);
    key.push('/');
    key.push_str(&numbers.decimal(value.denominator())?);
    Ok(())
}

/// `value` as `numerator/denominator`, the spelling of a refusal and of a key.
fn rational_display(value: &Rational, numbers: &Numbers<'_>) -> Result<String, Stop> {
    let mut text = String::new();
    push_rational_key(&mut text, value, numbers)?;
    Ok(text)
}

/// A member-level replay refusal at `member`, a JSON pointer relative to the
/// recorded step at `step`.
fn member_refusal(
    step: usize,
    member: &str,
    supplied: impl std::fmt::Display,
    recomputed: impl std::fmt::Display,
) -> TaskProductReplayRefusal {
    TaskProductReplayRefusal::Member {
        step: Some(step),
        member: member.to_owned(),
        supplied: supplied.to_string(),
        recomputed: recomputed.to_string(),
    }
}

/// Compares a supplied identity with the re-derived one member by member in
/// FSpec FR-364's schema order, refusing at the first difference; a stop of
/// rendering a differing value is [`TaskProductReplayRefusal::TimedSource`].
fn compare_identity(
    step: usize,
    supplied: &TaskTransitionIdentity,
    derived: &TaskTransitionIdentity,
    numbers: &Numbers<'_>,
) -> Result<(), TaskProductReplayRefusal> {
    let shown = |value: &Rational| {
        rational_display(value, numbers)
            .map_err(|stop| TaskProductReplayRefusal::TimedSource(TimedStop::from(stop)))
    };
    macro_rules! member {
        ($name:literal, $field:ident) => {
            if supplied.$field != derived.$field {
                return Err(member_refusal(
                    step,
                    concat!("/transition/", $name),
                    format!("{:?}", supplied.$field),
                    format!("{:?}", derived.$field),
                ));
            }
        };
    }
    macro_rules! shown {
        ($name:literal, $field:ident) => {
            if supplied.$field != derived.$field {
                return Err(member_refusal(
                    step,
                    concat!("/transition/", $name),
                    shown(&supplied.$field)?,
                    shown(&derived.$field)?,
                ));
            }
        };
    }
    member!("taskset", task_set);
    member!("task", task);
    member!("job", job);
    member!("slot", slot);
    member!("generation", generation);
    member!("release", release);
    member!("source_transition", source_transition);
    shown!("demand", demand);
    shown!("jitter", jitter);
    shown!("deadline", deadline);
    member!("priority", priority);
    member!("budget_delta", budget_delta);
    Ok(())
}
