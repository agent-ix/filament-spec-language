// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-253/FR-254: one exact timed race and the ordered tie steps it takes.

use std::cmp::Ordering;

use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::task::Workload;
use filament_exact::{Identifier, Rational, Stop, StorageBox, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use super::window_start::{AtOrigin, WindowStart};
use super::{GuardedStep, TimedBehaviour, TimedState, TimedStop, TimedSystem};
use crate::context::EvalContext;
use crate::simulation::choice::{weighted_choice_counted, ChoicePoint, WeightsRefusal};
use crate::simulation::model::ModelKeyError;
use crate::simulation::model::TransitionId;
use crate::simulation::sampled::{
    draw_timed_delay, take_enabled_step, TimedDelayDraw, TimedDelayRefusal,
};
use crate::simulation::sampled::{
    Draw, DrawValue, SampleEnd, SampleStop, SampledBehaviour, SampledStep, StepAt,
};
use crate::simulation::StateKey;
use crate::temporal::{Numbers, TemporalRefusal, TimedTrace};

/// One transition taken by a timed race. The first transition has the
/// minimum sampled delay; later transitions in the same tie have delay 0.
#[derive(Clone, Debug)]
pub struct TimedRaceStep {
    /// The operation transition.
    pub transition: ModelTransition,
    /// The exact delay before this transition.
    pub delay: StorageBox<Rational>,
    /// The reached timed state.
    pub state: TimedState,
    /// This ordered race outcome's probability factor.
    pub probability: StorageBox<Rational>,
    /// The draws the step consumed, in consumption order. Every draw of a
    /// race is a choice of its one step (FSpec FR-420 "The race"): the first
    /// step the race takes carries every racing identity's delay draw, the
    /// losers included, then every tie-break draw; a later tied step none.
    pub draws: Vec<Draw>,
    /// The enabled step taken, the one the reached position records.
    pub(crate) guarded: GuardedStep,
}

/// One stochastic race result at a timed state.
#[derive(Clone, Debug)]
pub struct TimedRace {
    /// The ordered operation steps taken at the least sampled delay.
    pub steps: Vec<TimedRaceStep>,
    /// The timed state after the tie sequence.
    pub state: TimedState,
    /// The joint probability of the delay draws and ordered tie outcome.
    pub probability: StorageBox<Rational>,
    /// Whether the state had no racing identity and therefore takes the idle
    /// tail.
    pub idle: bool,
    /// The race contains scheduler-owned free delays, so it is a Markov
    /// decision outcome rather than a sampled successor. The recorded draws
    /// show stochastic delay choices made before that scheduler decision.
    pub scheduler_choice: Option<TimedSchedulerChoice>,
}

/// A Markov decision race at a state with one or more free-delay identities.
#[derive(Clone, Debug)]
pub struct TimedSchedulerChoice {
    /// The timed state where the scheduler chooses the free delay.
    pub state: StateKey,
    /// Stochastic identities' exact draws at this state.
    pub draws: Vec<TimedRaceDraw>,
    /// Enabled free-delay identities and their admissible windows.
    pub free_delays: Vec<super::ScheduledWindow>,
    /// The joint probability of the draws in `draws`.
    pub probability: StorageBox<Rational>,
}

/// One stochastic delay draw made before a scheduler-owned free delay.
#[derive(Clone, Debug)]
pub struct TimedRaceDraw {
    /// The operation whose delay was sampled.
    pub transition: ModelTransition,
    /// The exact sampled delay.
    pub delay: StorageBox<Rational>,
    /// The probability of that delay draw.
    pub probability: StorageBox<Rational>,
    /// The choice index used to make the draw, if it consumed one.
    pub choices: Vec<u32>,
}

/// Why a timed race has no sampled successor.
#[derive(Clone, Debug, thiserror::Error)]
pub enum TimedRaceStop {
    /// A free delay races, or a delay law has no defined distribution in its
    /// window. The state key and operation identify the refusal.
    #[error("no stochastic delay is defined for {identity:?} at {state:?}")]
    NotStochastic {
        /// The full timed-state key.
        state: StateKey,
        /// The declaration identity of the scheduled operation.
        identity: ModelTransition,
    },
    /// The timed model stopped while its windows or transitions were read.
    #[error("timed expansion stopped: {0:?}")]
    Timed(TimedStop),
    /// The workload does not assign positive weight to a tied operation.
    #[error("a workload weight is missing for a tied operation")]
    MissingWeight,
    /// The choice total exceeds the sampler's 256-bit range.
    #[error("a race choice exceeds the sampler's draw range")]
    DrawRange,
    /// An exponential delay's interval holds no multiple of the delay grid,
    /// so the sample ends as an undecided successor (FSpec FR-420).
    #[error("a delay interval holds no multiple of the delay grid")]
    NoGridDelay,
    /// The timed state could not be assigned its canonical state key.
    #[error("the timed state has no canonical state key")]
    StateKey,
    /// A sampled tie step is no longer enabled at its turn.
    #[error("a tied transition stopped being enabled")]
    TieDisabled,
    /// An exact-arithmetic invariant broke.
    #[error("internal fault: {0:?}")]
    Internal(InternalFault),
}

impl From<Stop> for TimedRaceStop {
    fn from(stop: Stop) -> Self {
        Self::Timed(TimedStop::from(stop))
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for TimedRaceStop {
    fn from(record: fsl_foundation::stop_record::StopRecord) -> Self {
        Self::Timed(TimedStop::from(record))
    }
}

/// A sampled timed run: its positions up to the end of its window, with the
/// delay carried on each transition step.
#[derive(Clone, Debug)]
pub struct TimedSample {
    /// The seed-derived trace index.
    pub trace: u64,
    /// The canonical key of the initial timed state.
    pub start: StateKey,
    /// The run's positions (ADR-038 RL-1), initial position first: the
    /// post-state of each step, then a tick source's stutter positions
    /// stamped within the window. A delay is not a position.
    pub run: TimedBehaviour,
    /// The sampled steps, including each exact delay; step `i` reaches
    /// position `i + 1`.
    pub steps: Vec<SampledStep>,
    /// The last time stamp the window admits, or `None` where no position
    /// started it.
    pub window_end: Option<StorageBox<Rational>>,
    /// How the run ends after its last position.
    pub end: SampleEnd,
}

/// A timed sampling request refused before a sample can be completed.
#[derive(Debug, thiserror::Error)]
pub enum TimedSampleStop {
    /// A race could not be sampled.
    #[error(transparent)]
    Race(#[from] TimedRaceStop),
    /// The sampled prefix exceeded its request budget before its horizon.
    #[error("the timed sample exceeded its maximum number of steps")]
    MaxSampleSteps,
    /// A tick subject's untimed step (FSpec FR-420 "Tick subjects") stopped.
    #[error("the tick subject's step stopped: {0:?}")]
    Step(Box<SampleStop>),
    /// An unbounded walk reached a time-lock, which a long-run fraction
    /// counts as 0 (FSpec FR-420-AC-19).
    #[error("the timed walk reached a time-lock at {state:?}")]
    TimeLockedSample {
        /// The key of the time-locked state.
        state: StateKey,
    },
}

impl From<Stop> for TimedSampleStop {
    fn from(stop: Stop) -> Self {
        Self::Race(TimedRaceStop::from(stop))
    }
}

/// `value` held under the bounds of `ctx`.
fn boxed(value: Rational, ctx: &EvalContext<'_>) -> Result<StorageBox<Rational>, Stop> {
    StorageBox::admitted(value, ctx.bounds(), ctx.builder())
}

/// The canonical key of `state`: a stop is kept, any other refusal is the
/// race's missing state key.
fn key_of(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    ctx: &EvalContext<'_>,
) -> Result<StateKey, TimedRaceStop> {
    system.state_key(state, ctx).map_err(|error| match error {
        ModelKeyError::Stopped(stop) => TimedRaceStop::from(stop),
        ModelKeyError::KernelFailure(failure) => TimedRaceStop::from(failure.0),
        _ => TimedRaceStop::StateKey,
    })
}

/// Sample one timed run whose window `[0, horizon]` starts at its first
/// position. See [`sample_timed_from`].
///
/// # Errors
///
/// As [`sample_timed_from`].
pub fn sample_timed(
    system: &TimedSystem<'_, '_>,
    initial: &TimedState,
    workload: &Workload,
    at: ChoicePoint,
    q: u32,
    (horizon, max_sample_steps): (&Rational, u64),
    ctx: &mut EvalContext<'_>,
) -> Result<TimedSample, TimedSampleStop> {
    sample_timed_from(
        system,
        initial,
        workload,
        at,
        q,
        horizon,
        &mut AtOrigin,
        max_sample_steps,
        ctx,
    )
}

/// Sample one timed run, repeating FR-253's race, through the window of
/// length `within` that starts at the first position `opens` starts it at.
/// `opens` is asked at each position until then, and no horizon ends the
/// run before it.
///
/// The first position is at time zero. The run ends when the next position
/// would pass the window's end, keeping that step as the crossing step; at an
/// idle tail (`quiescent_end`); or at a time-lock, where delay is bounded and no identity
/// races. Tied transitions are retained in their race order; only the first
/// has a positive delay and every later tied transition has delay zero. A
/// tick subject runs no race: each step is FR-408's untimed step, stamps move
/// by the tick period and a terminal state's stutter positions are read up
/// to the window's end.
///
/// # Errors
///
/// [`TimedSampleStop`] when a race has no sampled successor, the run needs
/// more than `max_sample_steps` positions, or a tick step stops.
#[implements("FR-254-AC-3")]
#[implements("FR-254-AC-4")]
#[implements("FR-254-AC-9")]
#[implements("FSpec-FR-420-AC-4")]
#[implements("FR-191-AC-8")]
#[allow(clippy::too_many_arguments)]
pub fn sample_timed_from(
    system: &TimedSystem<'_, '_>,
    initial: &TimedState,
    workload: &Workload,
    at: ChoicePoint,
    q: u32,
    within: &Rational,
    opens: &mut dyn WindowStart,
    max_sample_steps: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<TimedSample, TimedSampleStop> {
    let start = key_of(system, initial, ctx)?;
    let mut state = initial.clone();
    let mut stamp = boxed(Numbers::of(ctx).zero()?, ctx)?;
    let mut steps = Vec::new();
    let mut run = TimedBehaviour::new(state.clone(), ctx)?;
    let mut window_end = None;
    if opens.starts(&state) {
        window_end = Some(boxed(Numbers::of(ctx).copy(within)?, ctx)?);
    }
    let ticking = system.tick_period();
    let positions = |steps: &Vec<SampledStep>| u64::try_from(steps.len()).unwrap_or(u64::MAX);
    let end = 'run: loop {
        if ticking.is_some() {
            let step_at = StepAt {
                seed: at.seed,
                trace: at.trace,
                step: positions(&steps),
            };
            // A tick subject admits no delay of its own: its terminal states
            // stutter (FSpec FR-420 "Tick subjects") and are no time-lock.
            let Some((step, guarded, next, advance)) =
                tick_step(system, &state, workload, step_at, ctx)?
            else {
                if let (Some(period), Some(end)) = (ticking, &window_end) {
                    let mut stutter = Numbers::of(ctx).add(&stamp, period)?;
                    while Numbers::of(ctx).order(&stutter, end)? != Ordering::Greater {
                        if u64::try_from(run.positions().len()).unwrap_or(u64::MAX)
                            > max_sample_steps
                        {
                            return Err(TimedSampleStop::MaxSampleSteps);
                        }
                        let next = Numbers::of(ctx).add(&stutter, period)?;
                        run.push(state.clone(), boxed(stutter, ctx)?, None);
                        stutter = next;
                    }
                }
                break SampleEnd::Complete;
            };
            let next_stamp = boxed(Numbers::of(ctx).add(&stamp, &advance)?, ctx)?;
            if let Some(end) = &window_end {
                if Numbers::of(ctx).order(&next_stamp, end)? == Ordering::Greater {
                    break SampleEnd::Crossing(Box::new(step));
                }
            }
            if positions(&steps) >= max_sample_steps {
                return Err(TimedSampleStop::MaxSampleSteps);
            }
            steps.push(step);
            state = next;
            stamp = next_stamp;
            run.push(state.clone(), stamp.clone(), Some(guarded));
            if window_end.is_none() && opens.starts(&state) {
                window_end = Some(boxed(Numbers::of(ctx).add(&stamp, within)?, ctx)?);
            }
            continue;
        }
        let point = ChoicePoint {
            step: positions(&steps),
            choice: 0,
            ..at
        };
        let race = sample_timed_race(system, &state, workload, point, q, ctx)?;
        if let Some(choice) = &race.scheduler_choice {
            return Err(free_delay(choice)?.into());
        }
        let mut advanced = false;
        for race_step in race.steps {
            let next_stamp = boxed(Numbers::of(ctx).add(&stamp, &race_step.delay)?, ctx)?;
            let rewards = step_rewards(system, &state, &race_step.transition, ctx)?;
            let passes = match &window_end {
                Some(end) => Numbers::of(ctx).order(&next_stamp, end)? == Ordering::Greater,
                None => false,
            };
            if !passes && positions(&steps) >= max_sample_steps {
                return Err(TimedSampleStop::MaxSampleSteps);
            }
            let post_state = key_of(system, &race_step.state, ctx)?;
            let step = SampledStep {
                transition: TransitionId::Operation(race_step.transition),
                delay: Some(race_step.delay.clone()),
                post_state,
                draws: race_step.draws,
                random: StorageBox::admitted(Vec::new(), ctx.bounds(), ctx.builder())?,
                probability: race_step.probability.clone(),
                rewards: StorageBox::admitted(rewards, ctx.bounds(), ctx.builder())?,
            };
            if passes {
                break 'run SampleEnd::Crossing(Box::new(step));
            }
            steps.push(step);
            state = race_step.state;
            stamp = next_stamp;
            run.push(state.clone(), stamp.clone(), Some(race_step.guarded));
            if window_end.is_none() && opens.starts(&state) {
                window_end = Some(boxed(Numbers::of(ctx).add(&stamp, within)?, ctx)?);
            }
            advanced = true;
        }
        if !advanced {
            // `quiescent_end` admits its own reads: `opens` admits its
            // readings itself, and a turn does not nest.
            break quiescent_end(system, &state, &stamp, window_end.as_deref(), opens, ctx)?;
        }
    };
    Ok(TimedSample {
        trace: at.trace,
        start,
        run,
        steps,
        window_end,
        end,
    })
}

/// The end of a dense-time run whose last race at `state`, stamped `stamp`,
/// took no step (FSpec FR-410 "Sampled witness" `end`), which the sampler
/// and the record checker share: a time-lock before the window's end, or
/// before it started; an idle tail, when `state` is quiescent and either the
/// window has started and ends strictly after `stamp`, or it has not
/// started and `opens` can still start it at a stutter position; and the
/// window read in full otherwise, which includes a window that can never
/// start.
///
/// # Errors
///
/// [`TimedRaceStop`] when the time-lock or quiescence of `state` cannot be
/// read.
#[implements("FR-191-AC-8")]
pub(crate) fn quiescent_end(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    stamp: &Rational,
    window_end: Option<&Rational>,
    opens: &mut dyn WindowStart,
    ctx: &mut EvalContext<'_>,
) -> Result<SampleEnd, TimedRaceStop> {
    let remaining = match window_end {
        Some(end) => Some(Numbers::of(ctx).sub(end, stamp)?),
        None => None,
    };
    if let Some((locked, delay)) = time_locked(system, state, remaining.as_ref(), ctx)? {
        return Ok(SampleEnd::TimeLock {
            state: key_of(system, &locked, ctx)?,
            stamp: boxed(Numbers::of(ctx).add(stamp, &delay)?, ctx)?,
        });
    }
    let tail = match window_end {
        Some(end) => Numbers::of(ctx).order(stamp, end)? == Ordering::Less,
        None => opens.can_start_on_idle_tail(state),
    };
    if tail
        && system
            .is_quiescent(state.discrete(), ctx)
            .map_err(TimedRaceStop::Timed)?
    {
        return Ok(SampleEnd::DenseIdleTail);
    }
    Ok(SampleEnd::Complete)
}

/// The refusal of a race with a scheduler-owned free delay.
fn free_delay(choice: &TimedSchedulerChoice) -> Result<TimedRaceStop, TimedRaceStop> {
    let identity = choice
        .free_delays
        .first()
        .ok_or(TimedRaceStop::StateKey)?
        .transition
        .transition()
        .clone();
    Ok(TimedRaceStop::NotStochastic {
        state: choice.state.clone(),
        identity,
    })
}

/// The time-locked state a run reaches from `state`, where no identity races:
/// delay is bounded, whether every window is empty or a non-empty one holds
/// no mass (FSpec FR-420 "The race"), with the delay that reaches it. The
/// state is the one after the greatest delay, or `state` itself, after no
/// delay, where the bound is excluded. `None` where delay is
/// unbounded, or the bound is not before the window's end, `remaining` time
/// from here (`None`: the walk has no window).
#[implements("FSpec-FR-420-AC-4")]
#[implements("FSpec-FR-420-AC-7")]
pub(crate) fn time_locked(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    remaining: Option<&Rational>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(TimedState, Rational)>, TimedRaceStop> {
    let delays = system
        .admissible_delays(state, ctx)
        .map_err(TimedRaceStop::Timed)?;
    let Some((upper, closed)) = delays.upper() else {
        return Ok(None);
    };
    if let Some(remaining) = remaining {
        let beyond = match Numbers::of(ctx).order(upper, remaining)? {
            Ordering::Greater => true,
            Ordering::Equal => closed,
            Ordering::Less => false,
        };
        if beyond {
            return Ok(None);
        }
    }
    if !closed {
        return Ok(Some((state.clone(), Numbers::of(ctx).zero()?)));
    }
    let locked = system
        .delay(state, upper, ctx)
        .map_err(TimedRaceStop::Timed)?
        .ok_or(TimedRaceStop::StateKey)?;
    Ok(Some((locked, Numbers::of(ctx).copy(upper)?)))
}

/// What one more race of an unbounded timed walk yields (FR-420 "Delay-weighted
/// cycles").
#[derive(Clone, Debug)]
pub enum TimedAdvance {
    /// No identity races and delay is unbounded: the idle tail of a terminal
    /// state, whose weight is unbounded.
    Terminal,
    /// The race's ordered steps, taken at the least sampled delay.
    Race(Vec<TimedRaceStep>),
}

/// Race once at `state` with no horizon: the next step of a walk that runs
/// until a terminal state, a time-lock or the caller stops it. The race and
/// its free-delay refusals are those of [`sample_timed_from`].
///
/// # Errors
///
/// [`TimedSampleStop::TimeLockedSample`] where no identity races and delay is
/// bounded, and a race with no sampled successor.
#[implements("FSpec-FR-420-AC-11")]
pub fn advance_timed(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    workload: &Workload,
    at: ChoicePoint,
    q: u32,
    ctx: &mut EvalContext<'_>,
) -> Result<TimedAdvance, TimedSampleStop> {
    let race = sample_timed_race(system, state, workload, at, q, ctx)?;
    if let Some(choice) = &race.scheduler_choice {
        return Err(free_delay(choice)?.into());
    }
    if !race.steps.is_empty() {
        return Ok(TimedAdvance::Race(race.steps));
    }
    match time_locked(system, state, None, ctx)? {
        Some((locked, _)) => Err(TimedSampleStop::TimeLockedSample {
            state: key_of(system, &locked, ctx)?,
        }),
        None => Ok(TimedAdvance::Terminal),
    }
}

impl TimedSample {
    /// The run's positions as the reference evaluator reads them: complete
    /// through the window's end, since no further position can lie in the
    /// window. A dense idle tail's stutter positions are not among them.
    ///
    /// # Errors
    ///
    /// As [`TimedTrace::through`], for a run whose stamps are not a trace.
    pub fn timed_trace(&self, ctx: &EvalContext<'_>) -> Result<TimedTrace, TemporalRefusal> {
        self.completion(&[], ctx)
    }

    /// The run's positions followed by stutter positions of its last state at
    /// `stutters`, in ascending order: one completion of a dense idle tail
    /// (FSpec FR-420 "Windows on an idle tail"), complete through the
    /// window's end. With no stutters it is [`Self::timed_trace`].
    ///
    /// # Errors
    ///
    /// As [`TimedTrace::through`], for stamps that are not a trace.
    pub fn completion(
        &self,
        stutters: &[&Rational],
        ctx: &EvalContext<'_>,
    ) -> Result<TimedTrace, TemporalRefusal> {
        let numbers = Numbers::of(ctx);
        let refused = |stop| crate::temporal::stop_refusal(ctx, stop);
        let positions = self.run.positions();
        let count = positions.len().saturating_add(stutters.len());
        let mut stamps = Vec::new();
        stamps.try_reserve_exact(count).map_err(|_| {
            TemporalRefusal::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: count.saturating_mul(std::mem::size_of::<Rational>()),
            })
        })?;
        let stamped = positions.iter().map(super::TimedPosition::stamp);
        for stamp in stamped.chain(stutters.iter().copied()) {
            stamps.push(numbers.copy(stamp).map_err(refused)?);
        }
        match &self.window_end {
            Some(end) => {
                let end = numbers.copy(end).map_err(refused)?;
                TimedTrace::through(stamps, end, ctx)
            }
            None => TimedTrace::new(stamps, ctx),
        }
    }

    /// The portion usable by FR-193 witness storage.
    pub fn behaviour(&self) -> SampledBehaviour {
        SampledBehaviour {
            trace: self.trace,
            start: self.start.clone(),
            steps: self.steps.clone(),
        }
    }
}

/// Every reward of the model for the step `transition` takes from `state`
/// (FR-187): empty for a model that declares none.
#[implements("FR-254-AC-5")]
pub fn step_rewards(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    transition: &ModelTransition,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<(Identifier, Value)>, TimedSampleStop> {
    let model = system.model_system();
    if !model.has_rewards() {
        return Ok(Vec::new());
    }
    let actions = model
        .enabled_actions(state.discrete(), ctx)
        .map_err(|stop| TimedRaceStop::Timed(TimedStop::Expansion(stop)))?
        .map_err(|_| TimedSampleStop::Step(Box::new(SampleStop::UndecidedSuccessor)))?;
    actions
        .iter()
        .flat_map(|action| &action.draws)
        .find(|draw| draw.successors.iter().any(|(taken, _)| taken == transition))
        .ok_or_else(|| TimedSampleStop::from(TimedRaceStop::StateKey))
        .and_then(|draw| {
            model
                .declared_rewards_of(transition.operation(), &draw.rewards, ctx)
                .map_err(TimedSampleStop::from)
        })
}

/// The enabled actions of a tick subject at `state`, restricted to the
/// identities its clocks enable (FSpec FR-420 "Tick subjects"), with the
/// timed steps they take; `None` at an idle tail.
pub(crate) fn tick_actions(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TickActions>, TimedSampleStop> {
    let successors = system.steps(state, ctx).map_err(TimedRaceStop::Timed)?;
    let model = system.model_system();
    let mut actions = model
        .enabled_actions(state.discrete(), ctx)
        .map_err(|stop| TimedRaceStop::Timed(TimedStop::Expansion(stop)))?
        .map_err(|_| TimedSampleStop::Step(Box::new(SampleStop::UndecidedSuccessor)))?;
    for action in &mut actions {
        for draw in &mut action.draws {
            draw.successors.retain(|(transition, _)| {
                successors
                    .iter()
                    .any(|(step, _)| step.transition() == transition)
            });
        }
    }
    actions.retain(|action| action.draws.iter().any(|draw| !draw.successors.is_empty()));
    Ok((!actions.is_empty()).then_some((actions, successors)))
}

/// A tick subject's enabled actions at a state and the timed steps its
/// clocks admit there.
pub(crate) type TickActions = (
    Vec<crate::simulation::model::Action>,
    Vec<(GuardedStep, TimedState)>,
);

/// One step of a tick subject from `state`: FR-408's scheduler draw and
/// random parameters over the identities the clocks enable, the enabled step
/// taken, the reached timed state and the time it advances. `None` at an
/// idle tail.
#[implements("FR-254-AC-6")]
fn tick_step(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    workload: &Workload,
    at: StepAt,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(SampledStep, GuardedStep, TimedState, Rational)>, TimedSampleStop> {
    let Some((actions, successors)) = tick_actions(system, state, ctx)? else {
        return Ok(None);
    };
    let model = system.model_system();
    let key = key_of(system, state, ctx)?;
    let taken = take_enabled_step(model, workload, &actions, &key, at, ctx)
        .map_err(|stop| TimedSampleStop::Step(Box::new(stop)))?;
    let TransitionId::Operation(transition) = &taken.transition else {
        return Err(TimedRaceStop::StateKey.into());
    };
    let (step, next) = successors
        .into_iter()
        .find(|(step, _)| step.transition() == transition)
        .ok_or(TimedRaceStop::TieDisabled)?;
    let advance = match system.tick_of(step.operation()) {
        Some(period) => Numbers::of(ctx).copy(period)?,
        None => Numbers::of(ctx).zero()?,
    };
    let post_state = key_of(system, &next, ctx)?;
    let sampled = SampledStep {
        transition: taken.transition,
        delay: Some(boxed(Numbers::of(ctx).zero()?, ctx)?),
        post_state,
        draws: taken.draws,
        random: taken.random,
        probability: taken.probability,
        rewards: taken.rewards,
    };
    Ok(Some((sampled, step, next, advance)))
}

struct Candidate {
    step: GuardedStep,
    delay: StorageBox<Rational>,
    delay_probability: StorageBox<Rational>,
    /// The delay draw's choice index, or `None` where it drew nothing.
    choice: Option<u32>,
    /// The tie-break draws that placed it, filled in tie order.
    ties: Vec<Draw>,
}

/// Sample and take the race at `state` (FR-253 SD-3, FR-254 SS-2).
///
/// Delays draw independently at consecutive choice indices. The workload
/// orders ties by weighted operation, then uniformly among that operation's
/// identities, without replacement.
#[implements("FR-254-AC-10")]
pub fn sample_timed_race(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    workload: &Workload,
    at: ChoicePoint,
    q: u32,
    ctx: &mut EvalContext<'_>,
) -> Result<TimedRace, TimedRaceStop> {
    let windows = system
        .scheduled_windows(state, ctx)
        .map_err(TimedRaceStop::Timed)?;
    if windows.is_empty() {
        return Ok(TimedRace {
            steps: Vec::new(),
            state: state.clone(),
            probability: boxed(Numbers::of(ctx).one()?, ctx)?,
            idle: true,
            scheduler_choice: None,
        });
    }
    let key = key_of(system, state, ctx)?;
    let mut choice = at.choice;
    let mut candidates = Vec::new();
    let mut stochastic_draws = Vec::new();
    let mut free_delays = Vec::new();
    for window in windows {
        let Some(distribution) = system.delay_law(&window) else {
            free_delays.push(window);
            continue;
        };
        if matches!(distribution, DelayDistribution::Uniform)
            && window
                .intervals
                .iter()
                .any(|interval| interval.upper().is_none())
        {
            return Err(TimedRaceStop::NotStochastic {
                state: key,
                identity: window.transition.transition().clone(),
            });
        }
        let point = ChoicePoint { choice, ..at };
        let drawn = match draw_timed_delay(distribution, &window.intervals, point, q, ctx) {
            Ok(drawn) => drawn,
            Err(TimedDelayRefusal::Stopped(stop)) => return Err(stop.into()),
            Err(TimedDelayRefusal::NoMass) => continue,
            Err(TimedDelayRefusal::NoGridPoint) => return Err(TimedRaceStop::NoGridDelay),
            Err(TimedDelayRefusal::Internal(fault)) => return Err(TimedRaceStop::Internal(fault)),
            Err(TimedDelayRefusal::UnboundedUniform | TimedDelayRefusal::GridExponent { .. }) => {
                return Err(TimedRaceStop::NotStochastic {
                    state: key,
                    identity: window.transition.transition().clone(),
                });
            }
        };
        let drew = if drawn.consumed_choice {
            let selected = choice;
            choice = choice.checked_add(1).ok_or(TimedRaceStop::DrawRange)?;
            Some(selected)
        } else {
            None
        };
        let choices = drew.into_iter().collect();
        let TimedDelayDraw {
            delay, probability, ..
        } = drawn;
        let candidate = Candidate {
            step: window.transition,
            delay,
            delay_probability: probability,
            choice: drew,
            ties: Vec::new(),
        };
        stochastic_draws.push(TimedRaceDraw {
            transition: candidate.step.transition().clone(),
            delay: candidate.delay.clone(),
            probability: candidate.delay_probability.clone(),
            choices,
        });
        candidates.push(candidate);
    }
    if !free_delays.is_empty() {
        let mut probability = Numbers::of(ctx).one()?;
        for draw in &stochastic_draws {
            probability = Numbers::of(ctx).mul(&probability, &draw.probability)?;
        }
        let probability = boxed(probability, ctx)?;
        return Ok(TimedRace {
            steps: Vec::new(),
            state: state.clone(),
            probability: probability.clone(),
            idle: false,
            scheduler_choice: Some(TimedSchedulerChoice {
                state: key,
                draws: stochastic_draws,
                free_delays,
                probability,
            }),
        });
    }
    if candidates.is_empty() {
        return Ok(TimedRace {
            steps: Vec::new(),
            state: state.clone(),
            probability: boxed(Numbers::of(ctx).one()?, ctx)?,
            idle: true,
            scheduler_choice: None,
        });
    }
    let delay_mass = candidates_probability(&candidates, ctx)?;
    // Every racer's delay draw, in the order the draws were made: the race's
    // first step consumed them all, the losers' included (FSpec FR-410).
    let mut pending: Vec<Draw> = Vec::with_capacity(candidates.len());
    for candidate in &candidates {
        pending.push(Draw {
            choice: candidate.choice,
            value: DrawValue::Delay {
                identity: candidate.step.transition().clone(),
                delay: candidate.delay.clone(),
            },
        });
    }
    // The least delay, the first of the least when several tie.
    let mut least: Option<&StorageBox<Rational>> = None;
    for candidate in &candidates {
        least = Some(match least {
            Some(held) if Numbers::of(ctx).order(held, &candidate.delay)? != Ordering::Greater => {
                held
            }
            _ => &candidate.delay,
        });
    }
    let delay = least.ok_or(TimedRaceStop::TieDisabled)?.clone();
    let mut tied: Vec<Candidate> = candidates
        .into_iter()
        .filter(|candidate| candidate.delay == delay)
        .collect();
    let mut ordered = Vec::new();
    let mut tie_factors = Vec::new();
    while !tied.is_empty() {
        let mut operations: Vec<(String, Vec<usize>)> = Vec::new();
        let mut weights: Vec<Rational> = Vec::new();
        for (index, candidate) in tied.iter().enumerate() {
            let operation = candidate.step.operation().to_owned();
            let known = operations.iter_mut().find(|(text, _)| text == &operation);
            if let Some((_, identities)) = known {
                identities.push(index);
                continue;
            }
            weights.push(workload_weight(system, workload, &operation, ctx)?);
            operations.push((operation, vec![index]));
        }
        let point = ChoicePoint { choice, ..at };
        let selected = choose(&weights, point, ctx)?;
        let (Some((_, identities)), Some(operation_weight)) =
            (operations.get(selected.index), weights.get(selected.index))
        else {
            return Err(TimedRaceStop::DrawRange);
        };
        let mut operation_total = Numbers::of(ctx).zero()?;
        for weight in &weights {
            operation_total = Numbers::of(ctx).add(&operation_total, weight)?;
        }
        let op_probability = quotient(operation_weight, &operation_total, ctx)?;
        let identity_index = if identities.len() == 1 {
            0
        } else {
            let mut identity_weights = Vec::with_capacity(identities.len());
            for _ in identities {
                identity_weights.push(Numbers::of(ctx).one()?);
            }
            let point = ChoicePoint {
                choice: choice
                    .checked_add(u32::from(selected.consumed))
                    .ok_or(TimedRaceStop::DrawRange)?,
                ..at
            };
            choose(&identity_weights, point, ctx)?.index
        };
        let index = *identities
            .get(identity_index)
            .ok_or(TimedRaceStop::DrawRange)?;
        let count = u64::try_from(identities.len()).map_err(|_| TimedRaceStop::DrawRange)?;
        let count = Numbers::of(ctx).count(count)?;
        tie_factors.push(quotient(&op_probability, &count, ctx)?);
        let identities = identities.len();
        let mut candidate = tied.remove(index);
        if selected.consumed {
            candidate.ties.push(Draw {
                choice: Some(choice),
                value: DrawValue::Item {
                    selected: u32::try_from(selected.index)
                        .map_err(|_| TimedRaceStop::DrawRange)?,
                },
            });
            choice = choice.checked_add(1).ok_or(TimedRaceStop::DrawRange)?;
        }
        if identities > 1 {
            candidate.ties.push(Draw {
                choice: Some(choice),
                value: DrawValue::Item {
                    selected: u32::try_from(identity_index)
                        .map_err(|_| TimedRaceStop::DrawRange)?,
                },
            });
            choice = choice.checked_add(1).ok_or(TimedRaceStop::DrawRange)?;
        }
        ordered.push(candidate);
    }
    for candidate in &mut ordered {
        pending.append(&mut candidate.ties);
    }
    let mut current = state.clone();
    let mut steps = Vec::new();
    for (index, (candidate, tie_factor)) in ordered.into_iter().zip(&tie_factors).enumerate() {
        let first = index == 0;
        let after_delay = if first {
            system
                .delay(&current, &delay, ctx)
                .map_err(TimedRaceStop::Timed)?
        } else {
            Some(current.clone())
        }
        .ok_or(TimedRaceStop::TieDisabled)?;
        let reached = system
            .steps(&after_delay, ctx)
            .map_err(TimedRaceStop::Timed)?
            .into_iter()
            .find(|(step, _)| step.transition() == candidate.step.transition())
            .map(|(_, next)| next);
        let Some(reached) = reached else {
            continue;
        };
        let factor = if first {
            Numbers::of(ctx).mul(&delay_mass, tie_factor)?
        } else {
            Numbers::of(ctx).copy(tie_factor)?
        };
        let step_delay = if first {
            delay.clone()
        } else {
            boxed(Numbers::of(ctx).zero()?, ctx)?
        };
        steps.push(TimedRaceStep {
            transition: candidate.step.transition().clone(),
            delay: step_delay,
            state: reached.clone(),
            probability: boxed(factor, ctx)?,
            // The race's draws go on the first step it takes.
            draws: std::mem::take(&mut pending),
            guarded: candidate.step,
        });
        current = reached;
    }
    let mut probability = Numbers::of(ctx).one()?;
    for step in &steps {
        probability = Numbers::of(ctx).mul(&probability, &step.probability)?;
    }
    Ok(TimedRace {
        steps,
        state: current,
        probability: boxed(probability, ctx)?,
        idle: false,
        scheduler_choice: None,
    })
}

struct Chosen {
    index: usize,
    consumed: bool,
}

fn choose(
    weights: &[Rational],
    at: ChoicePoint,
    ctx: &EvalContext<'_>,
) -> Result<Chosen, TimedRaceStop> {
    if weights.len() == 1 {
        return Ok(Chosen {
            index: 0,
            consumed: false,
        });
    }
    let (index, _) = weighted_choice_counted(at, weights, ctx.bounds(), ctx.builder());
    let index = index.map_err(|refusal| match refusal {
        WeightsRefusal::Stopped(stop) => TimedRaceStop::from(stop),
        _ => TimedRaceStop::DrawRange,
    })?;
    Ok(Chosen {
        index,
        consumed: true,
    })
}

/// The workload weight of `operation`, copied under the bounds of `ctx`.
pub(crate) fn workload_weight(
    system: &TimedSystem<'_, '_>,
    workload: &Workload,
    operation: &str,
    ctx: &EvalContext<'_>,
) -> Result<Rational, TimedRaceStop> {
    let (_, weight) = workload
        .operations()
        .iter()
        .find(|(candidate, _)| {
            system
                .system()
                .operation_text(candidate.declaring().clone(), candidate.name())
                == Some(operation)
        })
        .ok_or(TimedRaceStop::MissingWeight)?;
    Ok(Numbers::of(ctx).copy(weight)?)
}

fn candidates_probability(
    candidates: &[Candidate],
    ctx: &EvalContext<'_>,
) -> Result<Rational, Stop> {
    let numbers = Numbers::of(ctx);
    let mut product = numbers.one()?;
    for candidate in candidates {
        product = numbers.mul(&product, &candidate.delay_probability)?;
    }
    Ok(product)
}

/// `numerator / denominator`; a zero denominator is a workload that gives
/// the tied operations no positive weight.
fn quotient(
    numerator: &Rational,
    denominator: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<Rational, TimedRaceStop> {
    Numbers::of(ctx)
        .div(numerator, denominator)?
        .ok_or(TimedRaceStop::MissingWeight)
}
