// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-188: sampling one behaviour of a probabilistic model under a workload
//! with the `filament.simulation.sampler/v1` generator (FSpec
//! `proposals/filament-v1/definitions/simulation-sampler.md`, "Choices within a
//! step").
//!
//! Each step makes its choices in order: the operation among the enabled
//! operations by the workload's weights, in canonical operation order; the
//! scheduled identity uniformly among the operation's, in canonical
//! transition order; then one weighted choice per random parameter, in
//! declared order, over its support in canonical value order. A choice over
//! one item selects it with no digest and takes no choice index; every other
//! choice takes the step's next choice index, from 0. The step taken is the
//! one FR-187 gives for the drawn identity and vector.

use std::collections::BTreeMap;
use std::rc::Rc;

use filament_checked::model::task::Workload;
use filament_exact::{CancelCause, Identifier, Rational, Stop, StorageBox, Value};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::simulation::choice::{
    weighted_choice_counted, ChoicePoint, TotalAboveDrawRange, WeightsRefusal,
};
use crate::simulation::key::StateKey;
use crate::simulation::model::probabilistic::{
    order_key, same_rewards, same_values, sorted_by_key,
};
use crate::simulation::model::{
    Action, ModelKeyError, ModelSimState, ModelSystem, NotMarkov, TransitionId, UndefinedContract,
    BROKEN,
};
use crate::simulation::sample::is_pinned_sampler;
use crate::simulation::ExpansionFailure;
use crate::temporal::Numbers;

mod replay;
pub use replay::Departs as DrawError;
mod timed;

pub use replay::{
    replay_record, replay_timed_record, SampledDisagreement, SampledRecord, SampledReplay,
    SampledReplayRefusal, TimedRecord, TimedReplay,
};
pub use timed::{draw_timed_delay, TimedDelayDraw, TimedDelayRefusal};

/// One generator draw a sampled step consumed (FSpec FR-410 "Sampled
/// witness"): the record a replay re-derives at its choice index.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Draw {
    /// The draw's choice index within its step; `None` only for a delay that
    /// drew nothing (a one-item choice, such as a window of one point holding
    /// all its distribution's mass, or a uniform value at `q = 0`).
    pub choice: Option<u32>,
    /// What the draw selected.
    pub value: DrawValue,
}

/// What one [`Draw`] selected.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DrawValue {
    /// A racing identity's exact delay, in the model's unit (FR-254).
    Delay {
        /// The racing scheduled identity.
        identity: ModelTransition,
        /// Its drawn delay.
        delay: StorageBox<Rational>,
    },
    /// The 0-based index of the selected item in the choice's canonical
    /// order: an operation, a scheduled identity, a random value or a
    /// tie-break position (FR-188).
    Item {
        /// The selected index.
        selected: u32,
    },
}

/// How a sampled timed run ends after its last position (FSpec FR-410
/// "Sampled witness", FR-420 "Sampling timed runs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SampleEnd {
    /// The step that leaves the last position and lands after the window. It
    /// is drawn for its rewards and adds no position.
    Crossing(Box<SampledStep>),
    /// A dense idle tail enters the window before its end: any number
    /// `m >= 0` of stutter positions of the last position follow it.
    DenseIdleTail,
    /// No further position lies in the window, which is read in full.
    Complete,
    /// The run reached a time-lock before the window's end, or before its
    /// window started. It ends there with the positions it has (FSpec FR-416
    /// "How claims read a time-lock").
    TimeLock {
        /// The key of the time-locked timed state.
        state: StateKey,
        /// The exact time stamp at which the run reaches it, so a race that
        /// advances time and takes no step is recorded.
        stamp: StorageBox<Rational>,
    },
}

/// One step of a sampled behaviour (FR-188).
#[derive(Clone, Debug)]
pub struct SampledStep {
    /// The transition taken: an operation's, or the terminal stutter step.
    pub transition: TransitionId,
    /// The exact delay before this transition for a dense-time sample;
    /// `None` for the untimed sampler and terminal stutter steps (FR-254).
    pub delay: Option<StorageBox<Rational>>,
    /// The post-state's canonical key.
    pub post_state: StateKey,
    /// Every draw the step consumed, in consumption order (FSpec's sampler
    /// definition, "Choices within a step"): over a timed subject the delay
    /// draw of every identity that raced, the losers included, then the
    /// tie-break draws. A one-item choice other than a delay records none.
    pub draws: Vec<Draw>,
    /// The drawn value of each random parameter, one-item supports
    /// included, in declared order.
    pub random: StorageBox<Vec<Value>>,
    /// The exact step probability FR-187 gives the transition.
    pub probability: StorageBox<Rational>,
    /// The step's rewards: one per reward its operation declares, in
    /// ascending name order; none on the stutter step (FSpec FR-410).
    pub rewards: StorageBox<Vec<(Identifier, Value)>>,
}

impl PartialEq for SampledStep {
    fn eq(&self, other: &Self) -> bool {
        self.transition == other.transition
            && self.delay == other.delay
            && self.post_state == other.post_state
            && self.draws == other.draws
            && same_values(&self.random, &other.random)
            && self.probability == other.probability
            && same_rewards(&self.rewards, &other.rewards)
    }
}

impl Eq for SampledStep {}

/// One sampled behaviour: a start state and its steps (FR-188).
#[derive(Clone, Debug, PartialEq)]
pub struct SampledBehaviour {
    /// The trace index the behaviour was drawn at.
    pub trace: u64,
    /// The start state's canonical key.
    pub start: StateKey,
    /// One step per position after the first.
    pub steps: Vec<SampledStep>,
}

/// Why [`sample_probabilistic`] returned no behaviour (FR-188).
#[derive(Debug, PartialEq, thiserror::Error)]
pub enum SampleStop {
    /// The sampler is not `filament.simulation.sampler/v1`: FR-101's
    /// `NotSimulated::GeneratorMismatch`, before any draw.
    #[error("sampler {supplied:?} is not filament.simulation.sampler/v1")]
    GeneratorMismatch {
        /// The sampler supplied.
        supplied: DefinitionRef,
    },
    /// A state's expansion stopped.
    #[error("the expansion stopped: {0:?}")]
    Expansion(ExpansionFailure),
    /// The drawn identity and vector give no post-state or several.
    #[error("the drawn step is not Markov: {0:?}")]
    NotMarkov(NotMarkov),
    /// A contract conjunction was undecided during a sampled step (FR-187);
    /// FR-189 settles it as an undecided successor.
    #[error("a contract conjunction was undecided during a sampled step")]
    UndecidedSuccessor,
    /// A contract conjunction, a precondition guard included, had no value
    /// at a state the walk expanded (ADR-018 UE-6): the walk is refuted, not
    /// undecided.
    #[error("a contract conjunction was undefined during a sampled step: {0:?}")]
    UndefinedContract(UndefinedContract),
    /// A choice's scaled total exceeds `2^256`.
    #[error(transparent)]
    TotalAboveDrawRange(TotalAboveDrawRange),
    /// The cancellation handle was cancelled (FR-276).
    #[error("cancelled: {0:?}")]
    Cancelled(CancelCause),
}

impl From<ExpansionFailure> for SampleStop {
    fn from(stop: ExpansionFailure) -> Self {
        Self::Expansion(stop)
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for SampleStop {
    fn from(record: fsl_foundation::stop_record::StopRecord) -> Self {
        Self::Expansion(ExpansionFailure::Stopped(record))
    }
}

/// A kernel stop ends the sample as that stop: a cancellation or deadline
/// with its cause, any other stop carried by the expansion stop.
impl From<Stop> for SampleStop {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Cancelled { cause } => Self::Cancelled(cause),
            other => Self::Expansion(ExpansionFailure::from_stop(other)),
        }
    }
}

/// A model key refusal met while sampling: a kernel stop stays the stop;
/// any other refusal breaks an invariant of the admitted model.
fn key_stop(error: ModelKeyError) -> SampleStop {
    match error {
        ModelKeyError::Stopped(stop) => stop.into(),
        ModelKeyError::KernelFailure(failure) => failure.0.into(),
        _ => broken(),
    }
}

/// `value` held in a storage box reserved under the bounds of `ctx`.
pub(crate) fn held<T>(value: T, ctx: &EvalContext<'_>) -> Result<StorageBox<T>, Stop> {
    StorageBox::admitted(value, ctx.bounds(), ctx.builder())
}

/// Bounded copies of `values` under the bounds of `ctx`.
pub(crate) fn copied_values(values: &[Value], ctx: &EvalContext<'_>) -> Result<Vec<Value>, Stop> {
    let mut copies = Vec::new();
    copies
        .try_reserve_exact(values.len())
        .map_err(|_| allocation_stop::<Value>(values.len()))?;
    for value in values {
        copies.push(value.checked_copy(ctx.bounds(), ctx.builder())?);
    }
    Ok(copies)
}

/// The physical stop of a refused buffer of `count` items of `T`.
fn allocation_stop<T>(count: usize) -> Stop {
    Stop::Physical(filament_exact::PhysicalStop::Allocation {
        requested_bytes: count.saturating_mul(std::mem::size_of::<T>()),
    })
}

/// The exact probability FR-187 gives a step: the operation's `weight` share
/// of `total`, over its `identities` enabled scheduled identities, times the
/// drawn vector's `drawn` probability; `None` for a zero total.
pub(crate) fn step_probability(
    weight: &Rational,
    total: &Rational,
    identities: usize,
    drawn: &Rational,
    numbers: &Numbers<'_>,
) -> Result<Option<Rational>, Stop> {
    let count = numbers.count(filament_exact::length_amount(identities))?;
    let Some(share) = numbers.div(weight, total)? else {
        return Ok(None);
    };
    let Some(share) = numbers.div(&share, &count)? else {
        return Ok(None);
    };
    numbers.mul(&share, drawn).map(Some)
}

/// The sum of `weights`.
pub(crate) fn total_weight(weights: &[Rational], numbers: &Numbers<'_>) -> Result<Rational, Stop> {
    let mut total = numbers.zero()?;
    for weight in weights {
        total = numbers.add(&total, weight)?;
    }
    Ok(total)
}

/// `runtime_invariant`/`established-invariant-broken`: the sampler read a
/// structure FR-187 built that broke its own invariant.
fn broken() -> SampleStop {
    SampleStop::Expansion(ExpansionFailure::fault(BROKEN))
}

/// A weighted item draw refused by its weights or canonical record range.
pub(crate) enum ItemDrawRefusal {
    Weights(WeightsRefusal),
    SelectedIndex,
    ChoiceIndex,
}

impl ItemDrawRefusal {
    fn sample_stop(self) -> SampleStop {
        match self {
            Self::Weights(WeightsRefusal::TotalAboveDrawRange(total)) => {
                SampleStop::TotalAboveDrawRange(total)
            }
            Self::Weights(WeightsRefusal::Stopped(stop)) => SampleStop::from(stop),
            Self::Weights(WeightsRefusal::Empty | WeightsRefusal::NotPositive { .. })
            | Self::SelectedIndex
            | Self::ChoiceIndex => broken(),
        }
    }
}

/// Derive one item and its record from the current choice point. A
/// singleton consumes neither a choice index nor a digest. For any other
/// choice the cursor advances only after the draw and its record fit.
#[implements("FR-188-AC-3", "FR-188-AC-4", "FR-193-AC-7")]
pub(crate) fn draw_item(
    at: &mut ChoicePoint,
    weights: &[Rational],
    ctx: &EvalContext<'_>,
) -> (Result<(usize, Option<Draw>), ItemDrawRefusal>, u64) {
    if weights.len() == 1 {
        return (Ok((0, None)), 0);
    }
    let (index, digests) = weighted_choice_counted(*at, weights, ctx.bounds(), ctx.builder());
    let drawn = index.map_err(ItemDrawRefusal::Weights).and_then(|index| {
        let selected = u32::try_from(index).map_err(|_| ItemDrawRefusal::SelectedIndex)?;
        let choice = at.choice;
        at.choice = choice.checked_add(1).ok_or(ItemDrawRefusal::ChoiceIndex)?;
        let record = Draw {
            choice: Some(choice),
            value: DrawValue::Item { selected },
        };
        Ok((index, Some(record)))
    });
    (drawn, digests)
}

/// The draws of one step: its seed, trace and step, the next choice index,
/// the draws recorded and the digests computed.
struct StepDraws {
    at: ChoicePoint,
    draws: Vec<Draw>,
    digests: u64,
}

impl StepDraws {
    fn new(at: StepAt) -> Self {
        Self {
            at: ChoicePoint {
                seed: at.seed,
                trace: at.trace,
                step: at.step,
                choice: 0,
            },
            draws: Vec::new(),
            digests: 0,
        }
    }

    /// The index `weights` selects: 0 with no digest for one item; otherwise
    /// a draw at the next choice index, recorded.
    #[allow(
        clippy::result_large_err,
        reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
    )]
    fn choose(&mut self, weights: &[Rational], ctx: &EvalContext<'_>) -> Result<usize, SampleStop> {
        let (selected, digests) = draw_item(&mut self.at, weights, ctx);
        self.digests = self.digests.saturating_add(digests);
        let (index, record) = selected.map_err(ItemDrawRefusal::sample_stop)?;
        self.draws.extend(record);
        Ok(index)
    }
}

/// A single step's weighted choices. Exhaustive expansion takes no draw source.
pub struct ChoiceSource<'a>(ChoiceInput<'a>);

enum ChoiceInput<'a> {
    Seeded(StepDraws),
    Recorded(replay::RecordedDraws<'a>),
}

impl<'a> ChoiceSource<'a> {
    /// Start an ordinary seeded step at choice zero.
    pub fn seeded(at: StepAt) -> Self {
        Self(ChoiceInput::Seeded(StepDraws::new(at)))
    }

    /// Check supplied draws starting at the exact choice point in this step.
    pub fn recorded(at: ChoicePoint, draws: &'a [Draw]) -> Self {
        Self(ChoiceInput::Recorded(replay::RecordedDraws::new(at, draws)))
    }

    /// Select in canonical order. Singleton alternatives consume no draw.
    #[implements("FR-188-AC-4", "FR-193-AC-7")]
    pub fn choose(
        &mut self,
        weights: &[Rational],
        ctx: &EvalContext<'_>,
    ) -> Result<usize, DrawError> {
        // The internal sampler only receives admitted weights. Public callers
        // can also supply a singleton, which skips the weighted sampler entirely.
        if let [weight] = weights {
            if weight.is_zero() || weight.numerator().is_negative() {
                return Err(
                    ItemDrawRefusal::Weights(WeightsRefusal::NotPositive { index: 0 })
                        .sample_stop()
                        .into(),
                );
            }
            ctx.bounds().poll().map_err(DrawError::from)?;
        }
        match &mut self.0 {
            ChoiceInput::Seeded(source) => source.choose(weights, ctx).map_err(Into::into),
            ChoiceInput::Recorded(source) => source.choose(weights, ctx),
        }
    }

    /// Return the newly generated record, or reject unused supplied draws.
    pub fn finish(self) -> Result<Vec<Draw>, DrawError> {
        match self.0 {
            ChoiceInput::Seeded(source) => Ok(source.draws),
            ChoiceInput::Recorded(source) => match source.excess() {
                Some(mismatch) => Err(DrawError::Parity(mismatch)),
                None => Ok(Vec::new()),
            },
        }
    }
}

/// [`sample_probabilistic`]'s inputs other than the system.
pub(crate) struct Sampling<'r> {
    pub(crate) workload: &'r Workload,
    pub(crate) start: &'r ModelSimState,
    pub(crate) sampler: &'r DefinitionRef,
    pub(crate) seed: u64,
    pub(crate) trace: u64,
    pub(crate) positions: u64,
}

/// [`sample_probabilistic`], with how many draw digests the run computed.
pub(crate) fn sample_counted(
    system: &ModelSystem<'_>,
    request: &Sampling<'_>,
    ctx: &mut EvalContext<'_>,
) -> (Result<SampledBehaviour, SampleStop>, u64) {
    let mut sampler = match ProbabilisticSampler::new(system, request.workload, request.sampler) {
        Ok(sampler) => sampler,
        Err(stop) => return (Err(stop), 0),
    };
    let result = sample(&mut sampler, request, ctx);
    (result, sampler.digests)
}

#[allow(
    clippy::result_large_err,
    reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
)]
fn sample(
    sampler: &mut ProbabilisticSampler<'_, '_>,
    request: &Sampling<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<SampledBehaviour, SampleStop> {
    // A handle cancelled before the sample starts stops it with its cause,
    // before the start position is expanded (FR-276).
    if let Some(cause) = ctx.bounds().cancel().cause() {
        return Err(SampleStop::Cancelled(cause));
    }
    let mut current = sampler.position(request.start.clone(), ctx)?;
    let start = current.key.clone();
    let mut steps = Vec::new();
    for step in 0..request.positions.saturating_sub(1) {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return Err(SampleStop::Cancelled(cause));
        }
        let at = StepAt {
            seed: request.seed,
            trace: request.trace,
            step,
        };
        let (post, sampled) = sampler.step(&current, at, &mut *ctx)?;
        current = post;
        steps.push(sampled);
    }
    Ok(SampledBehaviour {
        trace: request.trace,
        start,
        steps,
    })
}

/// Where a step of a sampled behaviour draws (FR-188): the run's seed, the
/// behaviour's trace index and the step's 0-based index.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StepAt {
    /// The run's seed.
    pub seed: u64,
    /// The behaviour's trace index.
    pub trace: u64,
    /// The step's index: the step from position `step` to `step + 1`.
    pub step: u64,
}

/// One position of a sampled behaviour: its state and that state's
/// canonical state key. Two positions are equal when their keys are.
#[derive(Clone, Debug)]
pub struct SampledPosition {
    state: ModelSimState,
    key: StateKey,
}

impl PartialEq for SampledPosition {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Eq for SampledPosition {}

impl SampledPosition {
    /// The position's state.
    pub fn state(&self) -> &ModelSimState {
        &self.state
    }

    /// The state's canonical key: two positions hold the same
    /// state exactly when their keys are equal.
    pub fn key(&self) -> &StateKey {
        &self.key
    }
}

/// FR-188's sampler over one system and workload, one step at a time
/// (FR-189, FR-190: a caller that evaluates a claim position by position
/// draws only the steps it reads). It keeps each state's enabled actions,
/// keyed by state key, so a run that revisits a state expands it once; a
/// step is a function of the system, the workload, the position and its
/// [`StepAt`] alone, as [`sample_probabilistic`]'s are.
pub struct ProbabilisticSampler<'s, 'a> {
    system: &'s ModelSystem<'a>,
    workload: &'s Workload,
    /// Each state's enabled actions, or that a contract conjunction was
    /// undecided there, by state key. It grows with the states a run visits;
    /// no FR-191 budget bounds it, a known memory cost over a large
    /// reachable space.
    actions: BTreeMap<StateKey, Result<Rc<[Action]>, Option<UndefinedContract>>>,
    /// The draw digests computed.
    digests: u64,
}

impl<'s, 'a> ProbabilisticSampler<'s, 'a> {
    /// A sampler of `system` under `workload` with the generator `sampler`
    /// names.
    ///
    /// # Errors
    ///
    /// [`SampleStop::GeneratorMismatch`] for a sampler other than
    /// `filament.simulation.sampler/v1`, before any draw.
    #[allow(
        clippy::result_large_err,
        reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
    )]
    pub fn new(
        system: &'s ModelSystem<'a>,
        workload: &'s Workload,
        sampler: &DefinitionRef,
    ) -> Result<Self, SampleStop> {
        if !is_pinned_sampler(sampler) {
            return Err(SampleStop::GeneratorMismatch {
                supplied: sampler.clone(),
            });
        }
        Ok(Self {
            system,
            workload,
            actions: BTreeMap::new(),
            digests: 0,
        })
    }

    /// `state` as a position of a behaviour.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when the state's
    /// key does not encode.
    #[allow(
        clippy::result_large_err,
        reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
    )]
    pub fn position(
        &self,
        state: ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<SampledPosition, SampleStop> {
        state.required_anchor()?;
        let key = self
            .system
            .canonical_state_key(&state, ctx)
            .map_err(|error| match error {
                crate::simulation::StateKeyError::Stopped(stop) => {
                    SampleStop::Expansion(crate::simulation::ExpansionFailure::Stopped(stop))
                }
                crate::simulation::StateKeyError::Encoding(_) => broken(),
                crate::simulation::StateKeyError::NotAStop(stop) => {
                    SampleStop::Expansion(crate::simulation::ExpansionFailure::from_stop(stop.0))
                }
            })?;
        Ok(SampledPosition { state, key })
    }

    /// `from`'s enabled actions, expanded once per state key.
    #[implements("FR-189-AC-21")]
    #[allow(
        clippy::result_large_err,
        reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
    )]
    fn actions(
        &mut self,
        from: &SampledPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Rc<[Action]>, SampleStop> {
        let actions = match self.actions.get(&from.key) {
            Some(known) => known.clone(),
            None => {
                let actions = self
                    .system
                    .enabled_actions(&from.state, ctx)?
                    .map(Rc::from)
                    .map_err(|undecided| undecided.undefined);
                self.actions.insert(from.key.clone(), actions.clone());
                actions
            }
        };
        actions.map_err(|undefined| match undefined {
            Some(contract) => SampleStop::UndefinedContract(contract),
            None => SampleStop::UndecidedSuccessor,
        })
    }

    /// Whether `from` is terminal: no action is enabled there, so its step
    /// is the stutter step (ADR-018 SM-4).
    ///
    /// # Errors
    ///
    /// As [`Self::step`]: an expansion stop, or `UndecidedSuccessor` when a
    /// contract conjunction is undecided at the state.
    #[allow(
        clippy::result_large_err,
        reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
    )]
    pub fn is_terminal(
        &mut self,
        from: &SampledPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, SampleStop> {
        Ok(self.actions(from, ctx)?.is_empty())
    }

    /// The step from `from` that the draws at `at` select, and the position
    /// it reaches. A terminal state takes the stutter step (ADR-018 SM-4).
    ///
    /// # Errors
    ///
    /// As [`sample_probabilistic`], but for `GeneratorMismatch` and
    /// `Cancelled`.
    #[allow(
        clippy::result_large_err,
        reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
    )]
    pub fn step(
        &mut self,
        from: &SampledPosition,
        at: StepAt,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(SampledPosition, SampledStep), SampleStop> {
        let actions = self.actions(from, ctx)?;
        if actions.is_empty() {
            let ctx = &*ctx;
            return Ok((
                from.clone(),
                SampledStep {
                    transition: TransitionId::Stutter,
                    delay: None,
                    post_state: from.key.clone(),
                    draws: Vec::new(),
                    random: held(Vec::new(), ctx)?,
                    probability: held(Numbers::of(ctx).one()?, ctx)?,
                    rewards: held(Vec::new(), ctx)?,
                },
            ));
        }
        let mut draws = StepDraws::new(at);
        let taken = take_step(
            self.system,
            self.workload,
            &actions,
            &from.key,
            &mut draws,
            ctx,
        );
        self.digests = self.digests.saturating_add(draws.digests);
        let taken = taken?;
        let position = self.position(taken.post, ctx)?;
        let sampled = SampledStep {
            transition: taken.transition,
            delay: None,
            post_state: position.key.clone(),
            draws: draws.draws,
            random: taken.random,
            probability: taken.probability,
            rewards: taken.rewards,
        };
        Ok((position, sampled))
    }
}

/// A step [`take_step`] selected, before its post-state is keyed.
struct Taken {
    post: ModelSimState,
    transition: TransitionId,
    random: StorageBox<Vec<Value>>,
    probability: StorageBox<Rational>,
    rewards: StorageBox<Vec<(Identifier, Value)>>,
}

/// The step [`take_step`] selects at `at`, with the draws it consumed.
pub(crate) struct DrawnStep {
    pub(crate) transition: TransitionId,
    pub(crate) draws: Vec<Draw>,
    pub(crate) random: StorageBox<Vec<Value>>,
    pub(crate) probability: StorageBox<Rational>,
    pub(crate) rewards: StorageBox<Vec<(Identifier, Value)>>,
}

/// FR-408's step among `actions` at `at`, for a caller that has already
/// restricted them to what its state enables (a tick subject's clocks).
#[allow(
    clippy::result_large_err,
    reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
)]
pub(crate) fn take_enabled_step(
    system: &ModelSystem<'_>,
    workload: &Workload,
    actions: &[Action],
    state: &StateKey,
    at: StepAt,
    ctx: &EvalContext<'_>,
) -> Result<DrawnStep, SampleStop> {
    let mut draws = StepDraws::new(at);
    let taken = take_step(system, workload, actions, state, &mut draws, ctx)?;
    Ok(DrawnStep {
        transition: taken.transition,
        draws: draws.draws,
        random: taken.random,
        probability: taken.probability,
        rewards: taken.rewards,
    })
}

/// The step `draws` selects among `actions`, the enabled actions of the
/// state whose canonical key is `state`.
#[allow(
    clippy::result_large_err,
    reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
)]
fn take_step(
    system: &ModelSystem<'_>,
    workload: &Workload,
    actions: &[Action],
    state: &StateKey,
    draws: &mut StepDraws,
    ctx: &EvalContext<'_>,
) -> Result<Taken, SampleStop> {
    let numbers = Numbers::of(ctx);
    // The enabled operations in canonical operation order (ascending
    // declaration identity text), each with its weight and its actions in
    // canonical transition order.
    let mut texts: Vec<&str> = system
        .operations()
        .into_iter()
        .map(|(_, _, text)| text)
        .collect();
    texts.sort_unstable();
    texts.dedup();
    let mut operations: Vec<(&str, Vec<&Action>)> = Vec::new();
    let mut weights: Vec<Rational> = Vec::new();
    for text in texts {
        let enabled: Vec<&Action> = actions
            .iter()
            .filter(|action| action.identity.operation == text)
            .collect();
        if !enabled.is_empty() {
            weights.push(system.weight_of(workload, text, ctx)?);
            operations.push((text, enabled));
        }
    }
    // FR-187: an operation of weight 0 takes no part while another has a
    // positive one, as in `weighted_steps`.
    let drawn = crate::simulation::model::draw_weights(weights.iter(), ctx)?;
    let (operations, weights): (Vec<_>, Vec<_>) = operations
        .into_iter()
        .zip(drawn)
        .filter_map(|(operation, weight)| Some((operation, weight?)))
        .unzip();
    let total = total_weight(&weights, &numbers)?;
    let selected = draws.choose(&weights, ctx)?;
    let ((operation, enabled), weight) = operations
        .get(selected)
        .zip(weights.get(selected))
        .ok_or_else(broken)?;
    let mut unit = Vec::with_capacity(enabled.len());
    for _ in 0..enabled.len() {
        unit.push(numbers.one()?);
    }
    let action = enabled.get(draws.choose(&unit, ctx)?).ok_or_else(broken)?;

    let mut random = Vec::new();
    for support in system.random_of_text(operation) {
        let items = sorted_by_key(
            support.items.iter().collect(),
            |item| order_key(item.value, system.typing(), ctx),
            ctx,
        )?;
        let mut weights = Vec::with_capacity(items.len());
        for item in &items {
            weights.push(numbers.copy(item.weight)?);
        }
        let item = items.get(draws.choose(&weights, ctx)?).ok_or_else(broken)?;
        random.push(item.value.checked_copy(ctx.bounds(), ctx.builder())?);
    }
    let draw = action
        .draws
        .iter()
        .find(|draw| same_values(&draw.random, &random))
        .ok_or_else(broken)?;
    let [(transition, post)] = draw.successors.as_slice() else {
        return Err(SampleStop::NotMarkov(NotMarkov {
            state: state.clone(),
            transition: system
                .clone_scheduled_identity_with_budget(
                    &action.identity,
                    system.identity_limits(),
                    ctx,
                )
                .map_err(key_stop)?,
            drawn_transition: draw.transition.clone(),
            random,
            post_states: u64::try_from(draw.successors.len())
                .expect("supported targets have at most 64-bit usize"),
            post_state_examples: system.not_markov_post_keys(draw, ctx)?,
        }));
    };
    let probability = step_probability(weight, &total, enabled.len(), &draw.probability, &numbers)?
        .ok_or_else(broken)?;
    Ok(Taken {
        post: post.clone(),
        transition: TransitionId::Operation(transition.clone()),
        random: held(copied_values(&draw.random, ctx)?, ctx)?,
        probability: held(probability, ctx)?,
        rewards: held(
            system.declared_rewards_of(operation, &draw.rewards, ctx)?,
            ctx,
        )?,
    })
}

/// FR-188: sample one behaviour of `system` under `workload` from `start`,
/// with no draw selecting the start, over `positions` positions (so
/// `positions − 1` steps), drawing at trace index `trace` under `seed` with
/// the generator `sampler` names. A terminal state continues on stutter
/// steps (ADR-018 SM-4). The behaviour is a function of the system, the
/// workload, the start, the seed, the trace index and the number of
/// positions.
///
/// # Errors
///
/// [`SampleStop::GeneratorMismatch`] for a sampler other than
/// `filament.simulation.sampler/v1`, before any draw;
/// [`SampleStop::Expansion`] when a state's expansion stops;
/// [`SampleStop::UndecidedSuccessor`] when a contract conjunction of a
/// state's expansion is undecided; [`SampleStop::NotMarkov`] when the
/// drawn identity and vector give no post-state or several; [`SampleStop::TotalAboveDrawRange`] when a
/// choice's scaled total exceeds `2^256`; [`SampleStop::Cancelled`] when
/// `cancel` is cancelled, checked before each step.
#[allow(
    clippy::too_many_arguments,
    clippy::result_large_err,
    reason = "FR-188 pins this exact signature and SampleStop::NotMarkov(NotMarkov)"
)]
pub fn sample_probabilistic(
    system: &ModelSystem<'_>,
    workload: &Workload,
    start: &ModelSimState,
    sampler: &DefinitionRef,
    seed: u64,
    trace: u64,
    positions: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<SampledBehaviour, SampleStop> {
    sample_counted(
        system,
        &Sampling {
            workload,
            start,
            sampler,
            seed,
            trace,
            positions,
        },
        ctx,
    )
    .0
}

#[cfg(test)]
pub(crate) mod world;

#[cfg(test)]
mod tests;
