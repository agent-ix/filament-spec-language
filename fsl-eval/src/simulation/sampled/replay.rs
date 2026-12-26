// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-193 "Replay" (ADR-024 SV-8, FSpec FR-410 "Witness replay"): the record
//! checker of a sampled behaviour. Each recorded random value must lie in its
//! parameter's support; each recorded draw, re-derived at its recorded choice
//! index from the seed, the trace index and the step, must give the recorded
//! item; the draws must be the ones the step consumes, in that order; and the
//! step they select, applied to the replayed state, must give the recorded
//! post-state key, random values, probability and rewards.
//!
//! The checker never runs the sampler's step procedure: it walks the
//! recorded steps from the start state and applies the one-draw derivation of
//! [`weighted_choice_counted`] in its own code, so a fault in the sampler's
//! choice allocation is caught here rather than reproduced (FSpec FR-410,
//! FSL FR-1051).

use filament_checked::model::task::Workload;
use filament_exact::{Identifier, Rational, Stop, StorageBox, Value};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::implements;

use super::{Draw, DrawValue, SampleStop, SampledPosition, SampledStep, StepAt};
use crate::context::EvalContext;
use crate::simulation::choice::{weighted_choice_counted, ChoicePoint, WeightsRefusal};
use crate::simulation::key::StateKey;
use crate::simulation::model::probabilistic::{order_key, same_value, same_values, sorted_by_key};
use crate::simulation::model::{
    draw_weights, Action, ModelSimState, ModelSystem, NotMarkov, TimedStop, TransitionId,
};
use crate::simulation::sample::is_pinned_sampler;
use crate::temporal::Numbers;

mod timed;

pub use timed::{replay_timed_record, TimedRecord, TimedReplay};

/// `invalid_runtime_input`/`invalid-value`: a recorded value outside its
/// support, or a recorded step no sample takes (FR-193).
const INVALID_VALUE: CatalogCode = CatalogCode::new("invalid_runtime_input", "invalid-value");

/// A recorded sampled behaviour, as a witness keeps it (FR-193).
#[derive(Clone, Copy, Debug)]
pub struct SampledRecord<'a> {
    /// The trace index it was drawn at.
    pub trace: u64,
    /// Its steps, one per position after the first.
    pub steps: &'a [SampledStep],
    /// The recorded product of the steps' probabilities.
    pub path_probability: &'a Rational,
}

/// Where a replayed record departs from what it records (FR-193, FSpec
/// FR-410 "Witness replay"): one parity type for untimed and timed records.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SampledDisagreement {
    /// A recorded draw of the step at this 0-based index is not the draw the
    /// step consumes: re-derived at its choice index it selects another item
    /// or delay, it takes another choice index or names another racing
    /// identity, or the record lacks it or has it in excess.
    Draw {
        /// The step's index; a crossing step has the index of the position
        /// it would reach.
        step: u64,
        /// The choice index of the first draw that disagrees: the recorded
        /// draw's own, or, where the record lacks a draw the step consumes,
        /// the index that draw takes; `None` for a delay that draws nothing.
        choice: Option<u32>,
    },
    /// The step at this 0-based index draws as recorded, and the step the
    /// draws select differs from the recorded one: its transition, delay,
    /// post-state key, drawn values, probability or a reward value.
    Step {
        /// The step's index.
        step: u64,
    },
    /// Every step agrees, and the run ends otherwise than recorded: another
    /// run end, a step the record has after the replayed run ends, or a step
    /// the replayed run takes that the record lacks.
    End,
    /// Every step agrees, and the recorded path probability is not their
    /// product.
    PathProbability {
        /// The product of the recomputed step probabilities.
        recomputed: StorageBox<Rational>,
    },
}

/// What a recorded sampled behaviour replays to (FR-193).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SampledReplay {
    /// Every check agrees: the positions the replay of the record reaches,
    /// the start first, on which the claim is read.
    Reproduced(Vec<SampledPosition>),
    /// A recomputed draw, step or the path probability disagrees.
    Disagrees(SampledDisagreement),
}

/// Why a recorded sampled behaviour is refused before it settles (FR-193).
#[derive(Debug, thiserror::Error)]
pub enum SampledReplayRefusal {
    /// A recorded random value lies outside its parameter's support.
    #[error("step {step} drew a value outside the support of random parameter {parameter}")]
    OutsideSupport {
        /// The step's 0-based index.
        step: u64,
        /// The random parameter's index, in declared order.
        parameter: u32,
    },
    /// A recorded delay of a racing identity lies outside its window or its
    /// law's support at the replayed timed state.
    #[error("step {step} records a delay outside the window or support of a racing identity")]
    DelayOutsideSupport {
        /// The step's 0-based index.
        step: u64,
    },
    /// The replayed race at this step is one no sample takes: a free delay
    /// races, a law has no draw in its window, or the least delay is not
    /// admissible.
    #[error("step {step} replays a race no sample takes")]
    NotAdmitted {
        /// The step's 0-based index.
        step: u64,
    },
    /// A record of a timed run has no run end.
    #[error("the timed record has no run end")]
    MissingEnd,
    /// The step's recorded rewards are not one entry per reward of the
    /// replayed step, each name once, in bytewise name order.
    #[error("step {step} records a reward list that is not one entry per reward in name order")]
    Rewards {
        /// The step's 0-based index.
        step: u64,
    },
    /// The replayed step stopped: a `TotalAboveDrawRange` among them, since
    /// no sample takes such a step.
    #[error(transparent)]
    Sample(Box<SampleStop>),
    /// The timed subject stopped while the replayed state was read.
    #[error("the timed subject stopped: {0:?}")]
    Timed(TimedStop),
}

impl SampledReplayRefusal {
    /// The catalog code of a refusal FR-193 names: `invalid_runtime_input`/
    /// `invalid-value` for a value or delay outside its support, a race no
    /// sample takes, a timed record with no end, a malformed reward list and
    /// a `TotalAboveDrawRange`;
    /// `None` for a stop whose code is its own.
    pub fn catalog_code(&self) -> Option<CatalogCode> {
        match self {
            Self::OutsideSupport { .. }
            | Self::DelayOutsideSupport { .. }
            | Self::NotAdmitted { .. }
            | Self::MissingEnd
            | Self::Rewards { .. } => Some(INVALID_VALUE),
            Self::Sample(stop) => match **stop {
                SampleStop::TotalAboveDrawRange(_) => Some(INVALID_VALUE),
                SampleStop::GeneratorMismatch { .. }
                | SampleStop::Expansion(_)
                | SampleStop::NotMarkov(_)
                | SampleStop::UndecidedSuccessor
                | SampleStop::UndefinedContract(_)
                | SampleStop::Cancelled(_) => None,
            },
            Self::Timed(_) => None,
        }
    }
}

impl From<SampleStop> for SampledReplayRefusal {
    fn from(stop: SampleStop) -> Self {
        Self::Sample(Box::new(stop))
    }
}

/// How a replayed step departs from its record: a parity, or a refusal.
pub(crate) enum Departs {
    Parity(SampledDisagreement),
    Refused(SampledReplayRefusal),
}

impl From<SampledReplayRefusal> for Departs {
    fn from(refusal: SampledReplayRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<SampleStop> for Departs {
    fn from(stop: SampleStop) -> Self {
        Self::Refused(stop.into())
    }
}

impl From<crate::simulation::expansion::ExpansionFailure> for Departs {
    fn from(stop: crate::simulation::expansion::ExpansionFailure) -> Self {
        Self::Refused(SampleStop::Expansion(stop).into())
    }
}

impl From<Stop> for Departs {
    fn from(stop: Stop) -> Self {
        Self::Refused(SampleStop::from(stop).into())
    }
}

/// `runtime_invariant`/`established-invariant-broken`: a structure FR-187
/// built broke its own invariant.
fn broken() -> Departs {
    Departs::Refused(super::broken().into())
}

/// A sampled position's key error: a kernel stop ends the replay as an
/// expansion stop; a position with no canonical key is a broken invariant.
fn key_departs(error: crate::simulation::StateKeyError) -> Departs {
    match error {
        crate::simulation::StateKeyError::Stopped(stop) => {
            crate::simulation::expansion::ExpansionFailure::Stopped(stop).into()
        }
        crate::simulation::StateKeyError::Encoding(_) => broken(),
        crate::simulation::StateKeyError::NotAStop(stop) => {
            crate::simulation::ExpansionFailure::from_stop(stop.0).into()
        }
    }
}

/// The first position where `recorded` and `expected` draws differ, as a
/// draw disagreement at `step`.
pub(crate) fn draw_difference(
    step: u64,
    recorded: &[Draw],
    expected: &[Draw],
) -> Option<SampledDisagreement> {
    let at = |choice| SampledDisagreement::Draw { step, choice };
    let mut recorded = recorded.iter();
    let mut expected = expected.iter();
    loop {
        match (recorded.next(), expected.next()) {
            (None, None) => return None,
            (Some(recorded), Some(expected)) if recorded == expected => {}
            (Some(recorded), _) => return Some(at(recorded.choice)),
            (None, Some(expected)) => return Some(at(expected.choice)),
        }
    }
}

/// The recorded draws of one step, read in consumption order while the
/// checker derives each choice the step makes (FR-188, FSpec's sampler
/// definition "Choices within a step").
pub(crate) struct RecordedDraws<'r> {
    at: ChoicePoint,
    draws: &'r [Draw],
    next: usize,
}

impl<'r> RecordedDraws<'r> {
    /// The draws `draws` of the step at `at`, the first taking choice index
    /// `at.choice`.
    pub(crate) fn new(at: ChoicePoint, draws: &'r [Draw]) -> Self {
        Self { at, draws, next: 0 }
    }

    /// The step's index.
    fn step(&self) -> u64 {
        self.at.step
    }

    /// The item of `weights` the step's next choice selects: item 0 of a
    /// one-item choice, which draws nothing; otherwise the next recorded
    /// draw, which must be an item draw at the next choice index whose item
    /// is the one [`weighted_choice_counted`] derives there.
    pub(crate) fn choose(
        &mut self,
        weights: &[Rational],
        ctx: &EvalContext<'_>,
    ) -> Result<usize, Departs> {
        if weights.len() == 1 {
            return Ok(0);
        }
        let choice = self.at.choice;
        let step = self.step();
        let disagrees = |choice| Departs::Parity(SampledDisagreement::Draw { step, choice });
        let Some(draw) = self.draws.get(self.next) else {
            return Err(disagrees(Some(choice)));
        };
        let DrawValue::Item { selected } = draw.value else {
            return Err(disagrees(draw.choice));
        };
        if draw.choice != Some(choice) {
            return Err(disagrees(draw.choice));
        }
        let (derived, _) = weighted_choice_counted(self.at, weights, ctx.bounds(), ctx.builder());
        let derived = derived.map_err(|refusal| match refusal {
            WeightsRefusal::TotalAboveDrawRange(total) => {
                Departs::from(SampleStop::TotalAboveDrawRange(total))
            }
            WeightsRefusal::Stopped(stop) => Departs::from(stop),
            WeightsRefusal::Empty | WeightsRefusal::NotPositive { .. } => broken(),
        })?;
        if u32::try_from(derived).ok() != Some(selected) {
            return Err(disagrees(Some(choice)));
        }
        self.next += 1;
        self.at.choice = choice.checked_add(1).ok_or_else(broken)?;
        Ok(derived)
    }

    /// A recorded draw past the ones the step consumed, if any.
    pub(crate) fn excess(&self) -> Option<SampledDisagreement> {
        self.draws
            .get(self.next)
            .map(|draw| SampledDisagreement::Draw {
                step: self.step(),
                choice: draw.choice,
            })
    }
}

/// The step a record's draws select among a state's enabled actions, before
/// its post-state is keyed.
pub(crate) struct CheckedStep {
    pub(crate) transition: TransitionId,
    pub(crate) post: ModelSimState,
    pub(crate) random: Vec<Value>,
    pub(crate) probability: Rational,
    pub(crate) rewards: Vec<(Identifier, Value)>,
}

/// FR-408's untimed step among `actions`, the enabled actions of the state
/// keyed `state`, selected by `recorded`'s draws at `at`: each choice of the
/// step (the operation by the workload's weights, the scheduled identity
/// uniformly, each random parameter by its support's weights) is checked
/// against the next recorded draw as it is made, and no recorded draw may be
/// left over. The step's other members are not compared here.
#[implements("FR-187-AC-5", "FR-193-AC-2")]
pub(crate) fn drawn_step(
    system: &ModelSystem<'_>,
    workload: &Workload,
    actions: &[Action],
    state: &StateKey,
    at: StepAt,
    recorded: &SampledStep,
    ctx: &EvalContext<'_>,
) -> Result<CheckedStep, Departs> {
    let numbers = Numbers::of(ctx);
    let mut draws = RecordedDraws::new(
        ChoicePoint {
            seed: at.seed,
            trace: at.trace,
            step: at.step,
            choice: 0,
        },
        &recorded.draws,
    );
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
    // positive one, as the sampler draws.
    let drawn = draw_weights(weights.iter(), ctx)?;
    let (operations, weights): (Vec<_>, Vec<_>) = operations
        .into_iter()
        .zip(drawn)
        .filter_map(|(operation, weight)| Some((operation, weight?)))
        .unzip();
    let total = super::total_weight(&weights, &numbers)?;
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
    if let Some(excess) = draws.excess() {
        return Err(Departs::Parity(excess));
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
                .map_err(super::key_stop)?,
            drawn_transition: draw.transition.clone(),
            random,
            post_states: u64::try_from(draw.successors.len())
                .expect("supported targets have at most 64-bit usize"),
            post_state_examples: system.not_markov_post_keys(draw, ctx)?,
        })
        .into());
    };
    let probability =
        super::step_probability(weight, &total, enabled.len(), &draw.probability, &numbers)?
            .ok_or_else(broken)?;
    Ok(CheckedStep {
        transition: TransitionId::Operation(transition.clone()),
        post: post.clone(),
        random: super::copied_values(&draw.random, ctx)?,
        probability,
        rewards: system.declared_rewards_of(operation, &draw.rewards, ctx)?,
    })
}

/// FSpec FR-410 "Witness replay": `recorded` must be one entry per reward of
/// `replayed`, each name once, in bytewise name order (a refusal), and each
/// value the replayed one (a parity at `step`).
#[implements("FSpec-FR-410-AC-15")]
pub(crate) fn check_rewards(
    step: u64,
    recorded: &[(Identifier, Value)],
    replayed: &[(Identifier, Value)],
) -> Result<(), Departs> {
    let ordered = recorded
        .windows(2)
        .all(|pair| pair[0].0.as_str().as_bytes() < pair[1].0.as_str().as_bytes());
    let mut declared: Vec<&str> = replayed.iter().map(|(name, _)| name.as_str()).collect();
    declared.sort_unstable_by(|left, right| left.as_bytes().cmp(right.as_bytes()));
    let named: Vec<&str> = recorded.iter().map(|(name, _)| name.as_str()).collect();
    if !ordered || named != declared {
        return Err(SampledReplayRefusal::Rewards { step }.into());
    }
    let agree = recorded.iter().all(|(name, value)| {
        replayed
            .iter()
            .any(|(other, replayed)| other == name && same_value(value, replayed))
    });
    if agree {
        Ok(())
    } else {
        Err(Departs::Parity(SampledDisagreement::Step { step }))
    }
}

/// The first recorded random value outside its parameter's support.
fn outside_support(system: &ModelSystem<'_>, steps: &[SampledStep]) -> Option<(u64, u32)> {
    (0_u64..).zip(steps).find_map(|(index, step)| {
        let TransitionId::Operation(transition) = &step.transition else {
            return None;
        };
        let supports = system.random_of_text(transition.operation());
        (0_u32..)
            .zip(supports.iter().zip(step.random.iter()))
            .find(|(_, (support, value))| {
                !support
                    .items
                    .iter()
                    .any(|item| same_value(item.value, value))
            })
            .map(|(parameter, _)| (index, parameter))
    })
}

/// The enabled actions of `state`, or the stop an expansion gives.
#[allow(
    clippy::result_large_err,
    reason = "FR-188 pins SampleStop::NotMarkov(NotMarkov), whose scheduled identity carries a receiver reference"
)]
pub(crate) fn enabled_actions(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Action>, SampleStop> {
    system
        .enabled_actions(state, ctx)?
        .map_err(|undecided| match undecided.undefined {
            Some(contract) => SampleStop::UndefinedContract(contract),
            None => SampleStop::UndecidedSuccessor,
        })
}

/// One recorded untimed step replayed from `state`, keyed `key`: the
/// post-state it reaches.
fn replay_step(
    system: &ModelSystem<'_>,
    workload: &Workload,
    state: &ModelSimState,
    at: StepAt,
    recorded: &SampledStep,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSimState, Departs> {
    let step = at.step;
    let key = system
        .canonical_state_key(state, ctx)
        .map_err(key_departs)?;
    let actions = enabled_actions(system, state, ctx)?;
    let differs = || Departs::Parity(SampledDisagreement::Step { step });
    if actions.is_empty() {
        // A terminal state takes the stutter step (ADR-018 SM-4).
        if let Some(disagreement) = draw_difference(step, &recorded.draws, &[]) {
            return Err(Departs::Parity(disagreement));
        }
        check_rewards(step, &recorded.rewards, &[])?;
        let stutter = recorded.transition == TransitionId::Stutter
            && recorded.delay.is_none()
            && recorded.post_state == key
            && recorded.random.is_empty()
            && *recorded.probability == Numbers::of(ctx).one()?;
        return if stutter {
            Ok(state.clone())
        } else {
            Err(differs())
        };
    }
    let taken = drawn_step(system, workload, &actions, &key, at, recorded, ctx)?;
    check_rewards(step, &recorded.rewards, &taken.rewards)?;
    let post = system
        .canonical_state_key(&taken.post, ctx)
        .map_err(key_departs)?;
    let agrees = recorded.transition == taken.transition
        && recorded.delay.is_none()
        && recorded.post_state == post
        && same_values(&recorded.random, &taken.random)
        && *recorded.probability == taken.probability;
    if agrees {
        Ok(taken.post)
    } else {
        Err(differs())
    }
}

/// FR-193, FSpec FR-410 "Witness replay": replay `record` over `system`
/// under `workload` from `start`, with `sampler` and `seed`, without running
/// the sampler. A recorded value outside its support refuses first; then
/// each recorded step, from the state the replay has reached, re-derives
/// each recorded draw at its recorded choice index and compares the step the
/// draws select with the record; then the path probability is compared.
///
/// # Errors
///
/// [`SampledReplayRefusal::OutsideSupport`] for the first recorded random
/// value outside its support, before any draw;
/// [`SampledReplayRefusal::Rewards`] for a malformed reward list;
/// [`SampledReplayRefusal::Sample`] for another sampler, a cancelled replay,
/// an expansion stop or a step that is not Markov.
#[implements("FSpec-FR-331-AC-70")]
pub fn replay_record(
    system: &ModelSystem<'_>,
    workload: &Workload,
    start: &ModelSimState,
    sampler: &DefinitionRef,
    seed: u64,
    record: SampledRecord<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<SampledReplay, SampledReplayRefusal> {
    if !is_pinned_sampler(sampler) {
        return Err(SampleStop::GeneratorMismatch {
            supplied: sampler.clone(),
        }
        .into());
    }
    if let Some((step, parameter)) = outside_support(system, record.steps) {
        return Err(SampledReplayRefusal::OutsideSupport { step, parameter });
    }
    let position = |state: ModelSimState,
                    ctx: &EvalContext<'_>|
     -> Result<SampledPosition, SampledReplayRefusal> {
        let key = system
            .canonical_state_key(&state, ctx)
            .map_err(|error| match error {
                crate::simulation::StateKeyError::Stopped(stop) => SampledReplayRefusal::from(
                    SampleStop::Expansion(crate::simulation::ExpansionFailure::Stopped(stop)),
                ),
                crate::simulation::StateKeyError::Encoding(_) => {
                    SampledReplayRefusal::from(super::broken())
                }
                crate::simulation::StateKeyError::NotAStop(stop) => SampledReplayRefusal::from(
                    SampleStop::Expansion(crate::simulation::ExpansionFailure::from_stop(stop.0)),
                ),
            })?;
        Ok(SampledPosition { state, key })
    };
    let mut state = start.clone();
    let mut positions = vec![position(start.clone(), &*ctx)?];
    for (step, recorded) in (0_u64..).zip(record.steps) {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return Err(SampleStop::Cancelled(cause).into());
        }
        let at = StepAt {
            seed,
            trace: record.trace,
            step,
        };
        state = match replay_step(system, workload, &state, at, recorded, &mut *ctx) {
            Ok(post) => {
                positions.push(position(post.clone(), &*ctx)?);
                post
            }
            Err(Departs::Parity(disagreement)) => {
                return Ok(SampledReplay::Disagrees(disagreement));
            }
            Err(Departs::Refused(refusal)) => return Err(refusal),
        };
    }
    let numbers = Numbers::of(ctx);
    let mut recomputed = numbers.one().map_err(SampleStop::from)?;
    for step in record.steps {
        recomputed = numbers
            .mul(&recomputed, &step.probability)
            .map_err(SampleStop::from)?;
    }
    if recomputed != *record.path_probability {
        let recomputed = super::held(recomputed, ctx).map_err(SampleStop::from)?;
        return Ok(SampledReplay::Disagrees(
            SampledDisagreement::PathProbability { recomputed },
        ));
    }
    Ok(SampledReplay::Reproduced(positions))
}

#[cfg(test)]
mod tests {
    use filament_exact::{Integer, Rational, Value};
    use filament_semantic_value::selection::DefinitionRef;
    use ix_trace_rs::trace;

    use super::*;
    use crate::simulation::sampled::world::{self, initial, World};
    use crate::simulation::sampled::{sample_probabilistic, SampledBehaviour};

    fn sampler() -> DefinitionRef {
        DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("sampler")
    }

    fn product(steps: &[SampledStep]) -> Rational {
        crate::simulation::test_route::with_ctx(|ctx| {
            let numbers = crate::temporal::Numbers::of(ctx);
            let one = numbers.one().expect("one fits the test limits");
            steps
                .iter()
                .try_fold(one, |product, step| {
                    numbers.mul(&product, &step.probability)
                })
                .expect("the path product fits the test limits")
        })
    }

    /// `Service` under `Steady` from its initial state, seed 7, trace 12, 11
    /// positions.
    fn service_sample(world: &World) -> SampledBehaviour {
        sample_with(world, 7)
    }

    /// `Service` under `Steady` from its initial state at trace 12 over 11
    /// positions, under `seed`.
    fn sample_with(world: &World, seed: u64) -> SampledBehaviour {
        let system = world.system();
        let start = initial(&system);
        crate::simulation::test_route::with_ctx(|ctx| {
            sample_probabilistic(
                &system,
                world.workload("Steady"),
                &start,
                &sampler(),
                seed,
                12,
                11,
                ctx,
            )
            .expect("Service samples")
        })
    }

    fn replay(
        world: &World,
        seed: u64,
        steps: &[SampledStep],
        path_probability: &Rational,
    ) -> Result<SampledReplay, SampledReplayRefusal> {
        let system = world.system();
        let start = initial(&system);
        crate::simulation::test_route::with_ctx(|ctx| {
            replay_record(
                &system,
                world.workload("Steady"),
                &start,
                &sampler(),
                seed,
                SampledRecord {
                    trace: 12,
                    steps,
                    path_probability,
                },
                ctx,
            )
        })
    }

    /// FR-193 "Replay" over ADR-024 §7.2's `Service`: a recorded behaviour
    /// replays `Reproduced`; with an `attempt` step's `d` changed to 2 ms,
    /// outside `{1, 3, 12}`, it refuses `invalid_runtime_input`/
    /// `invalid-value` before any draw; under another seed a re-derived
    /// draw disagrees; with its path probability changed the path
    /// probability disagrees.
    #[trace("TC-628")]
    #[test]
    fn a_recorded_service_behaviour_replays_and_each_alteration_is_caught() {
        let world = World::new(&world::service(""));
        let behaviour = service_sample(&world);
        let path = product(&behaviour.steps);
        let Ok(SampledReplay::Reproduced(positions)) = replay(&world, 7, &behaviour.steps, &path)
        else {
            panic!("the recorded behaviour reproduces");
        };
        let keys: Vec<_> = positions
            .iter()
            .map(|position| position.key().clone())
            .collect();
        let recorded: Vec<_> = std::iter::once(behaviour.start.clone())
            .chain(behaviour.steps.iter().map(|step| step.post_state.clone()))
            .collect();
        assert_eq!(keys, recorded, "the replay reaches the recorded states");

        let attempt = behaviour
            .steps
            .iter()
            .position(|step| step.random.len() == 2)
            .expect("the sample takes an attempt step");
        let mut outside = behaviour.steps.clone();
        let mut random: Vec<Value> = outside[attempt]
            .random
            .iter()
            .map(crate::test_support::copy)
            .collect();
        random[0] = Value::Integer(Integer::from(2_i64));
        outside[attempt].random = {
            let (bounds, storage) = crate::test_support::context();
            filament_exact::StorageBox::admitted(random, &bounds, &storage).expect("a small box")
        };
        let refusal = replay(&world, 7, &outside, &path).expect_err("2 ms is outside the support");
        assert!(matches!(
            &refusal,
            SampledReplayRefusal::OutsideSupport { step, parameter: 0 }
                if *step == u64::try_from(attempt).expect("small")
        ));
        assert_eq!(refusal.catalog_code(), Some(INVALID_VALUE));

        // The first seed after 7 whose behaviour at trace 12 differs, and the
        // first step where it does: one of that step's recorded draws is not
        // the one the other seed derives.
        let (seed, step) = (8_u64..)
            .take(256)
            .find_map(|seed| {
                let other = sample_with(&world, seed);
                (0_u64..)
                    .zip(other.steps.iter().zip(&behaviour.steps))
                    .find(|(_, (other, recorded))| other != recorded)
                    .map(|(step, _)| (seed, step))
            })
            .expect("some seed draws another behaviour");
        let replayed = replay(&world, seed, &behaviour.steps, &path);
        assert!(
            matches!(
                replayed,
                Ok(SampledReplay::Disagrees(SampledDisagreement::Draw { step: at, .. })) if at == step
            ),
            "{replayed:?}"
        );

        let (bounds, storage) = crate::test_support::context();
        let doubled = crate::simulation::test_route::with_ctx(|ctx| {
            crate::temporal::Numbers::of(ctx).add(&path, &path)
        })
        .expect("the doubled path fits the test limits");
        let Ok(SampledReplay::Disagrees(disagreement)) =
            replay(&world, 7, &behaviour.steps, &doubled)
        else {
            panic!("the modified record must disagree");
        };
        assert_eq!(
            disagreement,
            SampledDisagreement::PathProbability {
                recomputed: filament_exact::StorageBox::admitted(path, &bounds, &storage)
                    .expect("a small box")
            }
        );
    }

    /// A recorded step whose post-state key is not the replayed one
    /// disagrees at that step.
    #[trace("TC-628")]
    #[test]
    fn a_changed_post_state_disagrees_at_its_step() {
        let world = World::new(&world::service(""));
        let behaviour = service_sample(&world);
        let path = product(&behaviour.steps);
        let mut moved = behaviour.steps.clone();
        moved[1].post_state = moved[0].post_state.clone();
        assert_ne!(
            moved[1], behaviour.steps[1],
            "steps 0 and 1 reach distinct states"
        );
        let Ok(SampledReplay::Disagrees(disagreement)) = replay(&world, 7, &moved, &path) else {
            panic!("the modified record must disagree");
        };
        assert_eq!(disagreement, SampledDisagreement::Step { step: 1 });
    }

    /// FSpec FR-410 "Witness replay": an untimed step's item draw checked at
    /// its recorded index. A draw moved to another index, a selected item
    /// changed, a draw dropped and a draw added each disagree at that draw.
    #[trace("FSpec-FR-331-AC-70")]
    #[test]
    fn each_recorded_item_draw_is_checked_at_its_choice_index() {
        let world = World::new(&world::service(""));
        let behaviour = service_sample(&world);
        let path = product(&behaviour.steps);
        let (step, drawn) = behaviour
            .steps
            .iter()
            .enumerate()
            .find(|(_, step)| !step.draws.is_empty())
            .expect("the sample makes a drawn choice");
        let step_index = u64::try_from(step).expect("small");
        let first = drawn.draws[0].clone();
        let Draw {
            choice: Some(choice),
            value: DrawValue::Item { selected },
        } = first
        else {
            panic!("an untimed draw is an item at an index: {first:?}");
        };

        let mut moved = behaviour.steps.clone();
        moved[step].draws[0].choice = Some(choice + 1);
        let Ok(SampledReplay::Disagrees(disagreement)) = replay(&world, 7, &moved, &path) else {
            panic!("the modified record must disagree");
        };
        assert_eq!(
            disagreement,
            SampledDisagreement::Draw {
                step: step_index,
                choice: Some(choice + 1),
            }
        );

        let mut other = behaviour.steps.clone();
        other[step].draws[0].value = DrawValue::Item {
            selected: selected + 1,
        };
        let Ok(SampledReplay::Disagrees(disagreement)) = replay(&world, 7, &other, &path) else {
            panic!("the modified record must disagree");
        };
        assert_eq!(
            disagreement,
            SampledDisagreement::Draw {
                step: step_index,
                choice: Some(choice),
            }
        );

        let mut dropped = behaviour.steps.clone();
        dropped[step].draws.clear();
        let Ok(SampledReplay::Disagrees(disagreement)) = replay(&world, 7, &dropped, &path) else {
            panic!("the modified record must disagree");
        };
        assert_eq!(
            disagreement,
            SampledDisagreement::Draw {
                step: step_index,
                choice: Some(choice),
            }
        );

        let mut added = behaviour.steps.clone();
        let extra = u32::try_from(added[step].draws.len()).expect("small");
        added[step].draws.push(Draw {
            choice: Some(extra),
            value: DrawValue::Item { selected: 0 },
        });
        let Ok(SampledReplay::Disagrees(disagreement)) = replay(&world, 7, &added, &path) else {
            panic!("the modified record must disagree");
        };
        assert_eq!(
            disagreement,
            SampledDisagreement::Draw {
                step: step_index,
                choice: Some(extra),
            }
        );
    }
}
