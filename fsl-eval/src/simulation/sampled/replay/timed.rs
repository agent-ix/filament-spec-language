// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-193, FR-254 "Replay of draws" and FSpec FR-410 "Witness replay" over a
//! timed subject: the record checker of a sampled timed run.
//!
//! The checker walks the recorded steps from the initial timed state with the
//! RL-1 moves (ADR-038): [`TimedSystem::scheduled_windows`] gives the racing
//! identities, [`TimedBehaviour::advance`] takes each step,
//! [`step_rewards`] gives its rewards and [`quiescent_end`], the sampler's
//! own rule, the end of a run whose last race takes no step. Each draw is re-derived from the recorded seed, trace index,
//! step, choice index and `q` by the one-draw derivation
//! ([`draw_timed_delay`], [`weighted_choice_counted`]) in this module's own
//! code, never by the sampler's race, so a fault in the sampler's choice
//! allocation or tie order is caught here rather than reproduced (FSL
//! FR-1051).

use std::cmp::Ordering;

use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::task::Workload;
use filament_exact::{Rational, StorageBox};
use ix_trace_rs::implements;

use super::{
    check_rewards, draw_difference, drawn_step, Departs, SampledDisagreement, SampledReplayRefusal,
};
use crate::context::EvalContext;
use crate::simulation::choice::{weighted_choice_counted, ChoicePoint, WeightsRefusal};
use crate::simulation::model::{
    quiescent_end, step_rewards, tick_actions, workload_weight, GuardedStep, ModelKeyError,
    MoveRefusal, ScheduledWindow, TimedBehaviour, TimedRaceStop, TimedSample, TimedSampleStop,
    TimedState, TimedStop, TimedSystem, TransitionId, WindowStart,
};
use crate::simulation::sampled::{
    draw_timed_delay, held, key_stop, Draw, DrawValue, SampleEnd, SampleStop, SampledStep, StepAt,
    TimedDelayRefusal,
};
use crate::temporal::Numbers;

/// A recorded timed run, as a witness keeps it (FSpec FR-410 "Sampled
/// witness").
#[derive(Clone, Copy, Debug)]
pub struct TimedRecord<'a> {
    /// Its steps, one per position after the first.
    pub steps: &'a [SampledStep],
    /// How it ends after its last position.
    pub end: &'a SampleEnd,
}

/// What a recorded timed run replays to.
#[derive(Clone, Debug)]
pub enum TimedReplay {
    /// Every check agrees: the replayed run, whose steps and end are the
    /// record's.
    Reproduced(Box<TimedSample>),
    /// A re-derived draw, a replayed step or the run end disagrees.
    Disagrees(SampledDisagreement),
}

/// `invalid_runtime_input`/`invalid-value` for a race at `step` no sample
/// takes.
fn not_admitted(step: u64) -> Departs {
    SampledReplayRefusal::NotAdmitted { step }.into()
}

/// `runtime_invariant`/`established-invariant-broken`.
fn broken() -> Departs {
    super::broken()
}

/// A timed stop met at `step`, as the replay refuses it.
fn timed_stop(step: u64, stop: TimedSampleStop) -> Departs {
    match stop {
        TimedSampleStop::Race(race) => race_stop(step, race),
        TimedSampleStop::Step(stop) => SampledReplayRefusal::Sample(stop).into(),
        TimedSampleStop::MaxSampleSteps | TimedSampleStop::TimeLockedSample { .. } => broken(),
    }
}

/// A race stop met at `step`: the subject's own stop, or a race no sample
/// takes.
fn race_stop(step: u64, stop: TimedRaceStop) -> Departs {
    match stop {
        TimedRaceStop::Timed(stop) => SampledReplayRefusal::Timed(stop).into(),
        TimedRaceStop::StateKey | TimedRaceStop::Internal(_) => broken(),
        TimedRaceStop::NotStochastic { .. }
        | TimedRaceStop::MissingWeight
        | TimedRaceStop::DrawRange
        | TimedRaceStop::NoGridDelay
        | TimedRaceStop::TieDisabled => not_admitted(step),
    }
}

fn subject_stop(stop: TimedStop) -> Departs {
    SampledReplayRefusal::Timed(stop).into()
}

/// A refused state key: a kernel stop stays the stop; any other refusal
/// breaks an invariant of the admitted subject.
fn key_refused(error: ModelKeyError) -> Departs {
    key_stop(error).into()
}

/// A refused move at `step`: the subject's own stop, or a move no sample
/// takes.
fn move_refused(step: u64, refusal: MoveRefusal) -> Departs {
    match refusal {
        MoveRefusal::Stopped(stop) => subject_stop(stop),
        MoveRefusal::Delay | MoveRefusal::Step | MoveRefusal::NotDivergent => not_admitted(step),
        // A move reads no timed trace, so it never stops reading one.
        MoveRefusal::TraceStopped(_) => broken(),
    }
}

/// Whether `delay` lies in `window` and in the support of its law there.
fn in_support(
    window: &ScheduledWindow,
    distribution: &DelayDistribution,
    delay: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<bool, Departs> {
    let mut inside = false;
    for interval in &window.intervals {
        if interval.contains(delay, ctx)? {
            inside = true;
            break;
        }
    }
    if !inside {
        return Ok(false);
    }
    let numbers = Numbers::of(ctx);
    Ok(match distribution {
        DelayDistribution::Discrete(support) => support.iter().any(|(point, _)| point == delay),
        DelayDistribution::UniformRange { lower, upper } => {
            numbers.order(lower, delay)? != Ordering::Greater
                && numbers.order(delay, upper)? != Ordering::Greater
        }
        DelayDistribution::Uniform | DelayDistribution::Exponential { .. } => true,
    })
}

/// One racing identity of a replayed race, with the draws that place it.
struct Racer {
    step: GuardedStep,
    /// The tie-break draws that placed it, in the race's consumption order.
    ties: Vec<Draw>,
}

/// The race FR-420 defines at a replayed timed state, derived from the
/// state, the seed, the trace index, the step and `q` alone.
struct Race {
    /// Every racing identity's delay draw, in canonical transition order.
    delays: Vec<Draw>,
    /// The joint probability of the delay draws.
    delay_mass: Rational,
    /// The least delay.
    least: StorageBox<Rational>,
    /// The tied identities in their tie order.
    ordered: Vec<Racer>,
    /// Each tied identity's tie-order factor.
    factors: Vec<Rational>,
}

/// The race at `state` for the step at `at`, or `None` where no identity
/// races. A free delay, or a law with no draw in its window, is a race no
/// sample takes. A recorded delay of a racing identity outside its window
/// or support refuses before any draw is derived.
fn race_at(
    system: &TimedSystem<'_, '_>,
    state: &TimedState,
    workload: &Workload,
    at: ChoicePoint,
    q: u32,
    recorded: Option<&SampledStep>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Race>, Departs> {
    let step = at.step;
    let windows = system.scheduled_windows(state, ctx).map_err(subject_stop)?;
    let ctx: &EvalContext<'_> = ctx;
    let numbers = Numbers::of(ctx);
    let mut laws = Vec::with_capacity(windows.len());
    for window in &windows {
        laws.push(system.delay_law(window).ok_or_else(|| not_admitted(step))?);
    }
    for draw in recorded.into_iter().flat_map(|recorded| &recorded.draws) {
        let DrawValue::Delay { identity, delay } = &draw.value else {
            continue;
        };
        let raced = windows
            .iter()
            .zip(&laws)
            .find(|(window, _)| window.transition.transition() == identity);
        if let Some((window, law)) = raced {
            if !in_support(window, law, delay, ctx)? {
                return Err(SampledReplayRefusal::DelayOutsideSupport { step }.into());
            }
        }
    }
    let mut choice = at.choice;
    let mut racers: Vec<(StorageBox<Rational>, Racer)> = Vec::new();
    let mut delays = Vec::new();
    let mut delay_mass = numbers.one()?;
    for (window, law) in windows.into_iter().zip(laws) {
        if matches!(law, DelayDistribution::Uniform)
            && window
                .intervals
                .iter()
                .any(|interval| interval.upper().is_none())
        {
            return Err(not_admitted(step));
        }
        let point = ChoicePoint { choice, ..at };
        let drawn = match draw_timed_delay(law, &window.intervals, point, q, ctx) {
            Ok(drawn) => drawn,
            Err(TimedDelayRefusal::NoMass) => continue,
            Err(TimedDelayRefusal::Stopped(stop)) => return Err(stop.into()),
            Err(TimedDelayRefusal::Internal(_)) => return Err(broken()),
            Err(
                TimedDelayRefusal::NoGridPoint
                | TimedDelayRefusal::UnboundedUniform
                | TimedDelayRefusal::GridExponent { .. },
            ) => return Err(not_admitted(step)),
        };
        let drew = drawn.consumed_choice.then_some(choice);
        if drawn.consumed_choice {
            choice = choice.checked_add(1).ok_or_else(|| not_admitted(step))?;
        }
        delays.push(Draw {
            choice: drew,
            value: DrawValue::Delay {
                identity: window.transition.transition().clone(),
                delay: drawn.delay.clone(),
            },
        });
        delay_mass = numbers.mul(&delay_mass, &drawn.probability)?;
        racers.push((
            drawn.delay,
            Racer {
                step: window.transition,
                ties: Vec::new(),
            },
        ));
    }
    let mut least: Option<&StorageBox<Rational>> = None;
    for (delay, _) in &racers {
        least = match least {
            Some(best) if numbers.order(best, delay)? != Ordering::Greater => Some(best),
            _ => Some(delay),
        };
    }
    let Some(least) = least.cloned() else {
        return Ok(None);
    };
    let mut tied: Vec<Racer> = racers
        .into_iter()
        .filter(|(delay, _)| **delay == *least)
        .map(|(_, racer)| racer)
        .collect();
    // The tie order: the operation by the workload's weights among the tied
    // operations in the order they race, then its identity uniformly, each
    // choice of two or more items one draw at the next choice index (FSpec
    // FR-420 "The race").
    let mut ordered = Vec::with_capacity(tied.len());
    let mut factors = Vec::with_capacity(tied.len());
    while !tied.is_empty() {
        let mut operations: Vec<(String, Rational, Vec<usize>)> = Vec::new();
        for (index, racer) in tied.iter().enumerate() {
            let operation = racer.step.operation();
            match operations.iter_mut().find(|(text, _, _)| text == operation) {
                Some((_, _, identities)) => identities.push(index),
                None => {
                    let weight = workload_weight(system, workload, operation, ctx)
                        .map_err(|stop| race_stop(step, stop))?;
                    operations.push((operation.to_owned(), weight, vec![index]));
                }
            }
        }
        let mut weights = Vec::with_capacity(operations.len());
        for (_, weight, _) in &operations {
            weights.push(numbers.copy(weight)?);
        }
        let mut ties = Vec::new();
        let mut pick = |weights: &[Rational], ties: &mut Vec<Draw>| -> Result<usize, Departs> {
            if weights.len() == 1 {
                return Ok(0);
            }
            let (selected, _) = weighted_choice_counted(
                ChoicePoint { choice, ..at },
                weights,
                ctx.bounds(),
                ctx.builder(),
            );
            let selected = selected.map_err(|refusal| match refusal {
                WeightsRefusal::Stopped(stop) => Departs::from(stop),
                _ => not_admitted(step),
            })?;
            ties.push(Draw {
                choice: Some(choice),
                value: DrawValue::Item {
                    selected: u32::try_from(selected).map_err(|_| not_admitted(step))?,
                },
            });
            choice = choice.checked_add(1).ok_or_else(|| not_admitted(step))?;
            Ok(selected)
        };
        let selected = pick(&weights, &mut ties)?;
        let (_, weight, identities) = operations.get(selected).ok_or_else(broken)?;
        let mut unit = Vec::with_capacity(identities.len());
        for _ in identities {
            unit.push(numbers.one()?);
        }
        let identity = pick(&unit, &mut ties)?;
        let total = super::super::total_weight(&weights, &numbers)?;
        let factor = super::super::step_probability(
            weight,
            &total,
            identities.len(),
            &numbers.one()?,
            &numbers,
        )?
        .ok_or_else(broken)?;
        factors.push(factor);
        let index = *identities.get(identity).ok_or_else(broken)?;
        let mut racer = tied.remove(index);
        racer.ties = ties;
        ordered.push(racer);
    }
    Ok(Some(Race {
        delays,
        delay_mass,
        least,
        ordered,
        factors,
    }))
}

/// The replay of one record: the run so far, and where it stands in the
/// record.
struct Replaying<'r, 's, 'a> {
    system: &'r TimedSystem<'s, 'a>,
    record: TimedRecord<'r>,
    run: TimedBehaviour,
    steps: Vec<SampledStep>,
    window_end: Option<StorageBox<Rational>>,
    within: &'r Rational,
}

/// Where a replayed step lands against the window.
enum Landing<'r> {
    /// It is a step of the run: the record's next step.
    Inside(&'r SampledStep),
    /// It is the run end's crossing step.
    Crossing(&'r SampledStep),
}

impl<'r> Replaying<'r, '_, '_> {
    /// The index the next step has.
    fn index(&self) -> Result<u64, Departs> {
        u64::try_from(self.steps.len()).map_err(|_| broken())
    }

    /// The recorded step the replayed run takes next: the record's next step,
    /// or past the record the end's crossing step.
    fn next_recorded(&self) -> Option<&'r SampledStep> {
        match self.record.steps.get(self.steps.len()) {
            Some(step) => Some(step),
            None => match self.record.end {
                SampleEnd::Crossing(step) => Some(step),
                SampleEnd::DenseIdleTail | SampleEnd::Complete | SampleEnd::TimeLock { .. } => None,
            },
        }
    }

    /// The step the replayed run takes next, stamped `stamp`, placed against
    /// the window: a step that lands after the window's end must be the end's
    /// crossing step, and one inside it the record's next step.
    fn land(&self, stamp: &Rational, ctx: &EvalContext<'_>) -> Result<Landing<'r>, Departs> {
        let passes = match &self.window_end {
            Some(end) => Numbers::of(ctx).order(stamp, end)? == Ordering::Greater,
            None => false,
        };
        match (self.record.steps.get(self.steps.len()), self.record.end) {
            (Some(recorded), _) if !passes => Ok(Landing::Inside(recorded)),
            (None, SampleEnd::Crossing(recorded)) if passes => Ok(Landing::Crossing(recorded)),
            _ => Err(Departs::Parity(SampledDisagreement::End)),
        }
    }

    /// Append the step `recorded`, which reached the run's last position.
    fn reached(
        &mut self,
        recorded: &SampledStep,
        opens: &mut dyn WindowStart,
        ctx: &EvalContext<'_>,
    ) -> Result<(), Departs> {
        self.steps
            .try_reserve(1)
            .map_err(|_| super::super::allocation_stop::<SampledStep>(1))?;
        self.steps.push(recorded.clone());
        let last = self.run.last();
        if self.window_end.is_none() && opens.starts(last.state()) {
            let end = Numbers::of(ctx).add(last.stamp(), self.within)?;
            self.window_end = Some(held(end, ctx)?);
        }
        Ok(())
    }

    /// Check `recorded`, whose draws agree, as the step `transition` taken
    /// from `before` with `delay` and `probability`, reaching `reached`.
    #[allow(clippy::too_many_arguments)]
    fn check_step(
        &self,
        index: u64,
        recorded: &SampledStep,
        before: &TimedState,
        transition: &GuardedStep,
        delay: &Rational,
        probability: &Rational,
        reached: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Departs> {
        let rewards = step_rewards(self.system, before, transition.transition(), ctx)
            .map_err(|stop| timed_stop(index, stop))?;
        check_rewards(index, &recorded.rewards, &rewards)?;
        let post = self.system.state_key(reached, ctx).map_err(key_refused)?;
        let agrees = recorded.transition
            == TransitionId::Operation(transition.transition().clone())
            && recorded.delay.as_deref() == Some(delay)
            && recorded.post_state == post
            && recorded.random.is_empty()
            && *recorded.probability == *probability;
        if agrees {
            Ok(())
        } else {
            Err(Departs::Parity(SampledDisagreement::Step { step: index }))
        }
    }

    /// Replay the race at the run's last position. `Ok(Some(end))` where a
    /// step crossed the window's end, `Ok(None)` after the race, whether or
    /// not it took a step; `advanced` says whether it did.
    fn race(
        &mut self,
        workload: &Workload,
        at: ChoicePoint,
        q: u32,
        opens: &mut dyn WindowStart,
        advanced: &mut bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<SampleEnd>, Departs> {
        let index = self.index()?;
        let state = self.run.last().state().clone();
        let point = ChoicePoint {
            step: index,
            choice: 0,
            ..at
        };
        let Some(race) = race_at(
            self.system,
            &state,
            workload,
            point,
            q,
            self.next_recorded(),
            ctx,
        )?
        else {
            return Ok(None);
        };
        // Every draw of the race is a choice of its one step: the first step
        // it takes records them all, a later tied step none.
        let mut pending = race.delays;
        let mut ordered = race.ordered;
        for racer in &mut ordered {
            pending.append(&mut racer.ties);
        }
        let mut current = state;
        for (tie, (racer, factor)) in ordered.into_iter().zip(race.factors).enumerate() {
            let after_delay = if tie == 0 {
                self.system
                    .delay(&current, &race.least, ctx)
                    .map_err(subject_stop)?
                    .ok_or_else(|| not_admitted(index))?
            } else {
                current.clone()
            };
            let reached = self
                .system
                .steps(&after_delay, ctx)
                .map_err(subject_stop)?
                .into_iter()
                .find(|(step, _)| step.transition() == racer.step.transition())
                .map(|(_, reached)| reached);
            // A tied step no longer enabled at its turn is not taken.
            let Some(reached) = reached else {
                continue;
            };
            let (delay, probability) = if tie == 0 {
                let probability = Numbers::of(ctx).mul(&race.delay_mass, &factor)?;
                (race.least.clone(), probability)
            } else {
                (held(Numbers::of(ctx).zero()?, ctx)?, factor)
            };
            let index = self.index()?;
            let Some(recorded) = self.next_recorded() else {
                return Err(Departs::Parity(SampledDisagreement::End));
            };
            let draws = std::mem::take(&mut pending);
            if let Some(disagreement) = draw_difference(index, &recorded.draws, &draws) {
                return Err(Departs::Parity(disagreement));
            }
            let stamp = Numbers::of(ctx).add(self.run.last().stamp(), &delay)?;
            let landing = self.land(&stamp, ctx)?;
            let recorded = match landing {
                Landing::Inside(recorded) | Landing::Crossing(recorded) => recorded,
            };
            self.check_step(
                index,
                recorded,
                &current,
                &racer.step,
                &delay,
                &probability,
                &reached,
                ctx,
            )?;
            if let Landing::Crossing(recorded) = landing {
                return Ok(Some(SampleEnd::Crossing(Box::new(recorded.clone()))));
            }
            self.run
                .advance(self.system, &delay, racer.step.transition(), ctx)
                .map_err(|refusal| move_refused(index, refusal))?;
            self.reached(recorded, opens, ctx)?;
            current = reached;
            *advanced = true;
        }
        Ok(None)
    }

    /// Replay a tick subject's step at the run's last position, or its idle
    /// tail. `Ok(Some(end))` where the run ends.
    fn tick(
        &mut self,
        workload: &Workload,
        at: ChoicePoint,
        period: &Rational,
        opens: &mut dyn WindowStart,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<SampleEnd>, Departs> {
        let index = self.index()?;
        let state = self.run.last().state().clone();
        let stamp = Numbers::of(ctx).copy(self.run.last().stamp())?;
        let Some((actions, successors)) =
            tick_actions(self.system, &state, ctx).map_err(|stop| timed_stop(index, stop))?
        else {
            // A tick subject's terminal state stutters through the window
            // (FSpec FR-420 "Tick subjects").
            if let Some(end) = &self.window_end {
                let numbers = Numbers::of(ctx);
                let mut stutter = numbers.add(&stamp, period)?;
                while numbers.order(&stutter, end)? != Ordering::Greater {
                    let next = numbers.add(&stutter, period)?;
                    self.run.push(state.clone(), held(stutter, ctx)?, None);
                    stutter = next;
                }
            }
            return Ok(Some(SampleEnd::Complete));
        };
        let Some(recorded) = self.next_recorded() else {
            return Err(Departs::Parity(SampledDisagreement::End));
        };
        let key = self.system.state_key(&state, ctx).map_err(key_refused)?;
        let step_at = StepAt {
            seed: at.seed,
            trace: at.trace,
            step: index,
        };
        let model = self.system.model_system();
        let taken = drawn_step(model, workload, &actions, &key, step_at, recorded, ctx)?;
        let TransitionId::Operation(transition) = &taken.transition else {
            return Err(broken());
        };
        let (step, reached) = successors
            .into_iter()
            .find(|(step, _)| step.transition() == transition)
            .ok_or_else(|| not_admitted(index))?;
        let numbers = Numbers::of(ctx);
        let landed = match self.system.tick_of(step.operation()) {
            Some(advance) => numbers.add(&stamp, advance)?,
            None => stamp,
        };
        let landing = self.land(&landed, ctx)?;
        let recorded = match landing {
            Landing::Inside(recorded) | Landing::Crossing(recorded) => recorded,
        };
        check_rewards(index, &recorded.rewards, &taken.rewards)?;
        let post = self.system.state_key(&reached, ctx).map_err(key_refused)?;
        let agrees = recorded.transition == taken.transition
            && recorded.delay.as_deref().is_some_and(Rational::is_zero)
            && recorded.post_state == post
            && crate::simulation::model::probabilistic::same_values(
                &recorded.random,
                &taken.random,
            )
            && *recorded.probability == taken.probability;
        if !agrees {
            return Err(Departs::Parity(SampledDisagreement::Step { step: index }));
        }
        if let Landing::Crossing(recorded) = landing {
            return Ok(Some(SampleEnd::Crossing(Box::new(recorded.clone()))));
        }
        let zero = Numbers::of(ctx).zero()?;
        self.run
            .advance(self.system, &zero, transition, ctx)
            .map_err(|refusal| move_refused(index, refusal))?;
        self.reached(recorded, opens, ctx)?;
        Ok(None)
    }

    /// The end of a run whose last race took no step, by the sampler's own
    /// rule ([`quiescent_end`]).
    fn rest(
        &self,
        opens: &mut dyn WindowStart,
        ctx: &mut EvalContext<'_>,
    ) -> Result<SampleEnd, Departs> {
        let index = self.index()?;
        let last = self.run.last();
        quiescent_end(
            self.system,
            last.state(),
            last.stamp(),
            self.window_end.as_deref(),
            opens,
            ctx,
        )
        .map_err(|stop| race_stop(index, stop))
    }
}

/// FR-193-AC-7, FR-254 "Replay of draws", FSpec FR-410 "Witness replay"
/// check 2: replay `record` over `system` under `workload` from `initial`,
/// at the seed and trace index of `at`, with the delay grid `q`, through the
/// window of length `within` that starts where `opens` starts it, without
/// running the sampler.
///
/// At each step the racing identities are those
/// [`TimedSystem::scheduled_windows`] gives at the replayed timed state with
/// mass in their window. Every recorded delay draw (a losing racer's as well
/// as the winner's) is re-derived at its choice index by
/// [`draw_timed_delay`], a `null`-choice delay checked as the one point
/// holding its window's mass; the least delay is the step's, ties are ordered
/// by the re-derived tie-break draws, and every draw of the race is recorded
/// on the first step it takes, at that step's index, with no draw on a later
/// tied step; a tied step no longer enabled is not taken. Each step is taken by
/// [`TimedBehaviour::advance`] and compared with the record: transition,
/// delay, post-state key, probability and rewards. The run must end as the
/// record's `end` says: a crossing step, a time-lock with its state and
/// stamp, a dense idle tail (inside an open window, or before a window that
/// `opens` can still start at a stutter position) or a window read in full.
///
/// # Errors
///
/// [`SampledReplayRefusal::DelayOutsideSupport`] for a recorded delay of a
/// racing identity outside its window or support;
/// [`SampledReplayRefusal::NotAdmitted`] for a race no sample takes (a free
/// delay among them); [`SampledReplayRefusal::Rewards`] for a malformed
/// reward list; [`SampledReplayRefusal::Timed`] and
/// [`SampledReplayRefusal::Sample`] when the subject stops, the exact
/// arithmetic stops under the bounds of `ctx`, or those bounds are
/// cancelled, checked before each step.
#[implements("FR-193-AC-7")]
#[implements("FR-254-AC-10")]
#[implements("FSpec-FR-410-AC-13")]
#[implements("FSpec-FR-410-AC-15")]
#[implements("FSpec-FR-331-AC-70")]
#[allow(clippy::too_many_arguments)]
pub fn replay_timed_record(
    system: &TimedSystem<'_, '_>,
    initial: &TimedState,
    workload: &Workload,
    at: ChoicePoint,
    q: u32,
    record: TimedRecord<'_>,
    within: &Rational,
    opens: &mut dyn WindowStart,
    ctx: &mut EvalContext<'_>,
) -> Result<TimedReplay, SampledReplayRefusal> {
    match replay(system, initial, workload, at, q, record, within, opens, ctx) {
        Ok(sample) => Ok(TimedReplay::Reproduced(Box::new(sample))),
        Err(Departs::Parity(disagreement)) => Ok(TimedReplay::Disagrees(disagreement)),
        Err(Departs::Refused(refusal)) => Err(refusal),
    }
}

#[allow(clippy::too_many_arguments)]
fn replay(
    system: &TimedSystem<'_, '_>,
    initial: &TimedState,
    workload: &Workload,
    at: ChoicePoint,
    q: u32,
    record: TimedRecord<'_>,
    within: &Rational,
    opens: &mut dyn WindowStart,
    ctx: &mut EvalContext<'_>,
) -> Result<TimedSample, Departs> {
    let start = system.state_key(initial, ctx).map_err(key_refused)?;
    let window_end = if opens.starts(initial) {
        Some(held(Numbers::of(ctx).copy(within)?, ctx)?)
    } else {
        None
    };
    let mut replaying = Replaying {
        system,
        record,
        run: TimedBehaviour::new(initial.clone(), ctx)?,
        steps: Vec::new(),
        window_end,
        within,
    };
    let end = loop {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return Err(SampleStop::Cancelled(cause).into());
        }
        if let Some(period) = system.tick_period() {
            if let Some(end) = replaying.tick(workload, at, period, opens, ctx)? {
                break end;
            }
            continue;
        }
        let mut advanced = false;
        if let Some(end) = replaying.race(workload, at, q, opens, &mut advanced, ctx)? {
            break end;
        }
        if !advanced {
            break replaying.rest(opens, ctx)?;
        }
    };
    if replaying.steps.len() != record.steps.len() || end != *record.end {
        return Err(Departs::Parity(SampledDisagreement::End));
    }
    Ok(TimedSample {
        trace: at.trace,
        start,
        run: replaying.run,
        steps: replaying.steps,
        window_end: replaying.window_end,
        end,
    })
}
