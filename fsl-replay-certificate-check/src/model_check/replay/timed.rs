// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-237 (ADR-026 CT-3, TD-3): the replay of a counterexample over a timed
//! subject, in exact rational arithmetic and with no zone engine.
//!
//! Every clock starts at 0. Each step's delay must be admissible where it
//! starts (FR-231 "Delay"); after it, the step's transition identity must
//! be enabled (a convex part of its guard holds), its successor is the one
//! whose post-state key, clocks included, is the recorded one, and the
//! target's time invariants must hold after the resets. A lasso's loop must
//! return to its entry's clock values with a positive total delay, and be
//! fair over time (FR-232). The formula is evaluated over the timed lasso,
//! or over the positions for a clause whose profile reads no time. A finite
//! violation settles only where the last replayed state has a
//! time-divergent continuation, which a fresh exploration of its forward
//! closure finds ([`crate::certificate::timed_explore`]); a time-lock counterexample
//! settles by TD-1's two arms.
//!
//! Rational arithmetic, ordering and copies run under the route's bounds
//! through [`crate::certificate::exact_ops`]; a kernel stop the timed port
//! meets is carried, never read as a step the subject cannot decide.

use core::cmp::Ordering;

use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Integer, Rational, RationalArithmetic, Stop};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    GuardedStep, ModelKeyError, ModelSystem, MoveRefusal, TimedBehaviour, TimedState, TimedStop,
    TimedSubjectRefusal, TimedSystem,
};
use fsl_eval::simulation::{ExplorationLimits, NotSimulated};
use fsl_eval::temporal::{
    evaluate_timed_at, TemporalOutcome, TemporalPosition, TemporalRefusal, TimedTrace,
};
use ix_trace_rs::implements;

use super::{
    check_formula, disagreement, disagrees, fault, hints_of, no_value, position_of, refused,
    replayed_letters, state_key_of, stop_refusal, undefined, undefined_letter, DelayBar,
    FormulaReplay, HintState, ItemReads, LetterRead, ModelTraceObservation, ModelTraceRefusal,
    ModelTraceValue, Position, StrongFairnessHint, UndefinedLetter,
};
use crate::certificate::exact_ops as ops;
use crate::certificate::subject::TimedReplay;
use crate::certificate::timed_explore::{explore, widen, Closure};
use crate::execute::refusal::ReplayRefusal;
use crate::model_check::counterexample::{
    CounterexampleKind, Lasso, TemporalCounterexample, TimedPoint, UndefinedEvaluation,
};
use crate::timed::model_constants;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

/// The timed subject of the recompiled system under the timed model of
/// `model`, the alias the subject names, bounded by `max_clocks`.
///
/// # Errors
///
/// [`ModelTraceRefusal::TimedSubject`] when the package has no such timed
/// model or it does not build a timed subject.
pub(super) fn timed_subject<'s, 'a>(
    system: &'s ModelSystem<'a>,
    model: &str,
    max_clocks: std::num::NonZeroU64,
    ctx: &EvalContext<'_>,
) -> Result<TimedSystem<'s, 'a>, ReplayRefusal> {
    TimedSystem::with_max_clocks(system, model, max_clocks, ctx)
        .map_err(|refusal| timed_subject_refusal(refusal, ctx))
}

/// Rebuild the timed subject under the authenticated typed target's package.
#[implements("FR-1051-AC-43")]
pub(super) fn timed_subject_in_package<'s, 'a>(
    system: &'s ModelSystem<'a>,
    model: &str,
    package: &str,
    max_clocks: std::num::NonZeroU64,
    ctx: &EvalContext<'_>,
) -> Result<TimedSystem<'s, 'a>, ReplayRefusal> {
    TimedSystem::in_package_with_max_clocks(system, model, package, max_clocks, ctx)
        .map_err(|refusal| timed_subject_refusal(refusal, ctx))
}

fn timed_subject_refusal(refusal: TimedSubjectRefusal, ctx: &EvalContext<'_>) -> ReplayRefusal {
    let refusal = match refusal {
        TimedSubjectRefusal::Cancelled(cause) => {
            return stop_refusal(ctx, Stop::Cancelled { cause })
        }
        TimedSubjectRefusal::NotSimulated(NotSimulated::Stopped(stop)) => {
            return ReplayRefusal::Stopped(Box::new(stop));
        }
        TimedSubjectRefusal::Construction(fsl_eval::simulation::ExpansionFailure::Stopped(
            record,
        )) => return ReplayRefusal::Stopped(Box::new(record)),
        TimedSubjectRefusal::Construction(
            stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
            | fsl_eval::simulation::ExpansionFailure::Fault(_)),
        ) => TimedSubjectRefusal::Construction(stop),
        refusal => refusal,
    };
    refused(ModelTraceRefusal::TimedSubject(refusal))
}

pub(super) fn settle_package_time_lock(
    system: &ModelSystem<'_>,
    package: &str,
    reading: &TimedReplay,
    payload: &TemporalCounterexample,
    ctx: &mut EvalContext<'_>,
) -> Result<(ModelTraceObservation, Vec<StrongFairnessHint>), ReplayRefusal> {
    let input = system.input();
    if input.timed_model_in(&reading.model, package).is_none()
        && input.timed_model(&reading.model).is_some()
    {
        return Err(ReplayRefusal::Request(
            crate::request::ReplayRequestRefusal::AdmissionMismatch,
        ));
    }
    let timed = timed_subject_in_package(system, &reading.model, package, reading.max_clocks, ctx)?;
    settle(&timed, payload, None, &reading.exploration, ctx)
}

/// One replayed timed position: the timed state, its time stamp, its
/// FR-236 key and the step that reached it.
struct TimedPosition {
    state: TimedState,
    stamp: Rational,
    /// The timed state's complete FR-236 key, clocks included.
    state_key: fsl_eval::simulation::StateKey,
    /// The step that reached it, the one whose post-state key is the
    /// recorded one; `None` at position 0.
    step: Option<GuardedStep>,
}

/// Exact zero under the route's bounds.
fn zero(ctx: &EvalContext<'_>) -> Result<Rational, ReplayRefusal> {
    ops::whole(&Integer::zero(), ctx).map_err(|stop| stop_refusal(ctx, stop))
}

/// Admit `extra` more entries of `values` against the route's storage.
fn grow<T>(values: &mut Vec<T>, extra: usize, ctx: &EvalContext<'_>) -> Result<(), ReplayRefusal> {
    ops::growth(values, extra, ctx).map_err(|stop| stop_refusal(ctx, stop))
}

/// The kernel stop a timed stop carries, other than a semantic one: the
/// replay carries it; any other timed stop is a step the subject cannot
/// decide.
fn carried(stop: TimedStop, ctx: &EvalContext<'_>) -> Option<ReplayRefusal> {
    match stop {
        TimedStop::PredicateStopped(stop) if !matches!(stop, Stop::Semantic(_)) => {
            Some(stop_refusal(ctx, stop))
        }
        TimedStop::Expansion(fsl_eval::simulation::ExpansionFailure::Stopped(record)) => {
            Some(ReplayRefusal::Stopped(Box::new(record)))
        }
        TimedStop::Expansion(stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. }) => {
            Some(ReplayRefusal::NativeExpansion(stop))
        }
        TimedStop::Expansion(stop @ fsl_eval::simulation::ExpansionFailure::Fault(_))
            if !stop.is_internal_failure() =>
        {
            Some(ReplayRefusal::NativeExpansion(stop))
        }
        _ => None,
    }
}

/// `result`'s value, `None` where the subject cannot decide it, or the
/// carried kernel stop.
fn decided<T>(
    result: Result<T, TimedStop>,
    ctx: &EvalContext<'_>,
) -> Result<Option<T>, ReplayRefusal> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(stop) => match carried(stop, ctx) {
            Some(refusal) => Err(refusal),
            None => Ok(None),
        },
    }
}

/// The replay's refusal of a temporal evaluation that stopped on the
/// route, if it did.
fn temporal_stop(refusal: &TemporalRefusal) -> Option<ReplayRefusal> {
    match refusal {
        TemporalRefusal::Stopped(record) => Some(ReplayRefusal::Stopped(record.clone())),
        _ => None,
    }
}

/// FR-237: settle `payload` over the timed subject `timed`; `exploration`
/// bounds the fresh exploration of a finite violation's endpoint and of a
/// non-local time-lock.
#[implements("FR-237-AC-17")]
#[implements("FSpec-FR-331-AC-87")]
pub(super) fn settle(
    timed: &TimedSystem<'_, '_>,
    payload: &TemporalCounterexample,
    formula: Option<FormulaReplay<'_>>,
    exploration: &ExplorationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<(ModelTraceObservation, Vec<StrongFairnessHint>), ReplayRefusal> {
    super::poll_cancel(ctx)?;
    // FSpec FR-364 "Closure stutter": a timed subject has no closure alphabet.
    super::refuse_closure_alphabet(payload)?;
    // FR-236: `final_delay` belongs to a time-lock alone, and a time-lock is
    // a finite prefix.
    match (&payload.kind, &payload.final_delay, payload.lasso.as_ref()) {
        (CounterexampleKind::TimeLock, _, Some(_)) => {
            return Err(refused(ModelTraceRefusal::TimeLockLasso))
        }
        (CounterexampleKind::TimeLock, _, None) | (_, None, _) => {}
        (_, Some(_), _) => return Err(refused(ModelTraceRefusal::StrayFinalDelay)),
    }
    if let Some(formula) = &formula {
        super::admitted_over(
            timed.system(),
            formula.clause,
            payload.over_binding.as_ref(),
            ctx,
        )?;
    }
    let Some(replayed) = replay_prefix(timed, payload, ctx)? else {
        return Ok((no_value(), Vec::new()));
    };
    let system = timed.system();
    let mut positions = Vec::new();
    grow(&mut positions, replayed.len(), ctx)?;
    for position in &replayed {
        let state = position.state.discrete().clone();
        let state_key = state_key_of(system, &state, ctx)?;
        positions.push(Position { state, state_key });
    }
    let mut behaviour = None;
    if let Some(lasso) = payload.lasso.as_ref() {
        close_loop(timed, &replayed, &positions, lasso, ctx)?;
        let Some(built) = behaviour_of(timed, &replayed, ctx)? else {
            return Ok((no_value(), Vec::new()));
        };
        if let Some(formula) = &formula {
            match unfair(timed, &built, lasso, formula.clause.fairness(), ctx)? {
                Fairness::Fair => {}
                Fairness::Unfair(constraint) => {
                    return Err(ReplayRefusal::UnfairLasso { constraint })
                }
                Fairness::NoValue => return Ok((no_value(), Vec::new())),
            }
        }
        behaviour = Some((built, lasso));
    }
    let last = replayed.last().ok_or_else(|| fault("a-position-exists"))?;
    let settlement = match (&payload.kind, formula) {
        (CounterexampleKind::Race(_), _) => return Err(refused(ModelTraceRefusal::RaceOverModel)),
        (CounterexampleKind::TimeLock, _) => time_lock(timed, payload, last, exploration, ctx)?,
        (CounterexampleKind::Deadlock, _) => {
            match decided(timed.deadlocked(&last.state, ctx), ctx)? {
                Some(true) => ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    trace_position: payload.trace_position(),
                },
                Some(false) => disagrees(Category::Success),
                None => no_value(),
            }
        }
        (CounterexampleKind::UndefinedEvaluation(claimed), formula) => {
            let reads = match &formula {
                Some(formula) => {
                    let read = if formula.clause.profile() == TemporalProfile::Timed {
                        timed_undefined_letter(
                            system, payload, &positions, &replayed, formula, ctx,
                        )?
                    } else {
                        undefined_letter(system, payload, &positions, formula, ctx)?
                    };
                    match read {
                        LetterRead::NoValue => return Ok((no_value(), Vec::new())),
                        LetterRead::Settled(settlement) => return Ok((settlement, Vec::new())),
                        LetterRead::Read(first) => ItemReads::Authored(first),
                    }
                }
                None => ItemReads::Deadlock,
            };
            timed_undefined(timed, payload, &positions, &replayed, claimed, &reads, ctx)?
        }
        (CounterexampleKind::Formula, Some(formula)) => {
            if formula.clause.profile() == TemporalProfile::Timed {
                timed_formula(timed, payload, &positions, &replayed, &formula, ctx)?
            } else {
                // Fairness over time is checked above; the clause reads no
                // time, so it is evaluated over the positions.
                check_formula(system, payload, &positions, &formula, ctx, |_, _| {
                    Ok(Ok(Vec::new()))
                })?
                .0
            }
        }
        (CounterexampleKind::Formula, None) => {
            return Err(fault("formula-counterexample-names-a-clause"))
        }
        (CounterexampleKind::LoopProof(_), _) => {
            return Err(fault("loop-proof-counterexample-is-protocol-only"))
        }
    };
    let finite = payload.lasso.is_none()
        && matches!(
            payload.kind,
            CounterexampleKind::Formula
                | CounterexampleKind::Deadlock
                | CounterexampleKind::UndefinedEvaluation(_)
        );
    if finite && matches!(settlement, ModelTraceObservation::Reproduced { .. }) {
        // FR-237 "Admitted endpoint": the violation counts only where time
        // can diverge after it (ADR-026 TD-1, TV-1).
        return Ok((
            admitted(timed, &last.state, exploration, settlement, ctx)?,
            Vec::new(),
        ));
    }
    // FR-133: a reproduced liveness lasso's strong-fairness hints, read
    // over time.
    let hints = match (&payload.kind, &settlement, behaviour) {
        (
            CounterexampleKind::Formula,
            ModelTraceObservation::Reproduced { .. },
            Some((behaviour, lasso)),
        ) => timed_hints(timed, &behaviour, lasso, ctx)?.unwrap_or_default(),
        _ => Vec::new(),
    };
    Ok((settlement, hints))
}

/// `stamp` less `earlier` and the tick `operation` takes, if it takes one.
fn step_delay(
    timed: &TimedSystem<'_, '_>,
    stamp: &Rational,
    earlier: &Rational,
    operation: &str,
    ctx: &EvalContext<'_>,
) -> Result<Rational, Stop> {
    let elapsed = ops::rational(RationalArithmetic::Subtract(stamp, earlier), ctx)?;
    match timed.tick_of(operation) {
        Some(tick) => ops::rational(RationalArithmetic::Subtract(&elapsed, tick), ctx),
        None => Ok(elapsed),
    }
}

/// The replayed positions as a timed behaviour, each step the recorded one;
/// `None` when the subject cannot decide a step.
fn behaviour_of(
    timed: &TimedSystem<'_, '_>,
    replayed: &[TimedPosition],
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TimedBehaviour>, ReplayRefusal> {
    let Some(first) = replayed.first() else {
        return Ok(None);
    };
    let mut behaviour =
        TimedBehaviour::new(first.state.clone(), ctx).map_err(|stop| stop_refusal(ctx, stop))?;
    // The behaviour borrows the route's context while it advances; the
    // recorded keys are compared under the probe, and a stop it meets is
    // kept and carried after the step.
    let probe = super::product_probe(ctx);
    for pair in replayed.windows(2) {
        let (before, after) = (&pair[0], &pair[1]);
        let Some(step) = after.step.as_ref() else {
            return Ok(None);
        };
        let delay = step_delay(timed, &after.stamp, &before.stamp, step.operation(), ctx)
            .map_err(|stop| stop_refusal(ctx, stop))?;
        let stopped = core::cell::RefCell::new(None);
        let moved = behaviour.advance_where(
            timed,
            &delay,
            |candidate, state| {
                candidate.transition() == step.transition()
                    && match timed.state_key(state, &probe) {
                        Ok(state_key) => state_key == after.state_key,
                        Err(ModelKeyError::Stopped(stop)) => {
                            stopped.borrow_mut().get_or_insert(stop);
                            false
                        }
                        Err(_) => false,
                    }
            },
            ctx,
        );
        if let Some(stop) = stopped.into_inner() {
            return Err(ReplayRefusal::Stopped(Box::new(stop)));
        }
        match moved {
            Ok(()) => {}
            Err(MoveRefusal::Stopped(stop)) => match carried(stop, ctx) {
                Some(refusal) => return Err(refusal),
                None => return Ok(None),
            },
            Err(MoveRefusal::TraceStopped(record)) => return Err(ReplayRefusal::Stopped(record)),
            Err(_) => return Ok(None),
        }
    }
    Ok(Some(behaviour))
}

/// FR-133 over a timed loop: the identities enabled at some instant of
/// each window of the repetition every later one reads alike, against the
/// step that ends it. `None` when the subject cannot decide one.
fn timed_hints(
    timed: &TimedSystem<'_, '_>,
    behaviour: &TimedBehaviour,
    lasso: &Lasso,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Vec<StrongFairnessHint>>, ReplayRefusal> {
    let stutter_delay = stutter_delay(timed, ctx)?;
    let Some(windows) = decided(
        timed.loop_enabled(behaviour, lasso.entry, &stutter_delay, ctx),
        ctx,
    )?
    else {
        return Ok(None);
    };
    let mut enabled: Vec<Vec<filament_semantic_value::model_transition::ModelTransition>> =
        Vec::new();
    grow(&mut enabled, windows.len(), ctx)?;
    for steps in windows {
        let mut identities = Vec::new();
        grow(&mut identities, steps.len(), ctx)?;
        identities.extend(steps.iter().map(|step| step.transition().clone()));
        enabled.push(identities);
    }
    let positions = behaviour.positions();
    let mut states: Vec<HintState<'_>> = Vec::new();
    grow(&mut states, enabled.len(), ctx)?;
    states.extend(enabled.iter().enumerate().map(|(position, enabled)| {
        HintState {
            position,
            enabled,
            taken: positions
                .get(lasso.entry + position + 1)
                .and_then(|next| next.step())
                .map(GuardedStep::transition),
        }
    }));
    Ok(Some(hints_of(timed.system(), &states)))
}

/// The delay of one idle-tail stutter: one unit, or the tick period.
fn stutter_delay(
    timed: &TimedSystem<'_, '_>,
    ctx: &EvalContext<'_>,
) -> Result<Rational, ReplayRefusal> {
    match timed.tick_period() {
        Some(period) => ops::copy_rational(period, ctx),
        None => ops::whole(&Integer::one(), ctx),
    }
    .map_err(|stop| stop_refusal(ctx, stop))
}

/// Re-execute the prefix from its initial timed state, every clock at 0.
/// `None` when the timed subject cannot decide a step.
fn replay_prefix(
    timed: &TimedSystem<'_, '_>,
    payload: &TemporalCounterexample,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Vec<TimedPosition>>, ReplayRefusal> {
    let initial = timed
        .initial(ctx)
        .map_err(crate::model_check::replay::native_construction)?;
    let count = initial.len();
    let state = initial
        .into_iter()
        .nth(payload.initial_state)
        .ok_or_else(|| {
            refused(ModelTraceRefusal::InitialState {
                index: payload.initial_state,
                count,
            })
        })?;
    let state_key = timed_state_key(timed, &state, ctx)?;
    let mut positions = Vec::new();
    grow(&mut positions, payload.prefix.len().saturating_add(1), ctx)?;
    positions.push(TimedPosition {
        state,
        stamp: zero(ctx)?,
        state_key,
        step: None,
    });
    for (index, step) in payload.prefix.iter().enumerate() {
        let current = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let delay = step
            .delay
            .as_ref()
            .ok_or_else(|| refused(ModelTraceRefusal::MissingDelay { step: Some(index) }))?;
        let Some(delayed) = delay_by(timed, &current.state, delay, Some(index), ctx)? else {
            return Ok(None);
        };
        let Some(guarded) = decided(timed.guarded_steps(delayed.discrete(), ctx), ctx)? else {
            return Ok(None);
        };
        let mut named = Vec::new();
        let mut enabled = false;
        let mut reached = None;
        let mut state_keys = Vec::new();
        for candidate in guarded
            .iter()
            .filter(|candidate| candidate.transition() == &step.transition)
        {
            grow(&mut named, 1, ctx)?;
            named.push(candidate);
            let mut holds = false;
            for part in candidate.parts() {
                let mut all = true;
                for constraint in part {
                    if !constraint
                        .holds(delayed.clocks(), ctx.bounds(), ctx.builder())
                        .map_err(|stop| stop_refusal(ctx, stop))?
                    {
                        all = false;
                        break;
                    }
                }
                if all {
                    holds = true;
                    break;
                }
            }
            if !holds {
                continue;
            }
            enabled = true;
            let reset = candidate
                .reset(delayed.clocks(), ctx.bounds(), ctx.builder())
                .map_err(|stop| stop_refusal(ctx, stop))?;
            let next = TimedState::new(candidate.post().clone(), reset);
            let state_key = timed_state_key(timed, &next, ctx)?;
            if state_key == step.post_state {
                reached = Some((candidate, next, state_key));
                break;
            }
            grow(&mut state_keys, 1, ctx)?;
            state_keys.push(state_key);
        }
        if !enabled {
            // Enabled by no data precondition, or by one whose clock guard
            // fails after the delay.
            return Err(refused(match named.first() {
                None => ModelTraceRefusal::NotEnabled {
                    step: index,
                    transition: Box::new(step.transition.clone()),
                },
                Some(candidate) => ModelTraceRefusal::GuardFails {
                    step: index,
                    transition: Box::new(step.transition.clone()),
                    guards: candidate.guards().to_vec(),
                },
            }));
        }
        let (candidate, next, state_key) = reached.ok_or_else(|| {
            refused(ModelTraceRefusal::PostState {
                step: index,
                recorded: step.post_state.clone(),
                reached: state_keys,
            })
        })?;
        match decided(timed.broken_invariant(&next, ctx), ctx)? {
            Some(None) => {}
            Some(Some(invariant)) => {
                return Err(refused(ModelTraceRefusal::TargetInvariant {
                    step: index,
                    invariant,
                }))
            }
            None => return Ok(None),
        }
        let mut stamp = ops::rational(RationalArithmetic::Add(&current.stamp, delay), ctx)
            .map_err(|stop| stop_refusal(ctx, stop))?;
        if let Some(tick) = timed.tick_of(candidate.operation()) {
            stamp = ops::rational(RationalArithmetic::Add(&stamp, tick), ctx)
                .map_err(|stop| stop_refusal(ctx, stop))?;
        }
        positions.push(TimedPosition {
            state: next,
            stamp,
            state_key,
            step: Some(candidate.clone()),
        });
    }
    Ok(Some(positions))
}

/// Each replayed position's discrete state with its state key, and its timed
/// state.
pub(crate) type TimedPrefix = (Vec<Position>, Vec<TimedState>);

/// FSpec FR-430: `payload`'s prefix re-executed over time by FR-237's rules
/// (each delay admissible, each step enabled after it, each post-state
/// state key the recorded one, each target invariant holding), a lasso's loop
/// closing with a positive total delay: every
/// position's discrete state with its state key, and its timed state; `None`
/// when the subject cannot decide a step.
///
/// # Errors
///
/// As FR-237's prefix replay refuses.
pub(crate) fn timed_prefix(
    timed: &TimedSystem<'_, '_>,
    payload: &TemporalCounterexample,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TimedPrefix>, ReplayRefusal> {
    let Some(replayed) = replay_prefix(timed, payload, ctx)? else {
        return Ok(None);
    };
    let system = timed.system();
    let mut positions = Vec::new();
    let mut states = Vec::new();
    grow(&mut positions, replayed.len(), ctx)?;
    grow(&mut states, replayed.len(), ctx)?;
    for position in &replayed {
        let state = position.state.discrete().clone();
        let state_key = state_key_of(system, &state, ctx)?;
        positions.push(Position { state, state_key });
        states.push(position.state.clone());
    }
    // A lasso's loop closes over time (FR-237 "Lasso").
    if let Some(lasso) = payload.lasso.as_ref() {
        close_loop(timed, &replayed, &positions, lasso, ctx)?;
    }
    Ok(Some((positions, states)))
}

fn timed_state_key(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::StateKey, ReplayRefusal> {
    timed.state_key(state, ctx).map_err(|error| match error {
        ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested,
        }) => ReplayRefusal::NativeExpansion(fsl_eval::simulation::ExpansionFailure::allocation(
            requested,
        )),
        ModelKeyError::Stopped(stop) => ReplayRefusal::Stopped(Box::new(stop)),
        ModelKeyError::KernelFailure(failure) => {
            ReplayRefusal::NativeExpansion(crate::state_key_failure(failure))
        }
        _ => fault("replayed-timed-state-encodes"),
    })
}

/// The state a delay by `delay` reaches from `state`, refusing one that is
/// not admissible there; `None` when the subject cannot decide it.
fn delay_by(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    delay: &Rational,
    step: Option<usize>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TimedState>, ReplayRefusal> {
    let Some(delayed) = decided(timed.delay(state, delay, ctx), ctx)? else {
        return Ok(None);
    };
    if let Some(delayed) = delayed {
        return Ok(Some(delayed));
    }
    let negative = ops::order(delay, &zero(ctx)?, ctx).map_err(|stop| stop_refusal(ctx, stop))?
        == Ordering::Less;
    let bar = if negative {
        DelayBar::Negative
    } else if timed.tick_period().is_some() {
        DelayBar::TickSource
    } else {
        match decided(timed.is_urgent(state.discrete(), ctx), ctx)? {
            Some(true) => DelayBar::Urgent,
            Some(false) => {
                // Invariants are upper bounds: the delay's end breaks one.
                let clocks = state
                    .clocks()
                    .delayed(delay, ctx.bounds(), ctx.builder())
                    .map_err(|stop| stop_refusal(ctx, stop))?;
                let end = TimedState::new(state.discrete().clone(), clocks);
                match decided(timed.broken_invariant(&end, ctx), ctx)? {
                    Some(Some(invariant)) => DelayBar::TimeInvariant(invariant),
                    Some(None) => return Err(fault("an-inadmissible-delay-has-a-bar")),
                    None => return Ok(None),
                }
            }
            None => return Ok(None),
        }
    };
    let recorded = ops::copy_rational(delay, ctx).map_err(|stop| stop_refusal(ctx, stop))?;
    Err(refused(ModelTraceRefusal::DelayNotAdmissible {
        step,
        delay: recorded,
        bar,
    }))
}

/// FR-237 "Lasso" over FR-236's timed lasso: a loop of steps ends at its
/// entry's discrete state after a positive total delay, each clock the
/// loop resets at its entry value and each clock it never resets above
/// every constant of the model at entry, so it runs free; a
/// terminal-stutter loop stands where the idle tail lets time diverge
/// (FR-231): a quiescent state, or under a tick source a terminal one.
/// `discrete` holds each position's discrete state key.
#[implements("FR-236-AC-3")]
fn close_loop(
    timed: &TimedSystem<'_, '_>,
    positions: &[TimedPosition],
    discrete: &[Position],
    lasso: &Lasso,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let steps = positions.len() - 1;
    let open = || {
        refused(ModelTraceRefusal::LoopOpen {
            entry: lasso.entry,
            steps,
        })
    };
    let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
    if lasso.terminal_stutter {
        if lasso.entry != steps {
            return Err(open());
        }
        // Under a tick source the idle tail is a terminal state's stutter,
        // which ticks; under a dense source, a quiescent state's.
        let idles = match timed.tick_period() {
            Some(_) => timed.steps(&last.state, ctx).map(|steps| steps.is_empty()),
            None => timed.is_quiescent(last.state.discrete(), ctx),
        };
        return match decided(idles, ctx)? {
            Some(true) => Ok(()),
            Some(false) | None => Err(refused(ModelTraceRefusal::StutterNotTerminal {
                position: steps,
            })),
        };
    }
    let entry = positions.get(lasso.entry).ok_or_else(open)?;
    let same_discrete = discrete
        .get(lasso.entry)
        .zip(discrete.last())
        .is_some_and(|(entry, last)| entry.state_key == last.state_key);
    if lasso.entry >= steps || !same_discrete {
        return Err(open());
    }
    if ops::order(&last.stamp, &entry.stamp, ctx).map_err(|stop| stop_refusal(ctx, stop))?
        != Ordering::Greater
    {
        return Err(refused(ModelTraceRefusal::LoopZeroDelay {
            entry: lasso.entry,
        }));
    }
    // The largest constant of the model, by the core's own walk.
    let mut ceiling: Option<&Rational> = None;
    for constant in model_constants(timed) {
        let greater = match ceiling {
            None => true,
            Some(current) => {
                ops::order(constant, current, ctx).map_err(|stop| stop_refusal(ctx, stop))?
                    == Ordering::Greater
            }
        };
        if greater {
            ceiling = Some(constant);
        }
    }
    let zero = zero(ctx)?;
    let ceiling = ceiling.unwrap_or(&zero);
    let looped = &positions[lasso.entry + 1..];
    let entry_clocks = entry.state.clocks().values();
    let last_clocks = last.state.clocks().values();
    for (place, (at_entry, at_end)) in entry_clocks.iter().zip(last_clocks).enumerate() {
        let reset = looped.iter().any(|position| {
            position.step.as_ref().is_some_and(|step| {
                // A carried place takes another place's value: the step
                // sets it, as a reset does.
                step.resets().iter().any(|(reset, _)| *reset == place)
                    || step.carries().iter().any(|(carried, _)| *carried == place)
            })
        });
        let closes = if reset {
            at_entry == at_end
        } else {
            ops::order(at_entry, ceiling, ctx).map_err(|stop| stop_refusal(ctx, stop))?
                == Ordering::Greater
        };
        if !closes {
            return Err(open());
        }
    }
    Ok(())
}

/// The fairness of a timed lasso.
enum Fairness {
    Fair,
    Unfair(FairnessConstraint),
    NoValue,
}

/// FR-232 "Fairness over time": the first constraint of `fairness` the
/// lasso's loop is unfair under, read over the replayed behaviour (each step
/// the recorded successor). A weak constraint fails when, from some
/// repetition on, it stays enabled at every instant of the loop while the
/// loop takes none of its steps; a strong one, when it is enabled at some
/// instant of infinitely many repetitions while the loop takes none of its
/// steps. An `each` constraint is one per transition identity of its
/// operation.
fn unfair(
    timed: &TimedSystem<'_, '_>,
    behaviour: &TimedBehaviour,
    lasso: &Lasso,
    fairness: &[FairnessConstraint],
    ctx: &mut EvalContext<'_>,
) -> Result<Fairness, ReplayRefusal> {
    if fairness.is_empty() {
        return Ok(Fairness::Fair);
    }
    let system = timed.system();
    let stutter_delay = stutter_delay(timed, ctx)?;
    let positions = behaviour.positions();
    let looped = &positions[lasso.entry.min(positions.len() - 1)..];
    for constraint in fairness {
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| fault("a-recompiled-fairness-names-a-declared-operation"))?;
        let mut identities = Vec::new();
        match constraint.granularity() {
            FairnessGranularity::Whole => identities.push(None),
            FairnessGranularity::Each => {
                for position in looped {
                    let Some(steps) =
                        decided(timed.guarded_steps(position.state().discrete(), ctx), ctx)?
                    else {
                        return Ok(Fairness::NoValue);
                    };
                    for step in steps {
                        if step.operation() == text
                            && !identities.contains(&Some(step.transition().clone()))
                        {
                            grow(&mut identities, 1, ctx)?;
                            identities.push(Some(step.transition().clone()));
                        }
                    }
                }
            }
        }
        for identity in identities {
            let constrained = |step: &GuardedStep| {
                step.operation() == text
                    && identity.as_ref().is_none_or(|id| step.transition() == id)
            };
            let fair = match constraint.kind() {
                FairnessKind::Weak => {
                    timed.weakly_fair(behaviour, lasso.entry, &stutter_delay, constrained, ctx)
                }
                FairnessKind::Strong => {
                    timed.strongly_fair(behaviour, lasso.entry, &stutter_delay, constrained, ctx)
                }
            };
            match decided(fair, ctx)? {
                Some(true) => {}
                Some(false) => return Ok(Fairness::Unfair(constraint.clone())),
                None => return Ok(Fairness::NoValue),
            }
        }
    }
    Ok(Fairness::Fair)
}

/// Copies of `positions`' stamps under the route's bounds.
fn stamps(
    positions: &[TimedPosition],
    ctx: &EvalContext<'_>,
) -> Result<Vec<Rational>, ReplayRefusal> {
    let mut stamps = Vec::new();
    grow(&mut stamps, positions.len(), ctx)?;
    for position in positions {
        stamps.push(
            ops::copy_rational(&position.stamp, ctx).map_err(|stop| stop_refusal(ctx, stop))?,
        );
    }
    Ok(stamps)
}

/// The timed trace of the replayed positions: a lasso's loop re-enters its
/// entry after the loop's total delay, an idle tail repeats the last
/// position after one unit (or a tick), and a finite prefix ends. The inner
/// refusal is the trace's own.
fn trace_of(
    timed: &TimedSystem<'_, '_>,
    payload: &TemporalCounterexample,
    replayed: &[TimedPosition],
    ctx: &EvalContext<'_>,
) -> Result<Result<(TimedTrace, usize), TemporalRefusal>, ReplayRefusal> {
    Ok(match payload.lasso.as_ref() {
        None => TimedTrace::new(stamps(replayed, ctx)?, ctx).map(|trace| (trace, replayed.len())),
        Some(lasso) if lasso.terminal_stutter => {
            let delay = stutter_delay(timed, ctx)?;
            let last = position_of(replayed.len() - 1);
            TimedTrace::lasso(stamps(replayed, ctx)?, last, delay, ctx)
                .map(|trace| (trace, replayed.len()))
        }
        Some(lasso) => {
            // The last position is the entry's again.
            let represented = replayed.len() - 1;
            let delay = ops::rational(
                RationalArithmetic::Subtract(
                    &replayed[represented].stamp,
                    &replayed[lasso.entry].stamp,
                ),
                ctx,
            )
            .map_err(|stop| stop_refusal(ctx, stop))?;
            TimedTrace::lasso(
                stamps(&replayed[..represented], ctx)?,
                position_of(lasso.entry),
                delay,
                ctx,
            )
            .map(|trace| (trace, represented))
        }
    })
}

/// FR-237 "Evaluation" under the timed profile: the formula over the timed
/// lasso (FR-231), `false` at the origin reproducing.
#[implements("FSpec-FR-331-AC-87")]
fn timed_formula(
    timed: &TimedSystem<'_, '_>,
    payload: &TemporalCounterexample,
    positions: &[Position],
    replayed: &[TimedPosition],
    formula: &FormulaReplay<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let (trace, represented) = match trace_of(timed, payload, replayed, ctx)? {
        Ok(built) => built,
        Err(refusal) => {
            return match temporal_stop(&refusal) {
                Some(stopped) => Err(stopped),
                None => Ok(no_value()),
            }
        }
    };
    let mut letters = replayed_letters(
        timed.system(),
        payload,
        &positions[..represented],
        formula.letters,
    )?;
    let evaluator_clause = formula.clause;
    Ok(
        match evaluate_timed_at(
            evaluator_clause,
            &trace,
            TemporalPosition::new(0),
            &mut letters,
            ctx,
        ) {
            Ok(TemporalOutcome::Violated { .. }) => ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                trace_position: payload.trace_position(),
            },
            Ok(TemporalOutcome::Holds) => disagrees(Category::Success),
            Ok(TemporalOutcome::FamilyIncomplete(cause)) => {
                ModelTraceObservation::FamilyIncomplete(*cause)
            }
            Ok(TemporalOutcome::FamilyIncompleteShared(cause)) => {
                ModelTraceObservation::FamilyIncompleteShared(cause)
            }
            Ok(TemporalOutcome::Incomplete(record)) => return Err(ReplayRefusal::Stopped(record)),
            Ok(_) => no_value(),
            Err(TemporalRefusal::Stopped(record)) => return Err(ReplayRefusal::Stopped(record)),
            Err(
                refusal @ (TemporalRefusal::NativeConstruction(_)
                | TemporalRefusal::PopulationRefused { .. }),
            ) => return Err(ReplayRefusal::ObservedTemporalRefusal(refusal)),
            Err(TemporalRefusal::Fault(_)) => return Err(fault("temporal-evaluation")),
            Err(_) => no_value(),
        },
    )
}

/// ADR-018 UE-5 under the timed profile: the first undefined reading of
/// the clause's letters along the timed trace.
fn timed_undefined_letter(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    positions: &[Position],
    replayed: &[TimedPosition],
    formula: &FormulaReplay<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<LetterRead, ReplayRefusal> {
    let trace = match TimedTrace::new(stamps(replayed, ctx)?, ctx) {
        Ok(trace) => trace,
        Err(refusal) => {
            return match temporal_stop(&refusal) {
                Some(stopped) => Err(stopped),
                None => Ok(LetterRead::NoValue),
            }
        }
    };
    let mut letters = replayed_letters(system, payload, positions, formula.letters)?;
    read_first_undefined(&trace, formula, &mut letters, ctx)
}

#[implements("FSpec-FR-331-AC-87")]
fn read_first_undefined<S: fsl_eval::simulation::SubjectSystem>(
    trace: &TimedTrace,
    formula: &FormulaReplay<'_>,
    letters: &mut super::ReplayedLetters<'_, S>,
    ctx: &mut EvalContext<'_>,
) -> Result<LetterRead, ReplayRefusal> {
    let evaluator_clause = formula.clause;
    match evaluate_timed_at(
        evaluator_clause,
        trace,
        TemporalPosition::new(0),
        letters,
        ctx,
    ) {
        Ok(TemporalOutcome::Undefined(undefined)) => {
            let Some((position, locus)) = letters.undefined.take() else {
                return Err(fault("an-undefined-letter-names-its-locus"));
            };
            if position != undefined.at.index() {
                return Err(fault("the-first-undefined-letter-is-the-evaluators"));
            }
            let position = usize::try_from(position)
                .map_err(|_| fault("an-undefined-position-is-a-position"))?;
            Ok(LetterRead::Read(Some(UndefinedLetter {
                position,
                locus,
                cause: undefined.cause,
            })))
        }
        Err(TemporalRefusal::Stopped(record)) => Err(ReplayRefusal::Stopped(record)),
        Err(
            refusal @ (TemporalRefusal::NativeConstruction(_)
            | TemporalRefusal::PopulationRefused { .. }),
        ) => Err(ReplayRefusal::ObservedTemporalRefusal(refusal)),
        Err(TemporalRefusal::Fault(_)) => Err(fault("temporal-evaluation")),
        Ok(TemporalOutcome::FamilyIncomplete(cause)) => Ok(LetterRead::Settled(
            ModelTraceObservation::FamilyIncomplete(*cause),
        )),
        Ok(TemporalOutcome::FamilyIncompleteShared(cause)) => Ok(LetterRead::Settled(
            ModelTraceObservation::FamilyIncompleteShared(cause),
        )),
        Ok(TemporalOutcome::Incomplete(record)) => Err(ReplayRefusal::Stopped(record)),
        Ok(TemporalOutcome::WindowLimitReached(_)) | Err(_) => Ok(LetterRead::NoValue),
        Ok(_) => Ok(LetterRead::Read(None)),
    }
}

/// FR-237 "Undefined evaluation": FR-128's comparison of the first
/// undefined evaluation over the model states, and the claimed position's
/// time stamp and clock valuation against the replayed ones.
#[implements("FR-237-AC-18")]
fn timed_undefined(
    timed: &TimedSystem<'_, '_>,
    payload: &TemporalCounterexample,
    positions: &[Position],
    replayed: &[TimedPosition],
    claimed: &UndefinedEvaluation,
    reads: &ItemReads,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let system = timed.system();
    let mut untimed = claimed
        .copy_within(ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))?;
    untimed.site.time = None;
    let settlement = if matches!(reads, ItemReads::Deadlock) {
        match first_timed_undefined(timed, positions, replayed, ctx)? {
            super::FirstUndefined::Found(found) if found == untimed => {
                ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Undefined(found),
                    trace_position: payload.trace_position(),
                }
            }
            super::FirstUndefined::Found(_) => disagrees(Category::Violation),
            super::FirstUndefined::Settled(settlement) => settlement,
            super::FirstUndefined::None => disagrees(Category::Success),
        }
    } else {
        undefined(system, system, payload, positions, &untimed, reads, ctx)?
    };
    let ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Undefined(found),
        trace_position,
    } = settlement
    else {
        return Ok(settlement);
    };
    let at = usize::try_from(found.site.position)
        .ok()
        .and_then(|at| replayed.get(at))
        .ok_or_else(|| fault("an-undefined-position-is-replayed"))?;
    let mut present: Vec<Rational> = Vec::new();
    for (place, value) in timed.places().iter().zip(at.state.clocks().values()) {
        if place.present(at.state.discrete()) {
            grow(&mut present, 1, ctx)?;
            present.push(ops::copy_rational(value, ctx).map_err(|stop| stop_refusal(ctx, stop))?);
        }
    }
    let time = Some(Box::new(TimedPoint {
        stamp: ops::copy_rational(&at.stamp, ctx).map_err(|stop| stop_refusal(ctx, stop))?,
        clocks: present,
    }));
    if claimed.site.time != time {
        return Ok(ModelTraceObservation::Inconclusive(disagreement(
            Category::Violation,
        )));
    }
    Ok(ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Undefined(
            claimed
                .copy_within(ctx.bounds(), ctx.builder())
                .map_err(|stop| stop_refusal(ctx, stop))?,
        ),
        trace_position,
    })
}

/// A derived timed item's contracts precede its terminal predicate at each
/// replayed position. Terminality uses timed enabledness at that valuation.
#[implements("FR-237-AC-18")]
fn first_timed_undefined(
    timed: &TimedSystem<'_, '_>,
    positions: &[Position],
    replayed: &[TimedPosition],
    ctx: &mut EvalContext<'_>,
) -> Result<super::FirstUndefined, ReplayRefusal> {
    use fsl_eval::simulation::model::{TerminalClass, TimedTerminalClass};
    for (index, (position, at)) in positions.iter().zip(replayed).enumerate() {
        let site = |locus, transition| super::UndefinedSite {
            position: position_of(index),
            state_key: position.state_key.clone(),
            locus,
            transition,
            time: None,
        };
        let (expansion, _) = match super::expand_bounded(timed.system(), &position.state, ctx)? {
            Ok(bounded) => bounded,
            Err(_) => return Ok(super::FirstUndefined::Settled(no_value())),
        };
        if let Some((locus, transition, cause)) =
            super::undefined::first_undefined(&expansion.findings)
        {
            return Ok(super::FirstUndefined::Found(UndefinedEvaluation {
                site: site(locus, transition),
                cause,
            }));
        }
        match timed.terminal_class(&at.state, ctx) {
            Ok(TimedTerminalClass::Quiescent(TerminalClass::Undefined { model, cause })) => {
                return Ok(super::FirstUndefined::Found(UndefinedEvaluation {
                    site: site(super::UndefinedLocus::Terminal(model), None),
                    cause,
                }));
            }
            Err(TimedStop::Expansion(stop)) if stop.is_internal_failure() => {
                return Err(fault("terminal-predicate"));
            }
            Err(stop) => {
                return match carried(stop, ctx) {
                    Some(refusal) => Err(refusal),
                    None => Ok(super::FirstUndefined::Settled(no_value())),
                };
            }
            Ok(TimedTerminalClass::Quiescent(TerminalClass::Undecided { .. })) => {
                return Ok(super::FirstUndefined::Settled(no_value()));
            }
            Ok(_) => {}
        }
    }
    Ok(super::FirstUndefined::None)
}

/// FR-237 "Arm selection" for `kind: TimeLock`: after the prefix and its
/// `final_delay`, a state that admits no positive delay and enables no
/// transition identity is a local time-lock and reproduces; any other
/// state takes the non-local arm, whose fresh exploration reproduces when
/// it completes with no time-divergent continuation.
#[implements("FR-237-AC-17")]
fn time_lock(
    timed: &TimedSystem<'_, '_>,
    payload: &TemporalCounterexample,
    last: &TimedPosition,
    exploration: &ExplorationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let delay = payload
        .final_delay
        .as_ref()
        .ok_or_else(|| refused(ModelTraceRefusal::MissingDelay { step: None }))?;
    let Some(locked) = delay_by(timed, &last.state, delay, None, ctx)? else {
        return Ok(no_value());
    };
    let reproduced = ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Truth(false),
        trace_position: payload.trace_position(),
    };
    let Some(admissible) = decided(timed.admissible_delays(&locked, ctx), ctx)? else {
        return Ok(no_value());
    };
    let positive = match admissible.upper() {
        None => true,
        Some((upper, _)) => {
            ops::order(upper, &zero(ctx)?, ctx).map_err(|stop| stop_refusal(ctx, stop))?
                == Ordering::Greater
        }
    };
    let Some(steps) = decided(timed.steps(&locked, ctx), ctx)? else {
        return Ok(no_value());
    };
    if !positive && steps.is_empty() && timed.tick_period().is_none() {
        return Ok(reproduced);
    }
    Ok(match explore(timed, &locked, exploration, ctx) {
        Ok(Closure::Locked) => reproduced,
        Ok(Closure::Divergent) => {
            ModelTraceObservation::Inconclusive(disagreement(Category::Success))
        }
        Ok(Closure::Stopped { states, count }) => stopped(exploration, states, count),
        Err(crate::certificate::timed_explore::ExploreStop::Stopped(record)) => {
            return Err(ReplayRefusal::Stopped(record))
        }
        // A physical kernel failure is carried unchanged, never a verdict.
        Err(crate::certificate::timed_explore::ExploreStop::Physical(stop)) => {
            return Err(ReplayRefusal::ValueMaterialization(stop))
        }
        Err(_) => no_value(),
    })
}

/// FR-237 "Admitted endpoint": `settlement`, a reproduced finite violation,
/// stands only where the last replayed state has a time-divergent
/// continuation; one with none settles `inconclusive`, and a limit stops
/// the replay.
#[implements("FR-237-AC-17")]
fn admitted(
    timed: &TimedSystem<'_, '_>,
    last: &TimedState,
    exploration: &ExplorationLimits,
    settlement: ModelTraceObservation,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    Ok(match explore(timed, last, exploration, ctx) {
        Ok(Closure::Divergent) => settlement,
        Ok(Closure::Locked) => ModelTraceObservation::Inconclusive(disagreement(Category::Success)),
        Ok(Closure::Stopped { states, count }) => stopped(exploration, states, count),
        Err(crate::certificate::timed_explore::ExploreStop::Stopped(record)) => {
            return Err(ReplayRefusal::Stopped(record))
        }
        // A physical kernel failure is carried unchanged, never a verdict.
        Err(crate::certificate::timed_explore::ExploreStop::Physical(stop)) => {
            return Err(ReplayRefusal::ValueMaterialization(stop))
        }
        Err(_) => no_value(),
    })
}

fn stopped(exploration: &ExplorationLimits, states: bool, count: u64) -> ModelTraceObservation {
    let needed = Some(fsl_foundation::stop_record::StopNeeded {
        amount: filament_exact::Needed::Exact(count),
        unit: fsl_foundation::stop_record::StopUnit::Count,
    });
    ModelTraceObservation::Stopped {
        stop: if states {
            ModelCheckLimit::MaxStates.stop_record(widen(exploration.max_states), needed)
        } else {
            ModelCheckLimit::MaxTransitions.stop_record(widen(exploration.max_transitions), needed)
        },
        count: Some(count),
    }
}
