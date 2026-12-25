// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-232 (ADR-026 TD-3 to TD-5): enabledness, terminal states, time-locks
//! and weak fairness read over time, at a timed state and across the delays
//! that leave it.
//!
//! Every clock advances at rate 1 during a delay, so an atomic constraint
//! over a clock that is not reset holds on a half-line of delays; a convex
//! part or an applicable time invariant holds on the intersection of its
//! half-lines, an interval; a step is enabled on the union of its parts'
//! intervals. The reading is exact: each end point is a rational and keeps
//! whether it is included.

use crate::context::EvalContext;
use crate::simulation::model::ModelKeyError;
use crate::temporal::Numbers;
use filament_exact::{Rational, Stop, StorageBox, StorageLease};
use fsl_eval_kernel::try_sort_by;
use fsl_foundation::diagnostic::EncodingRefusal;
use std::cmp::Ordering;

use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::CheckedClockConstraint;
use filament_checked::model::timed::CheckedClockGuardPart;
use filament_checked::model::timed::CheckedClockWritten;
use filament_checked::model::timed::ClockPlaceStep;
use ix_trace_rs::implements;

use super::{GuardedStep, PlaceConstraint, TimedState, TimedStop, TimedSystem};
use crate::simulation::model::TerminalClass;

/// An interval of delays, `lower` to `upper`, each end with whether it is
/// included; no `upper` is unbounded above. Its ends are held in storage
/// boxes, so a copy of the interval shares them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DelayInterval {
    lower: (StorageBox<Rational>, bool),
    upper: Option<(StorageBox<Rational>, bool)>,
}

/// One enabled transition and the finite union of delays at which its clock
/// guard and the state's invariant admit it (FR-253, SD-2).
#[derive(Clone, Debug)]
pub struct ScheduledWindow {
    /// The concrete transition, including its selected arguments.
    pub transition: GuardedStep,
    /// The position of the delay law declared for this operation among the
    /// model's declared delays ([`TimedSystem::delay_law`]); `None` means
    /// its delay is free and must be chosen by a scheduler.
    pub delay_law: Option<usize>,
    /// The operation's window, in ascending interval order.
    pub intervals: Vec<DelayInterval>,
}

/// `value` held under the bounds of `ctx`.
fn held(value: Rational, ctx: &EvalContext<'_>) -> Result<StorageBox<Rational>, Stop> {
    StorageBox::admitted(value, ctx.bounds(), ctx.builder())
}

/// The delay 0 held under the bounds of `ctx`.
fn held_zero(ctx: &EvalContext<'_>) -> Result<StorageBox<Rational>, Stop> {
    held(Numbers::of(ctx).zero()?, ctx)
}

impl DelayInterval {
    /// Every delay `>= 0`.
    fn all(ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        Ok(Self {
            lower: (held_zero(ctx)?, true),
            upper: None,
        })
    }

    /// `[lower, upper]`, its ends copied under the bounds of `ctx`.
    pub(crate) fn closed(
        lower: &Rational,
        upper: &Rational,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, Stop> {
        let numbers = Numbers::of(ctx);
        Ok(Self {
            lower: (held(numbers.copy(lower)?, ctx)?, true),
            upper: Some((held(numbers.copy(upper)?, ctx)?, true)),
        })
    }

    /// An interval with each end and whether it is included.
    #[cfg(test)]
    pub(crate) fn between(
        lower: (StorageBox<Rational>, bool),
        upper: Option<(StorageBox<Rational>, bool)>,
    ) -> Self {
        Self { lower, upper }
    }

    /// Whether the interval has positive length.
    pub(crate) fn has_length(&self, ctx: &EvalContext<'_>) -> Result<bool, Stop> {
        match &self.upper {
            None => Ok(true),
            Some((upper, _)) => {
                Ok(Numbers::of(ctx).order(upper, &self.lower.0)? == Ordering::Greater)
            }
        }
    }

    /// The union of the non-empty `intervals`, in time order, as intervals
    /// that share no delay. Two that meet at an end join only when one of
    /// them includes it, so an excluded delay stays excluded.
    #[implements("FSpec-FR-420-AC-2")]
    pub(crate) fn union(
        mut intervals: Vec<Self>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Self>, Stop> {
        let numbers = Numbers::of(ctx);
        try_sort_by(&mut intervals, |left, right| {
            let by_value = numbers.order(&left.lower.0, &right.lower.0)?;
            Ok(by_value.then(right.lower.1.cmp(&left.lower.1)))
        })?;
        let mut joined: Vec<Self> = Vec::with_capacity(intervals.len());
        for next in intervals {
            let Some(last) = joined.last_mut() else {
                joined.push(next);
                continue;
            };
            let Some((end, end_closed)) = &last.upper else {
                continue;
            };
            let meets = match numbers.order(&next.lower.0, end)? {
                Ordering::Less => true,
                Ordering::Equal => *end_closed || next.lower.1,
                Ordering::Greater => false,
            };
            if !meets {
                joined.push(next);
                continue;
            }
            let further = match &next.upper {
                None => true,
                Some((upper, closed)) => match numbers.order(upper, end)? {
                    Ordering::Greater => true,
                    Ordering::Equal => *closed,
                    Ordering::Less => false,
                },
            };
            if further {
                last.upper = next.upper;
            }
        }
        Ok(joined)
    }

    /// The least delay, and whether it is included.
    pub fn lower(&self) -> (&Rational, bool) {
        (&self.lower.0, self.lower.1)
    }

    /// The greatest delay and whether it is included; `None` when the
    /// interval is unbounded above.
    pub fn upper(&self) -> Option<(&Rational, bool)> {
        self.upper
            .as_ref()
            .map(|(value, closed)| (&**value, *closed))
    }

    /// Whether the interval holds no delay.
    ///
    /// # Errors
    ///
    /// The stop of the bounded comparison of its ends under `ctx`.
    pub fn is_empty(&self, ctx: &EvalContext<'_>) -> Result<bool, Stop> {
        Ok(match &self.upper {
            None => false,
            Some((upper, closed)) => match Numbers::of(ctx).order(upper, &self.lower.0)? {
                Ordering::Less => true,
                Ordering::Equal => !(*closed && self.lower.1),
                Ordering::Greater => false,
            },
        })
    }

    /// Whether `delay` is in the interval.
    ///
    /// # Errors
    ///
    /// The stop of a bounded comparison under `ctx`.
    pub fn contains(&self, delay: &Rational, ctx: &EvalContext<'_>) -> Result<bool, Stop> {
        let numbers = Numbers::of(ctx);
        let above = match numbers.order(delay, &self.lower.0)? {
            Ordering::Greater => true,
            Ordering::Equal => self.lower.1,
            Ordering::Less => false,
        };
        let below = match &self.upper {
            None => true,
            Some((upper, closed)) => match numbers.order(delay, upper)? {
                Ordering::Less => true,
                Ordering::Equal => *closed,
                Ordering::Greater => false,
            },
        };
        Ok(above && below)
    }

    /// The intersection with `other`.
    ///
    /// # Errors
    ///
    /// The stop of a bounded comparison under `ctx`.
    pub fn meet(&self, other: &Self, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        let numbers = Numbers::of(ctx);
        let lower = match numbers.order(&self.lower.0, &other.lower.0)? {
            Ordering::Greater => self.lower.clone(),
            Ordering::Less => other.lower.clone(),
            Ordering::Equal => (self.lower.0.clone(), self.lower.1 && other.lower.1),
        };
        let upper = match (&self.upper, &other.upper) {
            (None, upper) | (upper, None) => upper.clone(),
            (Some(left), Some(right)) => Some(match numbers.order(&left.0, &right.0)? {
                Ordering::Less => left.clone(),
                Ordering::Greater => right.clone(),
                Ordering::Equal => (left.0.clone(), left.1 && right.1),
            }),
        };
        Ok(Self { lower, upper })
    }

    /// The delays `t` at which `value + t op bound` holds.
    fn of(
        value: &Rational,
        op: ClockOp,
        bound: &Rational,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, Stop> {
        let edge = held(Numbers::of(ctx).sub(bound, value)?, ctx)?;
        Ok(match op {
            ClockOp::Less => Self::below(edge, false, ctx)?,
            ClockOp::LessOrEqual => Self::below(edge, true, ctx)?,
            ClockOp::Equal => Self {
                lower: (edge.clone(), true),
                upper: Some((edge, true)),
            },
            ClockOp::GreaterOrEqual => Self::above(edge, true),
            ClockOp::Greater => Self::above(edge, false),
        })
    }

    fn below(
        edge: StorageBox<Rational>,
        closed: bool,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, Stop> {
        Ok(Self {
            lower: (held_zero(ctx)?, true),
            upper: Some((edge, closed)),
        })
    }

    fn above(edge: StorageBox<Rational>, closed: bool) -> Self {
        Self {
            lower: (edge, closed),
            upper: None,
        }
    }

    /// The empty interval.
    fn none(ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        let zero = held_zero(ctx)?;
        Ok(Self {
            lower: (zero.clone(), false),
            upper: Some((zero, false)),
        })
    }
}

/// Whether the union of `intervals` holds every delay in `[0, delay]`.
fn covers(
    intervals: &[DelayInterval],
    delay: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<bool, Stop> {
    let numbers = Numbers::of(ctx);
    // `[0, reach]` is covered when `included`, `[0, reach)` otherwise.
    let mut reach = held_zero(ctx)?;
    let mut included = false;
    loop {
        ctx.bounds().poll()?;
        let mut grew = false;
        for interval in intervals {
            if interval.is_empty(ctx)? {
                continue;
            }
            let (lower, lower_closed) = &interval.lower;
            let joins = match numbers.order(lower, &reach)? {
                Ordering::Less => true,
                Ordering::Equal => *lower_closed || included,
                Ordering::Greater => false,
            };
            if !joins {
                continue;
            }
            match &interval.upper {
                None => return Ok(true),
                Some((upper, closed)) => {
                    let grows = match numbers.order(upper, &reach)? {
                        Ordering::Greater => true,
                        Ordering::Equal => *closed && !included,
                        Ordering::Less => false,
                    };
                    if grows {
                        reach = upper.clone();
                        included = *closed;
                        grew = true;
                    }
                }
            }
        }
        if !grew {
            return Ok(match numbers.order(&reach, delay)? {
                Ordering::Greater => true,
                Ordering::Equal => included,
                Ordering::Less => false,
            });
        }
    }
}

/// What [`TimedSystem::time_lock`] finds at a timed state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimeLock {
    /// No positive delay is admissible and no discrete step is enabled.
    Local,
    /// A discrete step is enabled, but no timed state that discrete steps
    /// alone reach from it admits a positive delay: every continuation is
    /// Zeno.
    NonLocal,
}

/// The class of a timed state over time (FR-232 "Deadlocks over time").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TimedTerminalClass {
    /// A discrete step is enabled at the state or after an admissible
    /// delay.
    NotTerminal,
    /// The state is terminal and its delay is bounded: a local time-lock
    /// is reached at the bound, which the time-lock-freedom item reports,
    /// not the deadlock-freedom item.
    TimeLock,
    /// The state is terminal and quiescent: FR-124's class of its discrete
    /// state.
    Quiescent(TerminalClass),
}

/// Whether `interval` ends at an instant it includes.
fn upper_included(interval: &DelayInterval) -> bool {
    interval
        .upper
        .as_ref()
        .is_some_and(|(_, included)| *included)
}

impl TimedSystem<'_, '_> {
    /// Every enabled concrete transition with its exact delay window at
    /// `state` (FR-253, SD-2). Each guard part remains a separate interval,
    /// so a disjunctive guard is not widened to its convex hull.
    pub fn scheduled_windows(
        &self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ScheduledWindow>, TimedStop> {
        let admissible = self.admissible_delays(state, ctx)?;
        let mut windows = Vec::new();
        for transition in self.guarded_steps(&state.discrete, ctx)? {
            let mut intervals = Vec::new();
            for window in self.enabled_delays(state, &transition, ctx)? {
                let window = window.meet(&admissible, ctx)?;
                if !window.is_empty(ctx)? {
                    intervals.push(window);
                }
            }
            if intervals.is_empty() {
                continue;
            }
            let delay_law = self
                .system
                .input()
                .probabilistic
                .delays()
                .iter()
                .position(|delay| {
                    let operation = delay.operation();
                    self.system
                        .operation_text(operation.declaring().clone(), operation.name())
                        == Some(transition.operation())
                });
            windows.push(ScheduledWindow {
                transition,
                delay_law,
                intervals,
            });
        }
        Ok(windows)
    }

    /// The delay law of `window`'s operation, `None` for a free delay.
    #[must_use]
    pub fn delay_law(&self, window: &ScheduledWindow) -> Option<&DelayDistribution> {
        let delays = self.system.input().probabilistic.delays();
        Some(delays.get(window.delay_law?)?.distribution())
    }

    /// The delays admissible at `state` (FR-231 "Delay"): `[0, 0]` under a
    /// tick source or at an urgent state, and otherwise every delay at
    /// which each applicable time invariant still holds.
    ///
    /// # Errors
    ///
    /// As [`Self::invariants`] and [`Self::is_urgent`].
    pub fn admissible_delays(
        &self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<DelayInterval, TimedStop> {
        if self.tick.is_some() || self.is_urgent(&state.discrete, ctx)? {
            let zero = held_zero(ctx)?;
            return Ok(DelayInterval {
                lower: (zero.clone(), true),
                upper: Some((zero, true)),
            });
        }
        let invariants = self.invariants(&state.discrete, ctx)?;
        Ok(self.within(&state.clocks, &invariants, &[], ctx)?)
    }

    /// The delays at which every constraint of `constraints` holds of
    /// `clocks + t`, a place of `reset` keeping its reset value.
    fn within(
        &self,
        clocks: &super::ClockValuation,
        constraints: &[PlaceConstraint],
        reset: &[(usize, Rational)],
        ctx: &EvalContext<'_>,
    ) -> Result<DelayInterval, Stop> {
        let mut interval = DelayInterval::all(ctx)?;
        for constraint in constraints {
            let fixed = reset
                .iter()
                .rev()
                .find(|(place, _)| *place == constraint.place())
                .map(|(_, value)| value);
            let Some(value) = clocks.get(constraint.place()) else {
                return DelayInterval::none(ctx);
            };
            let holding = match fixed {
                Some(value) => {
                    let bound = constraint.bound();
                    if constraint
                        .op()
                        .holds(value, bound, ctx.bounds(), ctx.builder())?
                    {
                        DelayInterval::all(ctx)?
                    } else {
                        DelayInterval::none(ctx)?
                    }
                }
                None => DelayInterval::of(value, constraint.op(), constraint.bound(), ctx)?,
            };
            interval = interval.meet(&holding, ctx)?;
        }
        Ok(interval)
    }

    /// The delays after which `step` is enabled from `state` (FR-232
    /// "Fairness over time"): a convex part of its guard holds, and the
    /// timed state it reaches satisfies the time invariants applying there.
    ///
    /// # Errors
    ///
    /// As [`Self::invariants`].
    pub fn enabled_delays(
        &self,
        state: &TimedState,
        step: &GuardedStep,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<DelayInterval>, TimedStop> {
        let invariants = self.invariants(&step.post, ctx)?;
        let target = self.within(&state.clocks, &invariants, &step.resets, ctx)?;
        let mut delays = Vec::new();
        for part in step.parts.iter() {
            let interval = self
                .within(&state.clocks, part, &[], ctx)?
                .meet(&target, ctx)?;
            if !interval.is_empty(ctx)? {
                delays.push(interval);
            }
        }
        Ok(delays)
    }

    /// The class of `state` over time (FR-232 "Deadlocks over time").
    ///
    /// # Errors
    ///
    /// As [`Self::guarded_steps`], [`Self::admissible_delays`] and
    /// [`ModelSystem::terminal_class`](crate::simulation::model::ModelSystem::terminal_class).
    pub fn terminal_class(
        &self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TimedTerminalClass, TimedStop> {
        let admissible = self.admissible_delays(state, ctx)?;
        for step in self.guarded_steps(&state.discrete, ctx)? {
            for interval in self.enabled_delays(state, &step, ctx)? {
                if !interval.meet(&admissible, ctx)?.is_empty(ctx)? {
                    return Ok(TimedTerminalClass::NotTerminal);
                }
            }
        }
        if admissible.upper.is_some() && self.tick.is_none() {
            return Ok(TimedTerminalClass::TimeLock);
        }
        Ok(TimedTerminalClass::Quiescent(self.system.terminal_class(
            &state.discrete,
            false,
            ctx,
        )?))
    }

    /// Whether `state` is a time-lock, and if so whether its delay bound is
    /// attained. `None` when a step is enabled at some admissible delay or the
    /// state is quiescent. `Some(true)` when no step is enabled and time can
    /// flow to the last admissible instant: a locked terminal. `Some(false)`
    /// when no step is enabled and the bound is strict, so time only
    /// approaches it: FR-204 "Time-locks" never makes such a boundary a
    /// terminal state, whether or not the model has operations elsewhere.
    /// Every site that classifies a physical lock reads this one rule.
    ///
    /// # Errors
    ///
    /// As [`Self::terminal_class`].
    #[implements("FR-204-AC-44")]
    pub fn time_lock_attained(
        &self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<bool>, TimedStop> {
        if !matches!(
            self.terminal_class(state, ctx)?,
            TimedTerminalClass::TimeLock
        ) {
            return Ok(None);
        }
        Ok(Some(upper_included(&self.admissible_delays(state, ctx)?)))
    }

    /// Whether the tightest upper bound that `constraints` set on clock
    /// `place` is attained (a closed bound); `false` for a strict bound or no
    /// upper bound. The rule of [`Self::time_lock_attained`] for a clock whose
    /// value is not fixed.
    ///
    /// # Errors
    ///
    /// The stop of a bounded comparison under `ctx`.
    #[implements("FR-204-AC-44")]
    pub fn upper_bound_attained(
        constraints: &[PlaceConstraint],
        place: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, Stop> {
        let zero = Numbers::of(ctx).zero()?;
        let mut tightest = DelayInterval::all(ctx)?;
        for constraint in constraints
            .iter()
            .filter(|constraint| constraint.place() == place)
        {
            let bound = DelayInterval::of(&zero, constraint.op(), constraint.bound(), ctx)?;
            tightest = tightest.meet(&bound, ctx)?;
        }
        Ok(upper_included(&tightest))
    }

    /// Whether every clock that `constraints` bound from above has its
    /// tightest upper bound attained. A state with no step whose clocks are
    /// all closed above can reach an attained end of time; one strict bound
    /// on any clock only approaches it, so no lock is attained (FR-204-AC-44).
    /// A clock with no upper bound is not constrained here.
    ///
    /// # Errors
    ///
    /// The stop of a bounded comparison under `ctx`.
    #[implements("FR-204-AC-44")]
    pub fn upper_bounds_attained(
        constraints: &[PlaceConstraint],
        ctx: &EvalContext<'_>,
    ) -> Result<bool, Stop> {
        for constraint in constraints {
            let above = matches!(
                constraint.op(),
                ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal
            );
            if above && !Self::upper_bound_attained(constraints, constraint.place(), ctx)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// FR-124's `deadlocked` over time: `state` is terminal after every
    /// admissible delay, is quiescent, and no `terminal` declaration
    /// intends it.
    ///
    /// # Errors
    ///
    /// As [`Self::terminal_class`].
    pub fn deadlocked(
        &self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        Ok(matches!(
            self.terminal_class(state, ctx)?,
            TimedTerminalClass::Quiescent(TerminalClass::Deadlocked)
        ))
    }

    /// Whether `state` admits a positive delay.
    fn delays(&self, state: &TimedState, ctx: &mut EvalContext<'_>) -> Result<bool, TimedStop> {
        let admissible = self.admissible_delays(state, ctx)?;
        let Some((upper, _)) = admissible.upper else {
            return Ok(true);
        };
        let numbers = Numbers::of(ctx);
        Ok(numbers.order(&upper, &numbers.zero()?)? == Ordering::Greater)
    }

    /// Whether `state` is a time-lock that time cannot leave: `Local` when no
    /// positive delay is admissible and no step is enabled, `NonLocal` when
    /// a step is enabled but no timed state that discrete steps alone reach
    /// admits a positive delay, at most `budget` such states being visited.
    /// `None` when such a state admits a positive delay, or when `budget`
    /// is spent: a non-local time-lock whose continuations are Zeno through
    /// ever smaller positive delays is the zone engine's to find (FR-239).
    ///
    /// # Errors
    ///
    /// As [`Self::steps`] and [`Self::admissible_delays`].
    pub fn time_lock(
        &self,
        state: &TimedState,
        budget: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<TimeLock>, TimedStop> {
        if self.delays(state, ctx)? {
            return Ok(None);
        }
        let first = self.steps(state, ctx)?;
        if first.is_empty() {
            return Ok(Some(TimeLock::Local));
        }
        // `Rational` caches, so the visited timed states are a list, which
        // `budget` keeps short.
        let mut seen = vec![self.key(state, ctx)?];
        let mut frontier: Vec<TimedState> = first.into_iter().map(|(_, next)| next).collect();
        while let Some(next) = frontier.pop() {
            let key = self.key(&next, ctx)?;
            if seen.contains(&key) {
                continue;
            }
            seen.push(key);
            if seen.len() > budget || self.delays(&next, ctx)? {
                return Ok(None);
            }
            frontier.extend(self.steps(&next, ctx)?.into_iter().map(|(_, after)| after));
        }
        Ok(Some(TimeLock::NonLocal))
    }

    /// A timed state's identity: its canonical key over the discrete state
    /// and the clock valuation.
    fn key(
        &self,
        state: &TimedState,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, TimedStop> {
        self.state_key(state, ctx).map_err(|error| match error {
            ModelKeyError::Stopped(stop) => TimedStop::from(stop),
            ModelKeyError::KernelFailure(failure) => TimedStop::from(failure.0),
            _ => crate::simulation::model::walk::stop(crate::simulation::model::BROKEN).into(),
        })
    }

    /// Whether some step that `constrained` names is enabled at every
    /// instant from `state` through a delay of `delay`.
    fn enabled_throughout(
        &self,
        state: &TimedState,
        delay: &Rational,
        constrained: &impl Fn(&GuardedStep) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        let mut intervals = Vec::new();
        for step in self.guarded_steps(&state.discrete, ctx)? {
            if constrained(&step) {
                intervals.extend(self.enabled_delays(state, &step, ctx)?);
            }
        }
        Ok(covers(&intervals, delay, ctx)?)
    }

    /// Every atomic clock constraint of the model: each guard part's, those
    /// of each quantifier family below it (FR-230 "Family parts"), and each
    /// time invariant's bounds, admitted under the context's bounds and
    /// builder storage before traversal and growth. No constraints are
    /// deduplicated or selected from certificate rows.
    ///
    /// # Errors
    /// Original cancellation and kernel storage stops, size overflow or
    /// allocation failure. No partial constraint vector is returned.
    #[implements("FR-236-AC-3", "FSpec-FR-725-AC-16")]
    pub fn compared_constraints_with_budget(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<&CheckedClockConstraint>, ModelKeyError> {
        self.compared_constraints_in(&mut CallerFunding::new(ctx))
    }

    #[implements("FR-236-AC-3", "FSpec-FR-725-AC-16")]
    fn compared_constraints_in<A: SourceFunding>(
        &self,
        funding: &mut A,
    ) -> Result<Vec<&CheckedClockConstraint>, A::Error> {
        funding.work(1)?;
        let Some(model) = self.timed_model() else {
            return Ok(Vec::new());
        };
        collect_constraints(
            model.guards().iter().map(|guard| guard.parts()),
            model
                .invariants()
                .iter()
                .map(|invariant| invariant.bounds()),
            funding,
        )
    }

    /// Raise each clock field's entry of `largest`, indexed as the model's
    /// clock fields are, to the entry of every field a collection write carries its value into
    /// (FR-230 "Collection-valued writes"), directly or through further
    /// writes: the value is compared with that field's constants after the
    /// write. Every engine's per-field bound or cap is read through this:
    /// `above(after, before)` says whether `after` exceeds `before`, and a
    /// raised entry is a clone of the larger one, so a held value is shared.
    ///
    /// # Errors
    ///
    /// The stop of a comparison, and the original cancellation and kernel
    /// storage stops, size overflow or allocation failure. A later stop may
    /// leave completed monotone raises; callers discard the profile on error.
    #[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    pub fn raise_by_carries_with_budget<T: Clone>(
        &self,
        largest: &mut [T],
        above: impl FnMut(&T, &T) -> Result<bool, Stop>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ModelKeyError> {
        self.raise_by_carries_in(largest, above, &mut CallerFunding::new(ctx))
    }

    /// Raise u64 per-field clock bounds through the original conservative carry
    /// relation. This delegates the same closure as `raise_by_carries`; it does
    /// not establish canonical clock membership or a smaller dependency mask.
    /// Every source visit, capacity, name/path comparison and closure scan uses
    /// the original caller's context. u64 raises copy no heap-owned generic
    /// value.
    ///
    /// # Errors
    /// Original cancellation and kernel storage stops, size overflow or
    /// allocation failure. A later stop may leave completed monotone raises;
    /// callers must discard the unfinished profile on error.
    #[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    pub fn raise_clock_caps_with_budget(
        &self,
        largest: &mut [u64],
        ctx: &EvalContext<'_>,
    ) -> Result<(), ModelKeyError> {
        self.raise_by_carries_in(
            largest,
            |after, before| Ok(after > before),
            &mut CallerFunding::new(ctx),
        )
    }

    #[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    fn raise_by_carries_in<T: Clone>(
        &self,
        largest: &mut [T],
        above: impl FnMut(&T, &T) -> Result<bool, Stop>,
        funding: &mut CallerFunding<'_, '_>,
    ) -> Result<(), ModelKeyError> {
        funding.work(1)?;
        let Some(model) = self.timed_model() else {
            return Ok(());
        };
        let moves = carry_moves(
            || {
                model
                    .clock_fields()
                    .map(|(id, field)| (id.index(), field.path()))
            },
            model.resets().iter().map(|resets| {
                resets
                    .writes()
                    .iter()
                    .map(|write| (write.field(), write.written()))
            }),
            funding,
        )?;
        raise_caps(largest, &moves, above, funding)
    }

    /// The largest constant any guard, time invariant or reset of the model
    /// compares a clock with (FR-236 "Timed lasso").
    ///
    /// # Errors
    ///
    /// The stop of reading the constraints or of a bounded comparison or
    /// copy under `ctx`.
    #[implements("FR-236-AC-3")]
    pub fn max_constant(&self, ctx: &EvalContext<'_>) -> Result<Rational, TimedStop> {
        let numbers = Numbers::of(ctx);
        let mut max = numbers.zero()?;
        let Some(model) = self.timed_model() else {
            return Ok(max);
        };
        let compared = self
            .compared_constraints_with_budget(ctx)
            .map_err(key_stop)?
            .into_iter()
            .map(CheckedClockConstraint::bound);
        let resets = model
            .resets()
            .iter()
            .flat_map(|resets| resets.resets())
            .map(|reset| reset.value());
        for value in compared.chain(resets) {
            if numbers.order(value, &max)? == Ordering::Greater {
                max = numbers.copy(value)?;
            }
        }
        Ok(max)
    }

    /// FR-232 "Fairness over time": whether the loop of `behaviour` from
    /// position `entry` to its last position, repeated forever, satisfies
    /// weak fairness for the constraint naming the steps `constrained`
    /// accepts. It does unless, from some repetition on, the constraint is
    /// enabled at every instant of the loop, positions and the delays
    /// between them, while the loop takes none of its steps.
    ///
    /// A loop of two or more positions ends where it re-enters `entry`'s
    /// discrete state. A loop of one position is FR-231's idle tail: its
    /// stutter step after `stutter_delay`. A clock the loop never resets
    /// grows by the loop's total delay at each repetition, so the loop is
    /// read at the first repetition where every such clock is above every
    /// constant of the model, after which each repetition reads alike.
    /// Under a tick source no instant lies between two positions: each is
    /// read at delay 0.
    ///
    /// # Errors
    ///
    /// As [`Self::guarded_steps`] and [`Self::enabled_delays`].
    pub fn weakly_fair(
        &self,
        behaviour: &super::TimedBehaviour,
        entry: usize,
        stutter_delay: &Rational,
        constrained: impl Fn(&GuardedStep) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        let Some(repetition) = self.repetition(behaviour, entry, stutter_delay, ctx)? else {
            return Ok(true);
        };
        if repetition.takes(&constrained) {
            return Ok(true);
        }
        let mut state = repetition.start.clone();
        for (delay, step) in &repetition.windows {
            let instants = self.instants(delay, ctx)?;
            if !self.enabled_throughout(&state, &instants, &constrained, ctx)? {
                return Ok(true);
            }
            state = Self::after(state, delay, *step, ctx)?;
        }
        Ok(false)
    }

    /// FR-232 "Fairness over time": whether the loop of `behaviour` from
    /// position `entry`, repeated forever, satisfies strong fairness for the
    /// constraint naming the steps `constrained` accepts. It does unless the
    /// constraint is enabled at some instant of the repetition every later
    /// one reads alike, so infinitely often, while the loop takes none of
    /// its steps. The loop is read as [`Self::weakly_fair`] reads it, its
    /// never-reset clocks shifted past every constant: an idle tail at a
    /// step whose guard opens only later is enabled infinitely often.
    ///
    /// # Errors
    ///
    /// As [`Self::guarded_steps`] and [`Self::enabled_delays`].
    pub fn strongly_fair(
        &self,
        behaviour: &super::TimedBehaviour,
        entry: usize,
        stutter_delay: &Rational,
        constrained: impl Fn(&GuardedStep) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        let Some(repetition) = self.repetition(behaviour, entry, stutter_delay, ctx)? else {
            return Ok(true);
        };
        if repetition.takes(&constrained) {
            return Ok(true);
        }
        Ok(!self
            .enabled_by_window(&repetition, ctx)?
            .iter()
            .flatten()
            .any(constrained))
    }

    /// The steps enabled at some instant of each window of the loop of
    /// `behaviour` from `entry`, read at the repetition every later one
    /// reads alike, as [`Self::weakly_fair`] reads it: window `i` starts at
    /// loop position `i`. Empty for an empty loop.
    ///
    /// # Errors
    ///
    /// As [`Self::guarded_steps`] and [`Self::enabled_delays`].
    pub fn loop_enabled(
        &self,
        behaviour: &super::TimedBehaviour,
        entry: usize,
        stutter_delay: &Rational,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Vec<GuardedStep>>, TimedStop> {
        match self.repetition(behaviour, entry, stutter_delay, ctx)? {
            Some(repetition) => self.enabled_by_window(&repetition, ctx),
            None => Ok(Vec::new()),
        }
    }

    fn enabled_by_window(
        &self,
        repetition: &Repetition<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Vec<GuardedStep>>, TimedStop> {
        let mut state = repetition.start.clone();
        let mut enabled = Vec::with_capacity(repetition.windows.len());
        for (delay, step) in &repetition.windows {
            let window = DelayInterval {
                lower: (held_zero(ctx)?, true),
                upper: Some((held(self.instants(delay, ctx)?, ctx)?, true)),
            };
            let mut here = Vec::new();
            for candidate in self.guarded_steps(&state.discrete, ctx)? {
                let mut open = false;
                for interval in self.enabled_delays(&state, &candidate, ctx)? {
                    if !interval.meet(&window, ctx)?.is_empty(ctx)? {
                        open = true;
                        break;
                    }
                }
                if open {
                    here.push(candidate);
                }
            }
            enabled.push(here);
            state = Self::after(state, delay, *step, ctx)?;
        }
        Ok(enabled)
    }

    /// The delays of a window of `delay` at which the loop is observed:
    /// all of `[0, delay]`, or only 0 under a tick source.
    fn instants(&self, delay: &Rational, ctx: &EvalContext<'_>) -> Result<Rational, Stop> {
        let numbers = Numbers::of(ctx);
        if self.tick.is_some() {
            numbers.zero()
        } else {
            numbers.copy(delay)
        }
    }

    /// The timed state after a window: `delay`, then `step` (the idle
    /// tail's stutter when `None`).
    fn after(
        state: TimedState,
        delay: &Rational,
        step: Option<&GuardedStep>,
        ctx: &EvalContext<'_>,
    ) -> Result<TimedState, Stop> {
        let delayed = state.clocks.delayed(delay, ctx.bounds(), ctx.builder())?;
        Ok(match step {
            Some(step) => TimedState {
                discrete: step.post.clone(),
                clocks: step.reset(&delayed, ctx.bounds(), ctx.builder())?,
            },
            None => TimedState {
                discrete: state.discrete,
                clocks: delayed,
            },
        })
    }

    /// The repetition of the loop of `behaviour` from `entry` that every
    /// later one reads alike; `None` for an empty loop.
    fn repetition<'b>(
        &self,
        behaviour: &'b super::TimedBehaviour,
        entry: usize,
        stutter_delay: &Rational,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Repetition<'b>>, TimedStop> {
        let numbers = Numbers::of(ctx);
        let positions = behaviour.positions();
        let Some(looped) = positions.get(entry..).filter(|looped| !looped.is_empty()) else {
            return Ok(None);
        };
        let steps: Vec<&GuardedStep> = looped
            .iter()
            .skip(1)
            .filter_map(super::TimedPosition::step)
            .collect();
        // Each window of one repetition: the delay before it and the step
        // that ends it, the idle tail's being the stutter step.
        let mut windows: Vec<(Rational, Option<&GuardedStep>)> = Vec::new();
        if looped.len() == 1 {
            windows.push((numbers.copy(stutter_delay)?, None));
        } else {
            for pair in looped.windows(2) {
                ctx.bounds().poll()?;
                let mut delay = numbers.sub(&pair[1].stamp, &pair[0].stamp)?;
                let step = pair[1].step.as_ref();
                if let Some(tick) = step.and_then(|step| self.tick_of(&step.operation)) {
                    delay = numbers.sub(&delay, tick)?;
                }
                windows.push((delay, step));
            }
        }
        let zero = numbers.zero()?;
        let mut total = numbers.zero()?;
        for (delay, _) in &windows {
            total = numbers.add(&total, delay)?;
        }
        // Shift each clock the loop never resets past every constant.
        let mut clocks = looped[0].state.clocks.clone();
        if numbers.order(&total, &zero)? == Ordering::Greater {
            let ceiling = self.max_constant(ctx)?;
            let reset = |place: usize| {
                steps
                    .iter()
                    .any(|step| step.resets.iter().any(|(reset, _)| *reset == place))
            };
            let start = looped[0].state.clocks.values();
            clocks = super::ClockValuation::from_fn(
                start.len(),
                ctx.bounds(),
                ctx.builder(),
                |place| match start.get(place) {
                    Some(value) if reset(place) => numbers.copy(value),
                    Some(value) => past(value, &ceiling, &total, numbers),
                    None => numbers.zero(),
                },
            )?;
        }
        Ok(Some(Repetition {
            start: TimedState {
                discrete: looped[0].state.discrete.clone(),
                clocks,
            },
            windows,
            steps,
        }))
    }
}

/// One repetition of a timed loop: its start, each window's delay and the
/// step that ends it, and the steps it takes.
struct Repetition<'b> {
    start: TimedState,
    windows: Vec<(Rational, Option<&'b GuardedStep>)>,
    steps: Vec<&'b GuardedStep>,
}

impl Repetition<'_> {
    /// Whether the loop takes a step `constrained` accepts.
    fn takes(&self, constrained: &impl Fn(&GuardedStep) -> bool) -> bool {
        self.steps.iter().any(|step| constrained(step))
    }
}

/// `value` plus the least multiple `k * total` that exceeds `ceiling`, `k`
/// at least 1 when `value <= ceiling` and 0 otherwise; `total` is positive.
/// Computed at once, so a constant of any size costs no more than a small
/// one.
fn past(
    value: &Rational,
    ceiling: &Rational,
    total: &Rational,
    numbers: Numbers<'_>,
) -> Result<Rational, Stop> {
    if numbers.order(value, ceiling)? == Ordering::Greater {
        return numbers.copy(value);
    }
    // `gap >= 0`; `total` is positive, so the division is defined.
    let Some(gap) = numbers.div(&numbers.sub(ceiling, value)?, total)? else {
        return numbers.copy(value);
    };
    let whole = numbers.rational(&numbers.floor(&gap)?)?;
    let count = numbers.add(&whole, &numbers.one()?)?;
    numbers.add(value, &numbers.mul(total, &count)?)
}

/// The timed stop of a refused constraint walk: a kernel stop travels as
/// itself, a buffer that cannot be sized or allocated as an allocation stop.
fn key_stop(error: ModelKeyError) -> TimedStop {
    match error {
        ModelKeyError::Stopped(stop) => TimedStop::from(stop),
        ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }) => {
            TimedStop::Expansion(crate::simulation::ExpansionFailure::allocation(requested))
        }
        ModelKeyError::KernelFailure(failure) => TimedStop::from(failure.0),
        _ => TimedStop::Expansion(crate::simulation::ExpansionFailure::allocation(usize::MAX)),
    }
}

/// Funding hooks for this one original source walk and carry closure,
/// borrowing the caller's context.
trait SourceFunding {
    type Error;
    fn work(&mut self, units: usize) -> Result<(), Self::Error>;
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error>;
}

/// The caller's context as the funding of a source walk. Visits poll its
/// cancellation; vector growth reserves builder storage held until the
/// funding drops.
struct CallerFunding<'a, 'b> {
    ctx: &'a EvalContext<'b>,
    lease: Option<StorageLease>,
}
impl<'a, 'b> CallerFunding<'a, 'b> {
    const fn new(ctx: &'a EvalContext<'b>) -> Self {
        Self { ctx, lease: None }
    }
    fn stopped(stop: Stop) -> ModelKeyError {
        ModelKeyError::from(stop)
    }
    fn poll(&self) -> Result<(), ModelKeyError> {
        self.ctx.bounds().poll().map_err(Self::stopped)
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), ModelKeyError> {
        self.poll()?;
        let bytes = u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?;
        let lease = self.ctx.builder().reserve(bytes).map_err(Self::stopped)?;
        match &mut self.lease {
            Some(held) => held.merge(lease).map_err(|_| ModelKeyError::SizeOverflow),
            held @ None => {
                *held = Some(lease);
                Ok(())
            }
        }
    }
}
impl SourceFunding for CallerFunding<'_, '_> {
    type Error = ModelKeyError;
    fn work(&mut self, _: usize) -> Result<(), Self::Error> {
        self.poll()
    }
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        self.poll()?;
        let needed = values
            .len()
            .checked_add(1)
            .ok_or(ModelKeyError::SizeOverflow)?;
        if needed > values.capacity() {
            let target = values
                .capacity()
                .checked_mul(2)
                .map_or(needed, |doubled| needed.max(doubled));
            let bytes = target
                .checked_mul(std::mem::size_of::<T>())
                .ok_or(ModelKeyError::SizeOverflow)?;
            self.reserve(bytes)?;
            values
                .try_reserve_exact(target - values.len())
                .map_err(|_| {
                    ModelKeyError::Encoding(EncodingRefusal::Allocation { requested: bytes })
                })?;
        }
        values.push(value);
        Ok(())
    }
}

/// Preserve the original breadth-first family order and final invariant order.
#[implements("FR-236-AC-3", "FSpec-FR-725-AC-16")]
fn collect_constraints<'a, A: SourceFunding>(
    guards: impl Iterator<Item = &'a [CheckedClockGuardPart]>,
    invariants: impl Iterator<Item = &'a [CheckedClockConstraint]>,
    funding: &mut A,
) -> Result<Vec<&'a CheckedClockConstraint>, A::Error> {
    let mut parts = Vec::new();
    for guard in guards {
        funding.work(1)?;
        for part in guard {
            funding.push(&mut parts, part)?;
        }
    }
    let mut found = Vec::new();
    let mut next = 0;
    while next < parts.len() {
        funding.work(1)?;
        let part = parts[next];
        next += 1;
        for constraint in part.clocks() {
            funding.push(&mut found, constraint)?;
        }
        for family in part.families() {
            funding.work(1)?;
            for part in family.parts() {
                funding.push(&mut parts, part)?;
            }
        }
    }
    for bounds in invariants {
        funding.work(1)?;
        for constraint in bounds {
            funding.push(&mut found, constraint)?;
        }
    }
    Ok(found)
}

/// `(into, from)`: a write moves a value of `from` into `into`. This is the
/// existing conservative path relation, including duplicate provenance reads.
#[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
fn carry_moves<
    'a,
    A: SourceFunding,
    I: Iterator<Item = (usize, &'a [ClockPlaceStep])>,
    W: Iterator<Item = (&'a str, &'a CheckedClockWritten)>,
>(
    clocks: impl Fn() -> I,
    writes: impl Iterator<Item = W>,
    funding: &mut A,
) -> Result<Vec<(usize, usize)>, A::Error> {
    let mut moves = Vec::new();
    for group in writes {
        funding.work(1)?;
        for (target, written) in group {
            funding.work(1)?;
            let mut read = Vec::new();
            fields_read_in(written, &mut read, funding)?;
            for (into, path) in clocks() {
                funding.work(1)?;
                let Some(below) = below_slot(path, target, funding)? else {
                    continue;
                };
                for source in &read {
                    funding.work(1)?;
                    for (from, path) in clocks() {
                        funding.work(1)?;
                        let Some(from_below) = below_slot(path, source, funding)? else {
                            continue;
                        };
                        if same_place(below, from_below, funding)? {
                            funding.push(&mut moves, (into, from))?;
                        }
                    }
                }
            }
        }
    }
    Ok(moves)
}

/// Entries only rise to another entry, so this original least fixed point ends.
/// A raised entry is a clone of the larger one: a `u64` or a shared held value.
#[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
fn raise_caps<T: Clone>(
    largest: &mut [T],
    moves: &[(usize, usize)],
    mut above: impl FnMut(&T, &T) -> Result<bool, Stop>,
    funding: &mut CallerFunding<'_, '_>,
) -> Result<(), ModelKeyError> {
    let mut raised = true;
    while raised {
        funding.work(1)?;
        raised = false;
        for &(into, from) in moves {
            funding.work(1)?;
            let (Some(after), Some(before)) = (largest.get(into), largest.get(from)) else {
                continue;
            };
            if above(after, before).map_err(ModelKeyError::from)? {
                funding.work(1)?;
                let after = after.clone();
                if let Some(entry) = largest.get_mut(from) {
                    *entry = after;
                    raised = true;
                }
            }
        }
    }
    Ok(())
}

/// The receiver's collection fields `written` carries elements from. An
/// explicit funded stack preserves the old literal/source/body read order.
#[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
#[implements("FR-356-AC-11")]
fn fields_read_in<'w, A: SourceFunding>(
    written: &'w CheckedClockWritten,
    read: &mut Vec<&'w str>,
    funding: &mut A,
) -> Result<(), A::Error> {
    let mut pending = Vec::new();
    funding.push(&mut pending, written)?;
    while let Some(written) = pending.pop() {
        funding.work(1)?;
        match written {
            CheckedClockWritten::Field { field, .. } => funding.push(read, field.as_str())?,
            CheckedClockWritten::Element(_) | CheckedClockWritten::Fresh(_) => {}
            CheckedClockWritten::Literal { occurrences, .. } => {
                for occurrence in occurrences.iter().rev() {
                    funding.push(&mut pending, occurrence)?;
                }
            }
            CheckedClockWritten::Filter(source)
            | CheckedClockWritten::Flatten(source)
            | CheckedClockWritten::Convert(source) => {
                funding.push(&mut pending, source.as_ref())?
            }
            CheckedClockWritten::Map { source, body } => {
                funding.push(&mut pending, body.as_ref())?;
                funding.push(&mut pending, source.as_ref())?;
            }
        }
    }
    Ok(())
}

fn name_equal<A: SourceFunding>(
    left: &str,
    right: &str,
    funding: &mut A,
) -> Result<bool, A::Error> {
    funding.work(left.len().min(right.len()).saturating_add(1))?;
    Ok(left == right)
}

/// The steps of a clock's path below a slot of the original named collection.
#[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
fn below_slot<'p, A: SourceFunding>(
    path: &'p [ClockPlaceStep],
    collection: &str,
    funding: &mut A,
) -> Result<Option<&'p [ClockPlaceStep]>, A::Error> {
    funding.work(1)?;
    match path {
        [ClockPlaceStep::Field(head), ClockPlaceStep::Slot(_), below @ ..]
            if name_equal(head, collection, funding)? =>
        {
            Ok(Some(below))
        }
        _ => Ok(None),
    }
}

/// Collection shapes do not affect this existing conservative cap relation;
/// original field/union names and path positions still distinguish places.
#[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
fn same_place<A: SourceFunding>(
    left: &[ClockPlaceStep],
    right: &[ClockPlaceStep],
    funding: &mut A,
) -> Result<bool, A::Error> {
    funding.work(1)?;
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        funding.work(1)?;
        let equal = match (left, right) {
            (ClockPlaceStep::Slot(_), ClockPlaceStep::Slot(_)) => true,
            (ClockPlaceStep::Field(left), ClockPlaceStep::Field(right))
            | (ClockPlaceStep::Union(left), ClockPlaceStep::Union(right)) => {
                name_equal(left, right, funding)?
            }
            (ClockPlaceStep::Field(_), ClockPlaceStep::Union(_) | ClockPlaceStep::Slot(_))
            | (ClockPlaceStep::Union(_), ClockPlaceStep::Field(_) | ClockPlaceStep::Slot(_))
            | (ClockPlaceStep::Slot(_), ClockPlaceStep::Field(_) | ClockPlaceStep::Union(_)) => {
                false
            }
        };
        if !equal {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context::StorageSettings;
    use filament_eval::StorageLimits;
    use filament_exact::{Bounds, Cancel, CancelCause, Integer, PhysicalStop, ValueLimits};
    use ix_trace_rs::trace;

    fn bound(place: usize, op: ClockOp, value: i64, ctx: &EvalContext<'_>) -> PlaceConstraint {
        PlaceConstraint::new(place, op, exact(value, ctx))
    }

    /// FR-204 "Time-locks": the tightest upper bound decides whether time
    /// attains its end; a looser closed bound never rescues a strict one.
    #[trace("FR-204-AC-44")]
    #[test]
    fn the_tightest_upper_bound_decides_whether_it_is_attained() {
        let live = bounds(Cancel::new());
        let ctx = EvalContext::route_root(&live, storage(1 << 20), SETTINGS);
        let ctx = &ctx;
        let b = |place, op, value| bound(place, op, value, ctx);
        let attained = |constraints: &[PlaceConstraint], place| {
            TimedSystem::upper_bound_attained(constraints, place, ctx).expect("ample bounds")
        };
        let all_attained = |constraints: &[PlaceConstraint]| {
            TimedSystem::upper_bounds_attained(constraints, ctx).expect("ample bounds")
        };
        let strict = || b(0, ClockOp::Less, 3);
        let closed = || b(0, ClockOp::LessOrEqual, 3);
        let loose = || b(0, ClockOp::LessOrEqual, 5);
        assert!(!attained(&[strict()], 0));
        assert!(!attained(&[strict(), loose()], 0));
        assert!(!attained(&[loose(), strict()], 0));
        assert!(attained(&[closed()], 0));
        assert!(attained(&[loose()], 0));
        // The same instant bounded both ways stops time at the strict one.
        assert!(!attained(&[closed(), strict()], 0));
        assert!(attained(&[b(0, ClockOp::Equal, 3), loose()], 0));
        // Every clock must be closed above: one strict clock is only approached.
        let closed_five = || b(0, ClockOp::LessOrEqual, 5);
        assert!(!all_attained(&[closed_five(), b(1, ClockOp::Less, 1)]));
        assert!(all_attained(&[
            closed_five(),
            b(1, ClockOp::LessOrEqual, 1)
        ]));
        assert!(!all_attained(&[
            b(0, ClockOp::Less, 3),
            b(0, ClockOp::LessOrEqual, 5)
        ]));
        assert!(all_attained(&[
            closed_five(),
            b(1, ClockOp::GreaterOrEqual, 1)
        ]));
        // Another place's bound, or no upper bound, attains nothing.
        assert!(!attained(&[b(1, ClockOp::LessOrEqual, 1)], 0));
        assert!(!attained(&[], 0));
        assert!(!attained(&[b(0, ClockOp::GreaterOrEqual, 1)], 0));
    }

    const SETTINGS: StorageSettings = StorageSettings {
        builder: "storage.builder_bytes",
        pending: "storage.session_bytes",
    };

    fn bounds(cancel: Cancel) -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 64,
                decimal_digits: 64,
                scale_expansion: 64,
                text_input_bytes: 64,
                text_scalars: 64,
                normalized_scalars: 64,
                unit_edges: 8,
                value_occurrences: 64,
            },
            cancel,
        )
    }

    /// Whether `after` exceeds `before`, for raising `u64` caps.
    #[allow(clippy::unnecessary_wraps)]
    fn above(after: &u64, before: &u64) -> Result<bool, Stop> {
        Ok(after > before)
    }

    fn storage(builder_bytes: u64) -> StorageLimits {
        StorageLimits {
            pending_bytes: 1024,
            builder_bytes,
        }
    }

    fn constraint(clock: usize, bound: i64) -> CheckedClockConstraint {
        let live = bounds(Cancel::new());
        let ctx = EvalContext::route_root(&live, storage(1 << 20), SETTINGS);
        filament_checked::construct::checked_clock_constraint(
            filament_checked::model::timed::ClockId::from_index(clock),
            Vec::new(),
            Vec::new(),
            None,
            filament_checked::model::task::ClockOp::GreaterOrEqual,
            exact(bound, &ctx),
            None,
        )
    }

    fn part(clocks: Vec<CheckedClockConstraint>) -> CheckedClockGuardPart {
        filament_checked::construct::checked_clock_guard_part(
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            false,
            clocks,
            Vec::new(),
        )
    }

    #[trace("FR-236-AC-3", "FSpec-FR-725-AC-16")]
    #[test]
    fn admitted_compared_constraints_preserve_original_order_and_hold_storage_until_dropped() {
        let guards = [
            vec![
                part(vec![constraint(2, 3), constraint(0, 1)]),
                part(vec![constraint(1, 2)]),
            ],
            vec![part(vec![constraint(3, 4)])],
        ];
        let invariant = [constraint(4, 5)];
        let bounds = bounds(Cancel::new());
        let ctx = EvalContext::route_root(&bounds, storage(1024), SETTINGS);
        let mut funding = CallerFunding::new(&ctx);
        let actual = collect_constraints(
            guards.iter().map(Vec::as_slice),
            std::iter::once(invariant.as_slice()),
            &mut funding,
        )
        .unwrap();
        assert_eq!(
            actual
                .iter()
                .map(|constraint| constraint.clock().index())
                .collect::<Vec<_>>(),
            vec![2, 0, 1, 3, 4]
        );
        assert!(
            std::ptr::eq(actual[0], &guards[0][0].clocks()[0]),
            "constraints borrow the original source atom"
        );
        assert!(ctx.builder().live() > 0, "growth is reserved while funded");
        drop(funding);
        assert_eq!(
            ctx.builder().live(),
            0,
            "the reservation ends with the funding"
        );

        let none = EvalContext::route_root(&bounds, storage(0), SETTINGS);
        assert!(matches!(
            collect_constraints(
                guards.iter().map(Vec::as_slice),
                std::iter::once(invariant.as_slice()),
                &mut CallerFunding::new(&none)
            ),
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
        ));
        assert_eq!(none.builder().live(), 0);
    }

    fn shape(ordered: bool) -> filament_checked::model::timed::ClockCollectionShape {
        filament_checked::construct::clock_collection_shape(ordered, !ordered, 0, Some(8), false)
    }
    fn clock_path(collection: &str, ordered: bool) -> Vec<ClockPlaceStep> {
        vec![
            ClockPlaceStep::Field(collection.into()),
            ClockPlaceStep::Slot(shape(ordered)),
            ClockPlaceStep::Union("active".into()),
            ClockPlaceStep::Field("x".into()),
            ClockPlaceStep::Slot(shape(ordered)),
        ]
    }
    fn carried(field: &str) -> CheckedClockWritten {
        CheckedClockWritten::Field {
            field: field.into(),
            pre: true,
        }
    }

    #[trace("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    #[test]
    fn admitted_carry_caps_share_the_conservative_original_relation_and_fixed_point() {
        let clocks = [
            clock_path("a", true),
            clock_path("b", false),
            clock_path("c", true),
            clock_path("unrelated", true),
        ];
        let writes = [
            ("b", carried("a")),
            (
                "c",
                CheckedClockWritten::Map {
                    source: Box::new(CheckedClockWritten::Filter(Box::new(carried("a")))),
                    body: Box::new(CheckedClockWritten::Literal {
                        kind: filament_exact::CollectionKind::Sequence,
                        occurrences: vec![
                            CheckedClockWritten::Fresh(Vec::new()),
                            CheckedClockWritten::Element("e".into()),
                            CheckedClockWritten::Convert(Box::new(carried("b"))),
                            carried("a"),
                        ],
                    }),
                },
            ),
        ];
        let clock_rows = || {
            clocks
                .iter()
                .enumerate()
                .map(|(index, path)| (index, path.as_slice()))
        };
        let bounds = bounds(Cancel::new());
        let ctx = EvalContext::route_root(&bounds, storage(1024), SETTINGS);
        let mut funding = CallerFunding::new(&ctx);
        let moves = carry_moves(
            clock_rows,
            std::iter::once(writes.iter().map(|(field, written)| (*field, written))),
            &mut funding,
        )
        .unwrap();
        assert_eq!(moves, vec![(1, 0), (2, 0), (2, 1), (2, 0)]);
        let mut caps = [0_u64, 1, 9, 2];
        raise_caps(&mut caps, &moves, above, &mut funding).unwrap();
        assert_eq!(caps, [9, 9, 9, 2]);
        let before = ctx.builder().live();
        raise_caps(&mut caps, &moves, above, &mut funding).unwrap();
        assert_eq!(
            ctx.builder().live(),
            before,
            "u64 closure copies require no guessed generic Clone allocation"
        );
        let mut read = Vec::new();
        fields_read_in(&writes[1].1, &mut read, &mut funding).unwrap();
        assert_eq!(
            read,
            vec!["a", "b", "a"],
            "fresh/element nodes carry no receiver field, and source precedes body"
        );
    }

    #[trace("FR-196-AC-20", "FR-236-AC-3", "FSpec-FR-725-AC-16")]
    #[test]
    fn native_source_walk_and_cap_closure_stop_with_the_observed_cancellation_or_storage_stop() {
        let paths = [clock_path("a", true), clock_path("b", true)];
        let write = carried("a");
        let clocks = || {
            paths
                .iter()
                .enumerate()
                .map(|(index, path)| (index, path.as_slice()))
        };
        let live = bounds(Cancel::new());

        let none = EvalContext::route_root(&live, storage(0), SETTINGS);
        assert!(matches!(
            carry_moves(
                clocks,
                std::iter::once(std::iter::once(("b", &write))),
                &mut CallerFunding::new(&none)
            ),
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
        ));
        assert_eq!(none.builder().live(), 0);

        let mut caps = [0_u64, 7];
        let cancelled = Cancel::new();
        cancelled.cancel(CancelCause::Deadline);
        let stopped = bounds(cancelled);
        let ctx = EvalContext::route_root(&stopped, storage(1024), SETTINGS);
        assert!(
            matches!(
                raise_caps(&mut caps, &[(1, 0)], above, &mut CallerFunding::new(&ctx)),
                Err(ModelKeyError::Stopped(record))
                    if record.cause == fsl_foundation::stop_record::StopCause::Deadline
            ),
            "the observed cause is kept, never a bound"
        );
        assert_eq!(
            caps,
            [0, 7],
            "the cap is not raised once cancellation is observed"
        );

        let requested = Cancel::new();
        requested.cancel(CancelCause::Requested);
        let requested = bounds(requested);
        let ctx = EvalContext::route_root(&requested, storage(1024), SETTINGS);
        assert!(matches!(
            carry_moves(
                clocks,
                std::iter::once(std::iter::once(("b", &write))),
                &mut CallerFunding::new(&ctx)
            ),
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));
        let guards = [vec![part(vec![constraint(0, 1)])]];
        assert!(matches!(
            collect_constraints(
                guards.iter().map(Vec::as_slice),
                std::iter::empty(),
                &mut CallerFunding::new(&ctx)
            ),
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));
    }

    #[trace("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    #[test]
    fn native_carry_path_names_are_compared_by_original_field_and_union_names() {
        let live = bounds(Cancel::new());
        let ctx = EvalContext::route_root(&live, storage(1024), SETTINGS);
        let mut funding = CallerFunding::new(&ctx);
        let path = [ClockPlaceStep::Field("λ".into())];
        assert!(same_place(&path, &path, &mut funding).unwrap());
        assert!(same_place(
            &[ClockPlaceStep::Slot(shape(true))],
            &[ClockPlaceStep::Slot(shape(false))],
            &mut funding
        )
        .unwrap());
        assert!(!same_place(
            &[ClockPlaceStep::Field("x".into())],
            &[ClockPlaceStep::Union("x".into())],
            &mut funding
        )
        .unwrap());
    }

    fn exact(value: i64, ctx: &EvalContext<'_>) -> Rational {
        crate::temporal::Numbers::of(ctx)
            .rational(&Integer::from(value))
            .expect("a small exact value fits the test bounds")
    }

    #[test]
    fn half_open_intervals_cover_only_with_their_shared_end() {
        let live = bounds(Cancel::new());
        let ctx = EvalContext::route_root(&live, storage(1 << 20), SETTINGS);
        let ctx = &ctx;
        let x = |value| exact(value, ctx);
        let interval =
            |op, bound| DelayInterval::of(&x(0), op, &x(bound), ctx).expect("ample bounds");
        let covered = |intervals: &[DelayInterval], delay| {
            covers(intervals, &x(delay), ctx).expect("ample bounds")
        };
        assert!(covered(
            &[
                interval(ClockOp::LessOrEqual, 1),
                interval(ClockOp::Greater, 1)
            ],
            5
        ));
        assert!(covered(
            &[
                interval(ClockOp::Less, 1),
                interval(ClockOp::GreaterOrEqual, 1)
            ],
            5
        ));
        assert!(!covered(
            &[interval(ClockOp::Less, 1), interval(ClockOp::Greater, 1)],
            5
        ));
        assert!(covered(&[interval(ClockOp::LessOrEqual, 1)], 1));
        assert!(!covered(&[interval(ClockOp::LessOrEqual, 1)], 2));
        assert!(!covered(&[interval(ClockOp::Greater, 0)], 1));
    }

    #[test]
    fn an_equality_holds_at_one_delay() {
        let live = bounds(Cancel::new());
        let ctx = EvalContext::route_root(&live, storage(1 << 20), SETTINGS);
        let ctx = &ctx;
        let x = |value| exact(value, ctx);
        let point = DelayInterval::of(&x(1), ClockOp::Equal, &x(3), ctx).unwrap();
        assert!(point.contains(&x(2), ctx).unwrap());
        assert!(!point.contains(&x(1), ctx).unwrap());
        assert!(!point.is_empty(ctx).unwrap());
        assert!(DelayInterval::of(&x(4), ClockOp::Equal, &x(3), ctx)
            .unwrap()
            .meet(&DelayInterval::all(ctx).unwrap(), ctx)
            .unwrap()
            .is_empty(ctx)
            .unwrap());
    }
}

#[cfg(test)]
mod fields_read_tests {
    use super::{fields_read_in, CallerFunding, CheckedClockWritten};
    use filament_exact::CollectionKind;
    use ix_trace_rs::trace;

    /// The receiver's collection fields `written` carries elements from,
    /// read under the test route's context.
    fn fields_read<'w>(written: &'w CheckedClockWritten, read: &mut Vec<&'w str>) {
        crate::simulation::test_route::with_ctx(|ctx| {
            fields_read_in(written, read, &mut CallerFunding::new(ctx)).expect("funded read");
        });
    }

    /// The recursive body [`fields_read`] replaced.
    fn recursive<'w>(written: &'w CheckedClockWritten, read: &mut Vec<&'w str>) {
        match written {
            CheckedClockWritten::Field { field, .. } => read.push(field),
            CheckedClockWritten::Element(_) | CheckedClockWritten::Fresh(_) => {}
            CheckedClockWritten::Literal { occurrences, .. } => {
                for occurrence in occurrences {
                    recursive(occurrence, read);
                }
            }
            CheckedClockWritten::Filter(source)
            | CheckedClockWritten::Flatten(source)
            | CheckedClockWritten::Convert(source) => {
                recursive(source, read);
            }
            CheckedClockWritten::Map { source, body } => {
                recursive(source, read);
                recursive(body, read);
            }
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % bound
        }
    }

    fn random(rng: &mut Rng, depth: usize) -> CheckedClockWritten {
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(8)
        };
        let inner = |rng: &mut Rng| Box::new(random(rng, depth.saturating_sub(1)));
        match choice {
            0 => CheckedClockWritten::Field {
                field: format!("f{}", rng.below(9)),
                pre: rng.below(2) == 0,
            },
            1 => CheckedClockWritten::Element("e".to_owned()),
            2 => CheckedClockWritten::Fresh(Vec::new()),
            3 => CheckedClockWritten::Literal {
                kind: CollectionKind::Sequence,
                occurrences: (0..rng.below(4)).map(|_| random(rng, depth - 1)).collect(),
            },
            4 => CheckedClockWritten::Filter(inner(rng)),
            5 => CheckedClockWritten::Flatten(inner(rng)),
            6 => CheckedClockWritten::Convert(inner(rng)),
            _ => CheckedClockWritten::Map {
                source: inner(rng),
                body: inner(rng),
            },
        }
    }

    /// The fields read, in order, equal the recursive body's on random
    /// writes.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn fields_read_matches_the_recursive_body() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..2000 {
            let depth = 1 + usize::try_from(rng.below(7)).expect("small");
            let written = random(&mut rng, depth);
            let (mut expected, mut actual) = (Vec::new(), Vec::new());
            recursive(&written, &mut expected);
            fields_read(&written, &mut actual);
            assert_eq!(actual, expected);
        }
    }

    /// A field under 100,000 nested `flatten`s and `map` sources is read on a
    /// 512 KiB stack. The provider's `CheckedClockWritten` has no stack-safe
    /// drop, so the test forgets it instead of dropping it.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn fields_read_takes_a_100000_deep_write_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut written = CheckedClockWritten::Field {
                    field: "deep".to_owned(),
                    pre: true,
                };
                for level in 0..100_000 {
                    written = if level % 2 == 0 {
                        CheckedClockWritten::Flatten(Box::new(written))
                    } else {
                        CheckedClockWritten::Map {
                            source: Box::new(written),
                            body: Box::new(CheckedClockWritten::Element("e".to_owned())),
                        }
                    };
                }
                let mut read = Vec::new();
                fields_read(&written, &mut read);
                assert_eq!(read, ["deep"]);
                std::mem::forget(written);
            })
            .expect("the thread starts")
            .join()
            .expect("no stack overflow on a 512 KiB stack");
    }
}
