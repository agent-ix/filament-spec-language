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

use crate::simulation::model::{ModelKeyBudget, ModelKeyError};
use crate::simulation::EncodingRefusal;
use filament_exact::Cancel;
use filament_exact::{Integer, NonZeroInteger, Rational};
use std::convert::Infallible;

use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::CheckedClockConstraint;
use filament_checked::model::timed::CheckedClockGuardPart;
use filament_checked::model::timed::CheckedClockWritten;
use filament_checked::model::timed::ClockPlaceStep;
use ix_trace_rs::implements;

use super::{
    clock_op_holds, zero, GuardedStep, PlaceConstraint, TimedState, TimedStop, TimedSystem,
};
use crate::simulation::model::TerminalClass;

/// An interval of delays, `lower` to `upper`, each end with whether it is
/// included; no `upper` is unbounded above.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DelayInterval {
    lower: (Rational, bool),
    upper: Option<(Rational, bool)>,
}

/// One enabled transition and the finite union of delays at which its clock
/// guard and the state's invariant admit it (FR-253, SD-2).
#[derive(Clone, Debug)]
pub struct ScheduledWindow {
    /// The concrete transition, including its selected arguments.
    pub transition: GuardedStep,
    /// The delay law declared for this operation; `None` means its delay is
    /// free and must be chosen by a scheduler.
    pub distribution: Option<DelayDistribution>,
    /// The operation's window, in ascending interval order.
    pub intervals: Vec<DelayInterval>,
}

impl DelayInterval {
    /// Every delay `>= 0`.
    fn all() -> Self {
        Self {
            lower: (zero(), true),
            upper: None,
        }
    }

    /// `[lower, upper]`.
    pub(crate) fn closed(lower: Rational, upper: Rational) -> Self {
        Self {
            lower: (lower, true),
            upper: Some((upper, true)),
        }
    }

    /// An interval with each end and whether it is included.
    #[cfg(test)]
    pub(crate) fn between(lower: (Rational, bool), upper: Option<(Rational, bool)>) -> Self {
        Self { lower, upper }
    }

    /// Whether the interval has positive length.
    pub(crate) fn has_length(&self) -> bool {
        self.upper
            .as_ref()
            .is_none_or(|(upper, _)| *upper > self.lower.0)
    }

    /// The union of the non-empty `intervals`, in time order, as intervals
    /// that share no delay. Two that meet at an end join only when one of
    /// them includes it, so an excluded delay stays excluded.
    #[implements("FSpec-FR-420-AC-2")]
    pub(crate) fn union(mut intervals: Vec<Self>) -> Vec<Self> {
        intervals.sort_by(|left, right| {
            let by_value = left.lower.0.cmp(&right.lower.0);
            by_value.then(right.lower.1.cmp(&left.lower.1))
        });
        let mut joined: Vec<Self> = Vec::with_capacity(intervals.len());
        for next in intervals {
            let Some(last) = joined.last_mut() else {
                joined.push(next);
                continue;
            };
            let Some((end, end_closed)) = &last.upper else {
                continue;
            };
            let meets =
                next.lower.0 < *end || (next.lower.0 == *end && (*end_closed || next.lower.1));
            if !meets {
                joined.push(next);
                continue;
            }
            let further = match &next.upper {
                None => true,
                Some((upper, closed)) => upper > end || (upper == end && *closed),
            };
            if further {
                last.upper = next.upper;
            }
        }
        joined
    }

    /// The least delay, and whether it is included.
    pub fn lower(&self) -> (&Rational, bool) {
        (&self.lower.0, self.lower.1)
    }

    /// The greatest delay and whether it is included; `None` when the
    /// interval is unbounded above.
    pub fn upper(&self) -> Option<(&Rational, bool)> {
        self.upper.as_ref().map(|(value, closed)| (value, *closed))
    }

    /// Whether the interval holds no delay.
    pub fn is_empty(&self) -> bool {
        match &self.upper {
            None => false,
            Some((upper, closed)) => {
                upper < &self.lower.0 || (upper == &self.lower.0 && !(*closed && self.lower.1))
            }
        }
    }

    /// Whether `delay` is in the interval.
    pub fn contains(&self, delay: &Rational) -> bool {
        let above = delay > &self.lower.0 || (delay == &self.lower.0 && self.lower.1);
        let below = self
            .upper
            .as_ref()
            .is_none_or(|(upper, closed)| delay < upper || (delay == upper && *closed));
        above && below
    }

    /// The intersection with `other`.
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        let lower = match self.lower.0.cmp(&other.lower.0) {
            std::cmp::Ordering::Greater => self.lower.clone(),
            std::cmp::Ordering::Less => other.lower.clone(),
            std::cmp::Ordering::Equal => (self.lower.0.clone(), self.lower.1 && other.lower.1),
        };
        let upper = match (&self.upper, &other.upper) {
            (None, upper) | (upper, None) => upper.clone(),
            (Some(left), Some(right)) => Some(match left.0.cmp(&right.0) {
                std::cmp::Ordering::Less => left.clone(),
                std::cmp::Ordering::Greater => right.clone(),
                std::cmp::Ordering::Equal => (left.0.clone(), left.1 && right.1),
            }),
        };
        Self { lower, upper }
    }

    /// The delays `t` at which `value + t op bound` holds.
    fn of(value: &Rational, op: ClockOp, bound: &Rational) -> Self {
        let edge = bound.sub(value);
        match op {
            ClockOp::Less => Self::below(edge, false),
            ClockOp::LessOrEqual => Self::below(edge, true),
            ClockOp::Equal => Self {
                lower: (edge.clone(), true),
                upper: Some((edge, true)),
            },
            ClockOp::GreaterOrEqual => Self::above(edge, true),
            ClockOp::Greater => Self::above(edge, false),
        }
    }

    fn below(edge: Rational, closed: bool) -> Self {
        Self {
            lower: (zero(), true),
            upper: Some((edge, closed)),
        }
    }

    fn above(edge: Rational, closed: bool) -> Self {
        Self {
            lower: (edge, closed),
            upper: None,
        }
    }

    /// The empty interval.
    fn none() -> Self {
        Self {
            lower: (zero(), false),
            upper: Some((zero(), false)),
        }
    }
}

/// Whether the union of `intervals` holds every delay in `[0, delay]`.
fn covers(intervals: &[DelayInterval], delay: &Rational) -> bool {
    // `[0, reach]` is covered when `included`, `[0, reach)` otherwise.
    let mut reach = zero();
    let mut included = false;
    loop {
        let mut grew = false;
        for interval in intervals.iter().filter(|interval| !interval.is_empty()) {
            let (lower, lower_closed) = &interval.lower;
            let joins = lower < &reach || (lower == &reach && (*lower_closed || included));
            if !joins {
                continue;
            }
            match &interval.upper {
                None => return true,
                Some((upper, closed)) => {
                    if upper > &reach || (upper == &reach && *closed && !included) {
                        reach.clone_from(upper);
                        included = *closed;
                        grew = true;
                    }
                }
            }
        }
        if !grew {
            return &reach > delay || (&reach == delay && included);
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
    pub fn scheduled_windows(&self, state: &TimedState) -> Result<Vec<ScheduledWindow>, TimedStop> {
        let admissible = self.admissible_delays(state)?;
        let mut windows = Vec::new();
        for transition in self.guarded_steps(&state.discrete)? {
            let intervals: Vec<_> = self
                .enabled_delays(state, &transition)?
                .into_iter()
                .map(|window| window.meet(&admissible))
                .filter(|window| !window.is_empty())
                .collect();
            if intervals.is_empty() {
                continue;
            }
            let distribution = self
                .system
                .input()
                .probabilistic
                .delays()
                .iter()
                .find(|delay| {
                    let operation = delay.operation();
                    self.system
                        .operation_text(operation.declaring().clone(), operation.name())
                        == Some(transition.operation())
                })
                .map(|delay| delay.distribution().clone());
            windows.push(ScheduledWindow {
                transition,
                distribution,
                intervals,
            });
        }
        Ok(windows)
    }

    /// The delays admissible at `state` (FR-231 "Delay"): `[0, 0]` under a
    /// tick source or at an urgent state, and otherwise every delay at
    /// which each applicable time invariant still holds.
    ///
    /// # Errors
    ///
    /// As [`Self::invariants`] and [`Self::is_urgent`].
    pub fn admissible_delays(&self, state: &TimedState) -> Result<DelayInterval, TimedStop> {
        if self.tick.is_some() || self.is_urgent(&state.discrete)? {
            return Ok(DelayInterval {
                lower: (zero(), true),
                upper: Some((zero(), true)),
            });
        }
        Ok(self.within(&state.clocks, &self.invariants(&state.discrete)?, &[]))
    }

    /// The delays at which every constraint of `constraints` holds of
    /// `clocks + t`, a place of `reset` keeping its reset value.
    fn within(
        &self,
        clocks: &super::ClockValuation,
        constraints: &[PlaceConstraint],
        reset: &[(usize, Rational)],
    ) -> DelayInterval {
        let mut interval = DelayInterval::all();
        for constraint in constraints {
            let fixed = reset
                .iter()
                .rev()
                .find(|(place, _)| *place == constraint.place)
                .map(|(_, value)| value);
            let Some(value) = clocks.get(constraint.place) else {
                return DelayInterval::none();
            };
            let holding = match fixed {
                Some(value) if clock_op_holds(constraint.op, value, &constraint.bound) => {
                    DelayInterval::all()
                }
                Some(_) => DelayInterval::none(),
                None => DelayInterval::of(value, constraint.op, &constraint.bound),
            };
            interval = interval.meet(&holding);
        }
        interval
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
    ) -> Result<Vec<DelayInterval>, TimedStop> {
        let target = self.within(&state.clocks, &self.invariants(&step.post)?, &step.resets);
        Ok(step
            .parts
            .iter()
            .map(|part| self.within(&state.clocks, part, &[]).meet(&target))
            .filter(|interval| !interval.is_empty())
            .collect())
    }

    /// The class of `state` over time (FR-232 "Deadlocks over time").
    ///
    /// # Errors
    ///
    /// As [`Self::guarded_steps`], [`Self::admissible_delays`] and
    /// [`ModelSystem::terminal_class`](crate::simulation::model::ModelSystem::terminal_class).
    pub fn terminal_class(&self, state: &TimedState) -> Result<TimedTerminalClass, TimedStop> {
        let admissible = self.admissible_delays(state)?;
        for step in self.guarded_steps(&state.discrete)? {
            if self
                .enabled_delays(state, &step)?
                .iter()
                .any(|interval| !interval.meet(&admissible).is_empty())
            {
                return Ok(TimedTerminalClass::NotTerminal);
            }
        }
        if admissible.upper.is_some() && self.tick.is_none() {
            return Ok(TimedTerminalClass::TimeLock);
        }
        Ok(TimedTerminalClass::Quiescent(
            self.system.terminal_class(&state.discrete, false)?,
        ))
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
    pub fn time_lock_attained(&self, state: &TimedState) -> Result<Option<bool>, TimedStop> {
        if !matches!(self.terminal_class(state)?, TimedTerminalClass::TimeLock) {
            return Ok(None);
        }
        Ok(Some(upper_included(&self.admissible_delays(state)?)))
    }

    /// Whether the tightest upper bound that `constraints` set on clock
    /// `place` is attained (a closed bound); `false` for a strict bound or no
    /// upper bound. The rule of [`Self::time_lock_attained`] for a clock whose
    /// value is not fixed.
    #[implements("FR-204-AC-44")]
    #[must_use]
    pub fn upper_bound_attained(constraints: &[PlaceConstraint], place: usize) -> bool {
        let tightest = constraints
            .iter()
            .filter(|constraint| constraint.place == place)
            .fold(DelayInterval::all(), |interval, constraint| {
                interval.meet(&DelayInterval::of(
                    &zero(),
                    constraint.op,
                    &constraint.bound,
                ))
            });
        upper_included(&tightest)
    }

    /// Whether every clock that `constraints` bound from above has its
    /// tightest upper bound attained. A state with no step whose clocks are
    /// all closed above can reach an attained end of time; one strict bound
    /// on any clock only approaches it, so no lock is attained (FR-204-AC-44).
    /// A clock with no upper bound is not constrained here.
    #[implements("FR-204-AC-44")]
    #[must_use]
    pub fn upper_bounds_attained(constraints: &[PlaceConstraint]) -> bool {
        constraints
            .iter()
            .filter(|constraint| {
                matches!(
                    constraint.op,
                    ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal
                )
            })
            .all(|constraint| Self::upper_bound_attained(constraints, constraint.place))
    }

    /// FR-124's `deadlocked` over time: `state` is terminal after every
    /// admissible delay, is quiescent, and no `terminal` declaration
    /// intends it.
    ///
    /// # Errors
    ///
    /// As [`Self::terminal_class`].
    pub fn deadlocked(&self, state: &TimedState) -> Result<bool, TimedStop> {
        Ok(matches!(
            self.terminal_class(state)?,
            TimedTerminalClass::Quiescent(TerminalClass::Deadlocked)
        ))
    }

    /// Whether `state` admits a positive delay.
    fn delays(&self, state: &TimedState) -> Result<bool, TimedStop> {
        let admissible = self.admissible_delays(state)?;
        Ok(admissible.upper.is_none_or(|(upper, _)| upper > zero()))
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
    ) -> Result<Option<TimeLock>, TimedStop> {
        if self.delays(state)? {
            return Ok(None);
        }
        let first = self.steps(state)?;
        if first.is_empty() {
            return Ok(Some(TimeLock::Local));
        }
        // `Rational` caches, so the visited timed states are a list, which
        // `budget` keeps short.
        let mut seen = vec![self.key(state)?];
        let mut frontier: Vec<TimedState> = first.into_iter().map(|(_, next)| next).collect();
        while let Some(next) = frontier.pop() {
            let key = self.key(&next)?;
            if seen.contains(&key) {
                continue;
            }
            seen.push(key);
            if seen.len() > budget || self.delays(&next)? {
                return Ok(None);
            }
            frontier.extend(self.steps(&next)?.into_iter().map(|(_, after)| after));
        }
        Ok(Some(TimeLock::NonLocal))
    }

    /// A timed state's identity: its state key and clock valuation.
    fn key(&self, state: &TimedState) -> Result<(Vec<u8>, super::ClockValuation), TimedStop> {
        let (bytes, _) = self
            .system
            .state_key(
                &state.discrete,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| crate::simulation::model::walk::stop(crate::simulation::model::BROKEN))?;
        Ok((bytes, state.clocks.clone()))
    }

    /// Whether some step that `constrained` names is enabled at every
    /// instant from `state` through a delay of `delay`.
    fn enabled_throughout(
        &self,
        state: &TimedState,
        delay: &Rational,
        constrained: &impl Fn(&GuardedStep) -> bool,
    ) -> Result<bool, TimedStop> {
        let mut intervals = Vec::new();
        for step in self.guarded_steps(&state.discrete)? {
            if constrained(&step) {
                intervals.extend(self.enabled_delays(state, &step)?);
            }
        }
        Ok(covers(&intervals, delay))
    }

    /// Every atomic clock constraint of the model: each guard part's, those
    /// of each quantifier family below it (FR-230 "Family parts"), and each
    /// time invariant's bounds. Empty for a model with no clocks.
    #[implements("FR-236-AC-3")]
    pub(in crate::simulation::model) fn compared_constraints(
        &self,
    ) -> Vec<&CheckedClockConstraint> {
        infallible(self.compared_constraints_in(&mut LegacyFunding))
    }

    /// Every original guard/family/invariant clock constraint, in the same
    /// order as the legacy walk, funded by the caller before traversal/storage.
    /// No constraints are deduplicated or selected from certificate rows.
    ///
    /// # Errors
    /// Original cancellation and caller work/storage denial, size overflow or
    /// allocation failure. No partial constraint vector is returned.
    #[implements("FR-236-AC-3", "FSpec-FR-725-AC-16")]
    pub fn compared_constraints_with_budget(
        &self,
        budget: &mut dyn ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<Vec<&CheckedClockConstraint>, ModelKeyError> {
        self.compared_constraints_in(&mut CallerFunding { budget, cancel })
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
    /// write. Every engine's per-field bound or cap is read through this.
    #[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    pub fn raise_by_carries<T: Clone + Ord>(&self, largest: &mut [T]) {
        infallible(self.raise_by_carries_in(largest, &mut LegacyFunding));
    }

    /// Raise u64 per-field clock bounds through the original conservative carry
    /// relation. This delegates the same closure as `raise_by_carries`; it does
    /// not establish canonical clock membership or a smaller dependency mask.
    /// Every source visit, capacity, name/path comparison and closure scan uses
    /// the original caller. u64 raises copy no heap-owned generic value.
    ///
    /// # Errors
    /// Original cancellation and caller work/storage denial, size overflow or
    /// allocation failure. A later stop may leave completed monotone raises;
    /// callers must discard the unfinished profile on error.
    #[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    pub fn raise_clock_caps_with_budget(
        &self,
        largest: &mut [u64],
        budget: &mut dyn ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<(), ModelKeyError> {
        self.raise_by_carries_in(largest, &mut CallerFunding { budget, cancel })
    }

    #[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    fn raise_by_carries_in<T: Clone + Ord, A: SourceFunding>(
        &self,
        largest: &mut [T],
        funding: &mut A,
    ) -> Result<(), A::Error> {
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
        raise_caps(largest, &moves, funding)
    }

    /// The largest constant any guard, time invariant or reset of the model
    /// compares a clock with (FR-236 "Timed lasso").
    #[implements("FR-236-AC-3")]
    pub fn max_constant(&self) -> Rational {
        let Some(model) = self.timed_model() else {
            return zero();
        };
        let compared = self
            .compared_constraints()
            .into_iter()
            .map(|constraint| constraint.bound().clone());
        let resets = model
            .resets()
            .iter()
            .flat_map(|resets| resets.resets())
            .map(|reset| reset.value().clone());
        compared
            .chain(resets)
            .fold(zero(), |max, value| if value > max { value } else { max })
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
    ) -> Result<bool, TimedStop> {
        let Some(repetition) = self.repetition(behaviour, entry, stutter_delay) else {
            return Ok(true);
        };
        if repetition.takes(&constrained) {
            return Ok(true);
        }
        let mut state = repetition.start.clone();
        for (delay, step) in &repetition.windows {
            if !self.enabled_throughout(&state, &self.instants(delay), &constrained)? {
                return Ok(true);
            }
            state = Self::after(state, delay, *step);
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
    ) -> Result<bool, TimedStop> {
        let Some(repetition) = self.repetition(behaviour, entry, stutter_delay) else {
            return Ok(true);
        };
        if repetition.takes(&constrained) {
            return Ok(true);
        }
        Ok(!self
            .enabled_by_window(&repetition)?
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
    ) -> Result<Vec<Vec<GuardedStep>>, TimedStop> {
        match self.repetition(behaviour, entry, stutter_delay) {
            Some(repetition) => self.enabled_by_window(&repetition),
            None => Ok(Vec::new()),
        }
    }

    fn enabled_by_window(
        &self,
        repetition: &Repetition<'_>,
    ) -> Result<Vec<Vec<GuardedStep>>, TimedStop> {
        let mut state = repetition.start.clone();
        let mut enabled = Vec::with_capacity(repetition.windows.len());
        for (delay, step) in &repetition.windows {
            let window = DelayInterval {
                lower: (zero(), true),
                upper: Some((self.instants(delay), true)),
            };
            let mut here = Vec::new();
            for candidate in self.guarded_steps(&state.discrete)? {
                if self
                    .enabled_delays(&state, &candidate)?
                    .iter()
                    .any(|interval| !interval.meet(&window).is_empty())
                {
                    here.push(candidate);
                }
            }
            enabled.push(here);
            state = Self::after(state, delay, *step);
        }
        Ok(enabled)
    }

    /// The delays of a window of `delay` at which the loop is observed:
    /// all of `[0, delay]`, or only 0 under a tick source.
    fn instants(&self, delay: &Rational) -> Rational {
        if self.tick.is_some() {
            zero()
        } else {
            delay.clone()
        }
    }

    /// The timed state after a window: `delay`, then `step` (the idle
    /// tail's stutter when `None`).
    fn after(state: TimedState, delay: &Rational, step: Option<&GuardedStep>) -> TimedState {
        let delayed = state.clocks.delayed(delay);
        match step {
            Some(step) => TimedState {
                discrete: step.post.clone(),
                clocks: step.reset(&delayed),
            },
            None => TimedState {
                discrete: state.discrete,
                clocks: delayed,
            },
        }
    }

    /// The repetition of the loop of `behaviour` from `entry` that every
    /// later one reads alike; `None` for an empty loop.
    fn repetition<'b>(
        &self,
        behaviour: &'b super::TimedBehaviour,
        entry: usize,
        stutter_delay: &Rational,
    ) -> Option<Repetition<'b>> {
        let positions = behaviour.positions();
        let looped = positions.get(entry..).filter(|looped| !looped.is_empty())?;
        let steps: Vec<&GuardedStep> = looped
            .iter()
            .skip(1)
            .filter_map(super::TimedPosition::step)
            .collect();
        // Each window of one repetition: the delay before it and the step
        // that ends it, the idle tail's being the stutter step.
        let windows: Vec<(Rational, Option<&GuardedStep>)> = if looped.len() == 1 {
            vec![(stutter_delay.clone(), None)]
        } else {
            looped
                .windows(2)
                .map(|pair| {
                    let tick = pair[1]
                        .step
                        .as_ref()
                        .map_or_else(zero, |step| self.tick_of(&step.operation));
                    (
                        pair[1].stamp.sub(&pair[0].stamp).sub(&tick),
                        pair[1].step.as_ref(),
                    )
                })
                .collect()
        };
        let total = windows
            .iter()
            .fold(zero(), |sum, (delay, _)| sum.add(delay));
        // Shift each clock the loop never resets past every constant.
        let mut clocks = looped[0].state.clocks.clone();
        if total > zero() {
            let ceiling = self.max_constant();
            let reset = |place: usize| {
                steps
                    .iter()
                    .any(|step| step.resets.iter().any(|(reset, _)| *reset == place))
            };
            let mut shifted = clocks.0.clone();
            for (place, value) in shifted.iter_mut().enumerate() {
                if reset(place) {
                    continue;
                }
                *value = past(value, &ceiling, &total);
            }
            clocks = super::ClockValuation(shifted);
        }
        Some(Repetition {
            start: TimedState {
                discrete: looped[0].state.discrete.clone(),
                clocks,
            },
            windows,
            steps,
        })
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
fn past(value: &Rational, ceiling: &Rational, total: &Rational) -> Rational {
    if value > ceiling {
        return value.clone();
    }
    // `gap >= 0`, and its denominator is positive, so nonzero.
    let Some(gap) = ceiling.sub(value).div(total) else {
        return value.clone();
    };
    let Ok(denominator) = NonZeroInteger::try_from(gap.denominator()) else {
        return value.clone();
    };
    let (whole, _) = gap.numerator().div_mod_floor(denominator);
    let count = Rational::from_integer(whole.add(&Integer::one()));
    value.add(&total.mul(&count))
}

/// Funding hooks for this one original source walk and carry closure. The
/// admitted implementation borrows the caller; the legacy wrapper is infallible.
trait SourceFunding {
    type Error;
    fn work(&mut self, units: usize) -> Result<(), Self::Error>;
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error>;
}

struct LegacyFunding;
impl SourceFunding for LegacyFunding {
    type Error = Infallible;
    fn work(&mut self, _: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        values.push(value);
        Ok(())
    }
}

struct CallerFunding<'a> {
    budget: &'a mut dyn ModelKeyBudget,
    cancel: &'a Cancel,
}
impl CallerFunding<'_> {
    fn poll(&self) -> Result<(), ModelKeyError> {
        self.cancel.poll();
        match self.cancel.tripped() {
            Some(cause) => Err(ModelKeyError::Cancelled(cause)),
            None => Ok(()),
        }
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), ModelKeyError> {
        self.poll()?;
        let result = self.budget.reserve(bytes);
        self.poll()?;
        result.map_err(|_| ModelKeyError::Denied)
    }
}
impl SourceFunding for CallerFunding<'_> {
    type Error = ModelKeyError;
    fn work(&mut self, units: usize) -> Result<(), Self::Error> {
        self.poll()?;
        let result = self
            .budget
            .work(u64::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?);
        self.poll()?;
        result.map_err(|_| ModelKeyError::Denied)
    }
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        self.work(1)?;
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

fn infallible<T>(result: Result<T, Infallible>) -> T {
    match result {
        Ok(value) => value,
        Err(never) => match never {},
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
/// Admitted callers instantiate T as u64; generic legacy clones retain their
/// existing allocation policy without estimating arbitrary Clone storage.
#[implements("FR-196-AC-20", "FSpec-FR-725-AC-16")]
fn raise_caps<T: Clone + Ord, A: SourceFunding>(
    largest: &mut [T],
    moves: &[(usize, usize)],
    funding: &mut A,
) -> Result<(), A::Error> {
    let mut raised = true;
    while raised {
        funding.work(1)?;
        raised = false;
        for &(into, from) in moves {
            funding.work(1)?;
            let (Some(after), Some(before)) = (largest.get(into), largest.get(from)) else {
                continue;
            };
            if after > before {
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

/// The receiver's collection fields `written` carries elements from, in
/// pre-order. Both callers use the same explicit heap stack at any depth.
#[cfg(test)]
fn fields_read<'w>(written: &'w CheckedClockWritten, read: &mut Vec<&'w str>) {
    infallible(fields_read_in(written, read, &mut LegacyFunding));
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
    use ix_trace_rs::trace;

    fn bound(place: usize, op: ClockOp, value: u64) -> PlaceConstraint {
        PlaceConstraint::new(
            place,
            crate::simulation::model::evaluator_clock_op(op),
            Rational::from_integer(Integer::from(value)),
        )
    }

    /// FR-204 "Time-locks": the tightest upper bound decides whether time
    /// attains its end; a looser closed bound never rescues a strict one.
    #[trace("FR-204-AC-44")]
    #[test]
    fn the_tightest_upper_bound_decides_whether_it_is_attained() {
        let strict = bound(0, ClockOp::Less, 3);
        let closed = bound(0, ClockOp::LessOrEqual, 3);
        let loose = bound(0, ClockOp::LessOrEqual, 5);
        let other = bound(1, ClockOp::LessOrEqual, 1);
        assert!(!TimedSystem::upper_bound_attained(
            std::slice::from_ref(&strict),
            0
        ));
        assert!(!TimedSystem::upper_bound_attained(
            &[strict.clone(), loose.clone()],
            0
        ));
        assert!(!TimedSystem::upper_bound_attained(
            &[loose.clone(), strict.clone()],
            0
        ));
        assert!(TimedSystem::upper_bound_attained(
            std::slice::from_ref(&closed),
            0
        ));
        assert!(TimedSystem::upper_bound_attained(
            std::slice::from_ref(&loose),
            0
        ));
        // The same instant bounded both ways stops time at the strict one.
        assert!(!TimedSystem::upper_bound_attained(&[closed, strict], 0));
        assert!(TimedSystem::upper_bound_attained(
            &[bound(0, ClockOp::Equal, 3), loose],
            0
        ));
        // Every clock must be closed above: one strict clock is only approached.
        let strict_other = bound(1, ClockOp::Less, 1);
        let closed_five = bound(0, ClockOp::LessOrEqual, 5);
        assert!(!TimedSystem::upper_bounds_attained(&[
            closed_five.clone(),
            strict_other.clone()
        ]));
        assert!(TimedSystem::upper_bounds_attained(&[
            closed_five.clone(),
            bound(1, ClockOp::LessOrEqual, 1)
        ]));
        assert!(!TimedSystem::upper_bounds_attained(&[
            bound(0, ClockOp::Less, 3),
            bound(0, ClockOp::LessOrEqual, 5)
        ]));
        assert!(TimedSystem::upper_bounds_attained(&[
            closed_five,
            bound(1, ClockOp::GreaterOrEqual, 1)
        ]));
        // Another place's bound, or no upper bound, attains nothing.
        assert!(!TimedSystem::upper_bound_attained(&[other], 0));
        assert!(!TimedSystem::upper_bound_attained(&[], 0));
        assert!(!TimedSystem::upper_bound_attained(
            &[bound(0, ClockOp::GreaterOrEqual, 1)],
            0
        ));
    }

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum Denial {
        Work,
        Storage,
    }

    struct Admission {
        work: u64,
        storage: usize,
        work_limit: u64,
        storage_limit: usize,
        denial: Option<Denial>,
        cancel_after_storage: Option<Cancel>,
        integers: usize,
    }
    impl Default for Admission {
        fn default() -> Self {
            Self {
                work: 0,
                storage: 0,
                work_limit: u64::MAX,
                storage_limit: usize::MAX,
                denial: None,
                cancel_after_storage: None,
                integers: 0,
            }
        }
    }
    impl filament_exact::Reservation for Admission {
        fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
            let next = self
                .storage
                .checked_add(bytes)
                .ok_or(filament_exact::ReservationDenied)?;
            if next > self.storage_limit {
                self.denial = Some(Denial::Storage);
                return Err(filament_exact::ReservationDenied);
            }
            self.storage = next;
            Ok(())
        }
    }
    impl filament_exact::IntegerDecimalBudget for Admission {
        fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
            if self.storage > 0 {
                if let Some(cancel) = self.cancel_after_storage.as_ref() {
                    cancel.cancel(filament_exact::CancelCause::Requested);
                }
            }
            let next = self
                .work
                .checked_add(units)
                .ok_or(filament_exact::ReservationDenied)?;
            if next > self.work_limit {
                self.denial = Some(Denial::Work);
                return Err(filament_exact::ReservationDenied);
            }
            self.work = next;
            Ok(())
        }
    }
    impl ModelKeyBudget for Admission {
        fn integer(&mut self, _: &Integer) -> Result<(), filament_exact::ReservationDenied> {
            self.integers += 1;
            Ok(())
        }
    }

    fn constraint(clock: usize, bound: i64) -> CheckedClockConstraint {
        filament_checked::construct::checked_clock_constraint(
            filament_checked::model::timed::ClockId::from_index(clock),
            Vec::new(),
            Vec::new(),
            None,
            filament_checked::model::task::ClockOp::GreaterOrEqual,
            exact(bound),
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
    fn admitted_compared_constraints_preserve_original_order_and_cumulative_funding() {
        let guards = [
            vec![
                part(vec![constraint(2, 3), constraint(0, 1)]),
                part(vec![constraint(1, 2)]),
            ],
            vec![part(vec![constraint(3, 4)])],
        ];
        let invariant = [constraint(4, 5)];
        let legacy = infallible(collect_constraints(
            guards.iter().map(Vec::as_slice),
            std::iter::once(invariant.as_slice()),
            &mut LegacyFunding,
        ));
        let cancel = Cancel::new();
        let mut budget = Admission::default();
        let actual = collect_constraints(
            guards.iter().map(Vec::as_slice),
            std::iter::once(invariant.as_slice()),
            &mut CallerFunding {
                budget: &mut budget,
                cancel: &cancel,
            },
        )
        .unwrap();
        assert_eq!(
            actual
                .iter()
                .map(|constraint| constraint.clock().index())
                .collect::<Vec<_>>(),
            vec![2, 0, 1, 3, 4]
        );
        assert_eq!(actual, legacy);
        assert!(
            std::ptr::eq(actual[0], &guards[0][0].clocks()[0]),
            "constraints borrow the original source atom"
        );
        let first_storage = budget.storage;
        let first_work = budget.work;
        assert!(first_storage > 0 && first_work > 0);
        collect_constraints(
            guards.iter().map(Vec::as_slice),
            std::iter::once(invariant.as_slice()),
            &mut CallerFunding {
                budget: &mut budget,
                cancel: &cancel,
            },
        )
        .unwrap();
        assert_eq!(budget.storage, first_storage * 2);
        assert_eq!(budget.work, first_work * 2);
        assert_eq!(
            budget.integers, 0,
            "enumeration borrows bounds without rendering or cloning their scalar values"
        );
        let mut denied = Admission {
            storage_limit: 0,
            ..Admission::default()
        };
        assert_eq!(
            collect_constraints(
                guards.iter().map(Vec::as_slice),
                std::iter::once(invariant.as_slice()),
                &mut CallerFunding {
                    budget: &mut denied,
                    cancel: &cancel
                }
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(denied.denial, Some(Denial::Storage));
        assert_eq!(denied.storage, 0);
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
        let legacy = infallible(carry_moves(
            clock_rows,
            std::iter::once(writes.iter().map(|(field, written)| (*field, written))),
            &mut LegacyFunding,
        ));
        let cancel = Cancel::new();
        let mut budget = Admission::default();
        let moves = carry_moves(
            clock_rows,
            std::iter::once(writes.iter().map(|(field, written)| (*field, written))),
            &mut CallerFunding {
                budget: &mut budget,
                cancel: &cancel,
            },
        )
        .unwrap();
        assert_eq!(moves, vec![(1, 0), (2, 0), (2, 1), (2, 0)]);
        assert_eq!(moves,legacy,"duplicate reads and differing collection shapes retain the original conservative edges");
        let mut caps = [0_u64, 1, 9, 2];
        let mut legacy_caps = caps;
        infallible(raise_caps(&mut legacy_caps, &legacy, &mut LegacyFunding));
        raise_caps(
            &mut caps,
            &moves,
            &mut CallerFunding {
                budget: &mut budget,
                cancel: &cancel,
            },
        )
        .unwrap();
        assert_eq!(caps, [9, 9, 9, 2]);
        assert_eq!(caps, legacy_caps);
        let before = budget.storage;
        raise_caps(
            &mut caps,
            &moves,
            &mut CallerFunding {
                budget: &mut budget,
                cancel: &cancel,
            },
        )
        .unwrap();
        assert_eq!(
            budget.storage, before,
            "u64 closure copies require no guessed generic Clone allocation"
        );
        assert_eq!(budget.integers, 0);
        let mut read = Vec::new();
        fields_read_in(
            &writes[1].1,
            &mut read,
            &mut CallerFunding {
                budget: &mut budget,
                cancel: &cancel,
            },
        )
        .unwrap();
        assert_eq!(
            read,
            vec!["a", "b", "a"],
            "fresh/element nodes carry no receiver field, and source precedes body"
        );
    }

    #[trace("FR-196-AC-20", "FR-236-AC-3", "FSpec-FR-725-AC-16")]
    #[test]
    fn native_source_walk_and_cap_closure_stop_before_unpaid_work_with_original_cancellation() {
        let cancel = Cancel::new();
        let paths = [clock_path("a", true), clock_path("b", true)];
        let write = carried("a");
        let clocks = || {
            paths
                .iter()
                .enumerate()
                .map(|(index, path)| (index, path.as_slice()))
        };
        let mut denied = Admission {
            work_limit: 0,
            ..Admission::default()
        };
        assert_eq!(
            carry_moves(
                clocks,
                std::iter::once(std::iter::once(("b", &write))),
                &mut CallerFunding {
                    budget: &mut denied,
                    cancel: &cancel
                }
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(denied.denial, Some(Denial::Work));
        assert_eq!(denied.storage, 0);
        let mut caps = [0_u64, 7];
        let mut denied = Admission {
            work_limit: 2,
            ..Admission::default()
        };
        assert_eq!(
            raise_caps(
                &mut caps,
                &[(1, 0)],
                &mut CallerFunding {
                    budget: &mut denied,
                    cancel: &cancel
                }
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(
            caps,
            [0, 7],
            "the copy is refused before mutating an unpaid source cap"
        );
        let cancelled = Cancel::new();
        cancelled.cancel(filament_exact::CancelCause::Deadline);
        assert_eq!(
            raise_caps(
                &mut caps,
                &[(1, 0)],
                &mut CallerFunding {
                    budget: &mut Admission::default(),
                    cancel: &cancelled
                }
            ),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        );
        let cancelled = Cancel::new();
        let mut budget = Admission {
            cancel_after_storage: Some(cancelled.clone()),
            ..Admission::default()
        };
        assert_eq!(
            carry_moves(
                clocks,
                std::iter::once(std::iter::once(("b", &write))),
                &mut CallerFunding {
                    budget: &mut budget,
                    cancel: &cancelled
                }
            ),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        );
        let guards = [vec![part(vec![constraint(0, 1)])]];
        let mut denied = Admission {
            work_limit: 0,
            ..Admission::default()
        };
        assert_eq!(
            collect_constraints(
                guards.iter().map(Vec::as_slice),
                std::iter::empty(),
                &mut CallerFunding {
                    budget: &mut denied,
                    cancel: &cancel
                }
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(denied.storage, 0);
    }

    #[trace("FR-196-AC-20", "FSpec-FR-725-AC-16")]
    #[test]
    fn native_carry_path_names_are_funded_before_utf8_comparison() {
        let cancel = Cancel::new();
        let mut denied = Admission {
            work_limit: 4,
            ..Admission::default()
        };
        let path = [ClockPlaceStep::Field("λ".into())];
        assert_eq!(
            same_place(
                &path,
                &path,
                &mut CallerFunding {
                    budget: &mut denied,
                    cancel: &cancel
                }
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(
            denied.work, 2,
            "length and pair visits precede the denied three-byte comparison bound"
        );
        assert_eq!(denied.denial, Some(Denial::Work));
        assert_eq!(denied.storage, 0);
        let mut admitted = Admission::default();
        assert!(same_place(
            &[ClockPlaceStep::Slot(shape(true))],
            &[ClockPlaceStep::Slot(shape(false))],
            &mut CallerFunding {
                budget: &mut admitted,
                cancel: &cancel
            }
        )
        .unwrap());
        assert!(!same_place(
            &[ClockPlaceStep::Field("x".into())],
            &[ClockPlaceStep::Union("x".into())],
            &mut CallerFunding {
                budget: &mut admitted,
                cancel: &cancel
            }
        )
        .unwrap());
    }

    fn exact(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    #[test]
    fn half_open_intervals_cover_only_with_their_shared_end() {
        let closed = DelayInterval::of(&exact(0), ClockOp::LessOrEqual, &exact(1));
        let open_above = DelayInterval::of(&exact(0), ClockOp::Greater, &exact(1));
        let closed_above = DelayInterval::of(&exact(0), ClockOp::GreaterOrEqual, &exact(1));
        let open = DelayInterval::of(&exact(0), ClockOp::Less, &exact(1));
        assert!(covers(&[closed.clone(), open_above], &exact(5)));
        assert!(covers(&[open.clone(), closed_above], &exact(5)));
        assert!(!covers(
            &[
                open,
                DelayInterval::of(&exact(0), ClockOp::Greater, &exact(1))
            ],
            &exact(5)
        ));
        assert!(covers(std::slice::from_ref(&closed), &exact(1)));
        assert!(!covers(&[closed], &exact(2)));
        assert!(!covers(
            &[DelayInterval::of(&exact(0), ClockOp::Greater, &exact(0))],
            &exact(1)
        ));
    }

    #[test]
    fn an_equality_holds_at_one_delay() {
        let point = DelayInterval::of(&exact(1), ClockOp::Equal, &exact(3));
        assert!(point.contains(&exact(2)));
        assert!(!point.contains(&exact(1)));
        assert!(!point.is_empty());
        assert!(DelayInterval::of(&exact(4), ClockOp::Equal, &exact(3))
            .meet(&DelayInterval::all())
            .is_empty());
    }
}

#[cfg(test)]
mod fields_read_tests {
    use super::{fields_read, CheckedClockWritten};
    use filament_exact::CollectionKind;
    use ix_trace_rs::trace;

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
