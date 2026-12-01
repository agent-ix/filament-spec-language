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

use filament_exact::{Integer, NonZeroInteger, Rational};

use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::task::ClockOp;
use fsl_semantics::source::{ClockConstraint, ConvexPart, PlaceStep, Written};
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
    pub(in crate::simulation::model) fn compared_constraints(&self) -> Vec<&ClockConstraint> {
        let Some(model) = self.timed_model() else {
            return Vec::new();
        };
        let mut parts: Vec<&ConvexPart> = model
            .guards()
            .iter()
            .flat_map(|guard| guard.parts())
            .collect();
        let mut found = Vec::new();
        let mut next = 0;
        while let Some(part) = parts.get(next).copied() {
            next += 1;
            found.extend(part.clocks());
            parts.extend(part.families().iter().flat_map(|family| family.parts()));
        }
        found.extend(
            model
                .invariants()
                .iter()
                .flat_map(|invariant| invariant.bounds()),
        );
        found
    }

    /// Raise each clock field's entry of `largest`, indexed as the model's
    /// clock fields are, to the entry of every field a collection write carries its value into
    /// (FR-230 "Collection-valued writes"), directly or through further
    /// writes: the value is compared with that field's constants after the
    /// write. Every engine's per-field bound or cap is read through this.
    pub fn raise_by_carries<T: Clone + Ord>(&self, largest: &mut [T]) {
        let Some(model) = self.timed_model() else {
            return;
        };
        // `(into, from)`: a write moves a value of `from` into `into`.
        let mut moves = Vec::new();
        for write in model.resets().iter().flat_map(|resets| resets.writes()) {
            let mut read = Vec::new();
            fields_read(write.written(), &mut read);
            for (into, below) in model
                .clock_fields()
                .filter_map(|(id, field)| Some((id, below_slot(field.path(), write.field())?)))
            {
                for source in &read {
                    moves.extend(model.clock_fields().filter_map(|(from, field)| {
                        let from_below = below_slot(field.path(), source)?;
                        same_place(below, from_below).then_some((into.index(), from.index()))
                    }));
                }
            }
        }
        // Entries only rise, each to another's, so this ends.
        let mut raised = true;
        while raised {
            raised = false;
            for &(into, from) in &moves {
                let (Some(after), Some(before)) = (largest.get(into), largest.get(from)) else {
                    continue;
                };
                if after > before {
                    let after = after.clone();
                    if let Some(entry) = largest.get_mut(from) {
                        *entry = after;
                        raised = true;
                    }
                }
            }
        }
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

/// The receiver's collection fields `written` carries elements from, in
/// pre-order. The nodes are visited from an explicit heap stack, so a write
/// of any nesting depth uses a fixed native stack.
fn fields_read<'w>(written: &'w Written, read: &mut Vec<&'w str>) {
    let mut pending = vec![written];
    while let Some(written) = pending.pop() {
        match written {
            Written::Field { field, .. } => read.push(field),
            // A traversal's element is read from its `Map`'s source; a fresh
            // element carries no clock.
            Written::Element(_) | Written::Fresh(_) => {}
            Written::Literal { occurrences, .. } => pending.extend(occurrences.iter().rev()),
            Written::Filter(source) | Written::Flatten(source) | Written::Convert(source) => {
                pending.push(source);
            }
            Written::Map { source, body } => {
                pending.push(body);
                pending.push(source);
            }
        }
    }
}

/// The steps of a clock's `path` below a slot of the collection field
/// `collection`.
fn below_slot<'p>(path: &'p [PlaceStep], collection: &str) -> Option<&'p [PlaceStep]> {
    match path {
        [PlaceStep::Field(head), PlaceStep::Slot(_), below @ ..] if head == collection => {
            Some(below)
        }
        _ => None,
    }
}

/// Whether two paths below an element name the same clock of it, whatever
/// the shapes of the collections on the way.
fn same_place(left: &[PlaceStep], right: &[PlaceStep]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|pair| {
            matches!(pair, (PlaceStep::Slot(_), PlaceStep::Slot(_))) || pair.0 == pair.1
        })
}

#[cfg(test)]
mod tests {
    use super::*;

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
    use super::{fields_read, Written};
    use filament_exact::CollectionKind;
    use ix_trace_rs::trace;

    /// The recursive body [`fields_read`] replaced.
    fn recursive<'w>(written: &'w Written, read: &mut Vec<&'w str>) {
        match written {
            Written::Field { field, .. } => read.push(field),
            Written::Element(_) | Written::Fresh(_) => {}
            Written::Literal { occurrences, .. } => {
                for occurrence in occurrences {
                    recursive(occurrence, read);
                }
            }
            Written::Filter(source) | Written::Flatten(source) | Written::Convert(source) => {
                recursive(source, read);
            }
            Written::Map { source, body } => {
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

    fn random(rng: &mut Rng, depth: usize) -> Written {
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(8)
        };
        let inner = |rng: &mut Rng| Box::new(random(rng, depth.saturating_sub(1)));
        match choice {
            0 => Written::Field {
                field: format!("f{}", rng.below(9)),
                pre: rng.below(2) == 0,
            },
            1 => Written::Element("e".to_owned()),
            2 => Written::Fresh(Vec::new()),
            3 => Written::Literal {
                kind: CollectionKind::Sequence,
                occurrences: (0..rng.below(4)).map(|_| random(rng, depth - 1)).collect(),
            },
            4 => Written::Filter(inner(rng)),
            5 => Written::Flatten(inner(rng)),
            6 => Written::Convert(inner(rng)),
            _ => Written::Map {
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
    /// 512 KiB stack. `Written` belongs to the checker and still drops
    /// recursively, so the test takes it apart one level at a time.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn fields_read_takes_a_100000_deep_write_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut written = Written::Field {
                    field: "deep".to_owned(),
                    pre: true,
                };
                for level in 0..100_000 {
                    written = if level % 2 == 0 {
                        Written::Flatten(Box::new(written))
                    } else {
                        Written::Map {
                            source: Box::new(written),
                            body: Box::new(Written::Element("e".to_owned())),
                        }
                    };
                }
                let mut read = Vec::new();
                fields_read(&written, &mut read);
                assert_eq!(read, ["deep"]);
                loop {
                    written = match written {
                        Written::Flatten(source) | Written::Map { source, .. } => *source,
                        _ => break,
                    };
                }
            })
            .expect("the thread starts")
            .join()
            .expect("no stack overflow on a 512 KiB stack");
    }
}
