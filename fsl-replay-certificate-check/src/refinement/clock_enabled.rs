// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-899 "Timed subjects": which abstract transitions a timed abstract
//! subject enables at the instants of a concrete lasso's loop.
//!
//! The loop is read as repeated forever. A clock the loop resets takes the
//! value its last reset gives it, cyclically, plus the delays since; a clock
//! the loop never resets is past every constant of the model (FR-236 "Timed
//! lasso"), so a lower bound on it holds and an upper bound fails. The delay
//! before each loop step is split at the instants where a guard constant is
//! crossed into points and open stretches, and each segment names the steps
//! each hidden candidate enables there (FR-232: a convex part of the guard
//! holds and the target satisfies its time invariants). This is the
//! checker's own reading: the product in `fsl-engine-zone` splits its cells by
//! the same guards with its own code.

use filament_checked::model::task::ClockOp;
use filament_exact::{Integer, Rational, RationalArithmetic, Stop};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    GuardedStep, ModelSystem, PlaceConstraint, TimedStop, TimedSystem,
};
use fsl_eval::simulation::ExpansionFailure;
use fsl_eval::simulation::StateKeyError;
use fsl_semantics::model::state::ModelState;

use crate::certificate::exact_ops::{
    copy_place_constraints, copy_rational, growth, order, rational, whole, Route,
};
use crate::refinement::clock_rows::{
    key_carried, row_clock_step, timed_carried, RowClockError, RowClockStep,
};
use crate::refinement::failure::Taken;

/// The transitions enabled at one segment of a delay: each with the key of
/// the candidate state that enables it.
pub(super) type SegmentEnabled = Vec<(usize, Vec<u8>, ModelTransition)>;

/// One segment of a loop step's delay: what the alive candidates enable and
/// which candidates are alive. A candidate is alive at an instant while its
/// own time invariant holds there (FR-900 "Delay"); a dead one has no run
/// along the loop from then on.
#[derive(Clone, Debug)]
pub struct Segment {
    /// The transitions the alive candidates enable.
    pub enabled: SegmentEnabled,
    /// The state keys of the candidates whose invariant holds.
    pub alive: Vec<(usize, Vec<u8>)>,
}

/// A clock's value at the start of a loop step; `None` is past every
/// constant.
type Value = Option<Rational>;

/// The exact zero under the route.
fn zero(route: &(impl Route + ?Sized)) -> Result<Rational, Stop> {
    whole(&Integer::zero(), route)
}

/// A copy of each clock of `values` under the route.
fn copy_values(values: &[Value], route: &(impl Route + ?Sized)) -> Result<Vec<Value>, Stop> {
    let mut copied = Vec::new();
    growth(&mut copied, values.len(), route)?;
    for value in values {
        copied.push(
            value
                .as_ref()
                .map(|value| copy_rational(value, route))
                .transpose()?,
        );
    }
    Ok(copied)
}

/// `places` clocks, each past every constant.
fn past_every_constant(places: usize, route: &(impl Route + ?Sized)) -> Result<Vec<Value>, Stop> {
    let mut values = Vec::new();
    growth(&mut values, places, route)?;
    values.resize_with(places, || None);
    Ok(values)
}

/// Whether `place op bound` holds `after` time units past `value`.
fn holds(
    op: ClockOp,
    value: Option<&Rational>,
    after: &Rational,
    bound: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<bool, Stop> {
    let Some(value) = value else {
        return Ok(matches!(op, ClockOp::Greater | ClockOp::GreaterOrEqual));
    };
    let now = rational(RationalArithmetic::Add(value, after), route)?;
    let ordering = order(&now, bound, route)?;
    Ok(match op {
        ClockOp::Less => ordering.is_lt(),
        ClockOp::LessOrEqual => ordering.is_le(),
        ClockOp::Equal => ordering.is_eq(),
        ClockOp::GreaterOrEqual => ordering.is_ge(),
        ClockOp::Greater => ordering.is_gt(),
    })
}

/// Why the abstract clocks of a loop cannot be read.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.label())]
pub(crate) enum ClockReadError {
    /// Timed-abstract-loop-shape.
    LoopShape,
    /// Timed-abstract-midpoint.
    Midpoint,
    /// Timed-abstract-invariant.
    Invariant,
    /// Timed-abstract-state-key.
    StateKey,
    /// Timed-abstract-guard.
    Guard,
    /// Timed-abstract-rows.
    Rows,
}

impl ClockReadError {
    /// The fault label.
    #[must_use]
    pub(crate) const fn label(self) -> &'static str {
        match self {
            Self::LoopShape => "timed-abstract-loop-shape",
            Self::Midpoint => "timed-abstract-midpoint",
            Self::Invariant => "timed-abstract-invariant",
            Self::StateKey => "timed-abstract-state-key",
            Self::Guard => "timed-abstract-guard",
            Self::Rows => "timed-abstract-rows",
        }
    }
}

/// Why a reading ended: a fault of the abstract subject, or a stop of the
/// route, which is carried as it is.
enum Unread {
    Fault(ClockReadError),
    Stopped(ExpansionFailure),
}

impl From<ClockReadError> for Unread {
    fn from(fault: ClockReadError) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for Unread {
    fn from(stop: Stop) -> Self {
        Self::Stopped(ExpansionFailure::from_stop(stop))
    }
}

/// A kernel stop of a reading whose semantic refusal is `fault`; any other
/// stop is carried.
fn exact(fault: ClockReadError) -> impl Fn(Stop) -> Unread {
    move |stop| match stop {
        Stop::Semantic(_) => Unread::Fault(fault),
        stop => Unread::Stopped(ExpansionFailure::from_stop(stop)),
    }
}

/// A timed stop of a reading whose own failure is `fault`; a carried kernel
/// stop stays the stop.
fn timed_stop(fault: ClockReadError) -> impl Fn(TimedStop) -> Unread {
    move |stop| timed_carried(stop).map_or(Unread::Fault(fault), Unread::Stopped)
}

/// A state key error: no key is a fault, a stop is carried.
fn key_stop(error: StateKeyError) -> Unread {
    key_carried(error).map_or(Unread::Fault(ClockReadError::StateKey), Unread::Stopped)
}

/// Each convex part of `step`'s guard with the target's time invariants on
/// the clocks the step does not reset; none when a reset value breaks a
/// target bound.
fn enabling_parts(
    timed: &TimedSystem<'_, '_>,
    step: &GuardedStep,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Vec<PlaceConstraint>>, Unread> {
    let target = timed
        .invariants(step.post(), ctx)
        .map_err(timed_stop(ClockReadError::Invariant))?;
    let ctx: &EvalContext<'_> = ctx;
    let mut pulled_back = Vec::new();
    growth(&mut pulled_back, target.len(), ctx)?;
    let start = zero(ctx)?;
    for bound in &target {
        if let Some((_, value)) = step
            .resets()
            .iter()
            .find(|(place, _)| *place == bound.place())
        {
            if !holds(bound.op(), Some(value), &start, bound.bound(), ctx)
                .map_err(exact(ClockReadError::Invariant))?
            {
                return Ok(Vec::new());
            }
            continue;
        }
        let place = step
            .carries()
            .iter()
            .find(|(target, _)| *target == bound.place())
            .map_or(bound.place(), |(_, source)| *source);
        pulled_back.push(PlaceConstraint::new(
            place,
            bound.op(),
            copy_rational(bound.bound(), ctx)?,
        ));
    }
    let mut parts = Vec::new();
    growth(&mut parts, step.parts().len(), ctx)?;
    for part in step.parts() {
        let mut joined = copy_place_constraints(part, ctx)?;
        growth(&mut joined, pulled_back.len(), ctx)?;
        joined.extend(copy_place_constraints(&pulled_back, ctx)?);
        parts.push(joined);
    }
    Ok(parts)
}

/// One candidate step of a loop position with its enabling parts.
struct Enabling {
    ordinal: usize,
    key: Vec<u8>,
    transition: ModelTransition,
    parts: Vec<Vec<PlaceConstraint>>,
}

type CandidateInvariants = Vec<(usize, Vec<u8>, Vec<PlaceConstraint>)>;

/// Each candidate's state key with its own time invariants.
fn candidate_invariants(
    abstract_system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    candidates: &[ModelState],
    ctx: &mut EvalContext<'_>,
) -> Result<CandidateInvariants, Unread> {
    let mut held = Vec::new();
    growth(&mut held, candidates.len(), &*ctx)?;
    for (ordinal, candidate) in candidates.iter().enumerate() {
        let key = abstract_system
            .state_key_of(candidate, ctx)
            .map_err(key_stop)?
            .0;
        let state = abstract_system.pre_state(candidate.clone(), abstract_system.declared_anchor());
        let own = timed
            .invariants(&state, ctx)
            .map_err(timed_stop(ClockReadError::Invariant))?;
        held.push((ordinal, key, own));
    }
    Ok(held)
}

/// Whether every invariant of `own` holds `instant` past `values`.
fn own_holds(
    own: &[PlaceConstraint],
    values: &[Value],
    instant: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<bool, Stop> {
    for constraint in own {
        let Some(value) = values.get(constraint.place()) else {
            return Ok(false);
        };
        if !holds(
            constraint.op(),
            value.as_ref(),
            instant,
            constraint.bound(),
            route,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The enabling parts of every step of every candidate.
fn enablings(
    abstract_system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    candidates: &[ModelState],
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Enabling>, Unread> {
    let mut held = Vec::new();
    for (ordinal, candidate) in candidates.iter().enumerate() {
        let key = abstract_system
            .state_key_of(candidate, ctx)
            .map_err(key_stop)?
            .0;
        let state = abstract_system.pre_state(candidate.clone(), abstract_system.declared_anchor());
        let steps = timed
            .guarded_steps(&state, ctx)
            .map_err(timed_stop(ClockReadError::Guard))?;
        growth(&mut held, steps.len(), &*ctx)?;
        for step in steps {
            let parts = enabling_parts(timed, &step, ctx)?;
            held.push(Enabling {
                ordinal,
                key: key.clone(),
                transition: step.transition().clone(),
                parts,
            });
        }
    }
    Ok(held)
}

/// The clock step the loop step `taken` asks of the abstract clocks, from
/// the candidates it leaves: `None` for no change, `Some(Err(()))` when one
/// valuation cannot follow it.
fn clock_step(
    abstract_system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    candidates: &[ModelState],
    taken: &Taken,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Option<GuardedStep>, ()>, Unread> {
    match taken {
        Taken::Stutter => Ok(Ok(None)),
        Taken::Abstract(transitions) => {
            for candidate in candidates {
                let state =
                    abstract_system.pre_state(candidate.clone(), abstract_system.declared_anchor());
                for step in timed
                    .guarded_steps(&state, ctx)
                    .map_err(timed_stop(ClockReadError::Guard))?
                {
                    if transitions.contains(step.transition()) {
                        return Ok(Ok(Some(step)));
                    }
                }
            }
            Ok(Err(()))
        }
        Taken::CandidateSteps(rows) => {
            match row_clock_step(abstract_system, timed, candidates, rows, ctx).map_err(
                |error| match error {
                    RowClockError::Stopped(stop) => Unread::Stopped(stop),
                    RowClockError::Key | RowClockError::Expansion => {
                        Unread::Fault(ClockReadError::Rows)
                    }
                },
            )? {
                RowClockStep::Stutter => Ok(Ok(None)),
                RowClockStep::Agreed(step) => Ok(Ok(Some(*step))),
                RowClockStep::Disagree => Ok(Err(())),
            }
        }
        Taken::Protocol(_)
        | Taken::ProtocolTraces(_)
        | Taken::ProtocolPathRefs(_)
        | Taken::Failing => Ok(Err(())),
    }
}

/// A loop step's clock operation: carries (destination, source), simultaneous
/// from the clocks before it, then resets.
#[derive(Debug, Default)]
struct ClockMove {
    carries: Vec<(usize, usize)>,
    resets: Vec<(usize, Rational)>,
}

impl ClockMove {
    fn of(step: Option<&GuardedStep>, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        let Some(step) = step else {
            return Ok(Self::default());
        };
        let mut carries = Vec::new();
        growth(&mut carries, step.carries().len(), route)?;
        carries.extend_from_slice(step.carries());
        let mut resets = Vec::new();
        growth(&mut resets, step.resets().len(), route)?;
        for (place, value) in step.resets() {
            resets.push((*place, copy_rational(value, route)?));
        }
        Ok(Self { carries, resets })
    }
}

/// The abstract clocks after `delay` and then `clock_move`.
fn advance(
    values: &[Value],
    delay: Option<&Rational>,
    clock_move: &ClockMove,
    route: &(impl Route + ?Sized),
) -> Result<Vec<Value>, Stop> {
    let mut next: Vec<Value> = Vec::new();
    growth(&mut next, values.len(), route)?;
    for value in values {
        next.push(match (value, delay) {
            (Some(value), Some(delay)) => {
                Some(rational(RationalArithmetic::Add(value, delay), route)?)
            }
            (Some(value), None) => Some(copy_rational(value, route)?),
            (None, _) => None,
        });
    }
    let before = copy_values(&next, route)?;
    for (to, from) in &clock_move.carries {
        if let (Some(slot), Some(source)) = (next.get_mut(*to), before.get(*from)) {
            *slot = source
                .as_ref()
                .map(|source| copy_rational(source, route))
                .transpose()?;
        }
    }
    for (place, value) in &clock_move.resets {
        if let Some(slot) = next.get_mut(*place) {
            *slot = Some(copy_rational(value, route)?);
        }
    }
    Ok(next)
}

/// The clocks at each loop step's start once the loop's valuation repeats,
/// found in at most `passes` passes from every clock past every constant;
/// `None` when it does not repeat in them.
fn settled_starts(
    moves: &[ClockMove],
    delays: &[Option<Rational>],
    places: usize,
    passes: usize,
    route: &(impl Route + ?Sized),
) -> Result<Option<Vec<Vec<Value>>>, Stop> {
    let mut start = past_every_constant(places, route)?;
    let mut starts: Vec<Vec<Value>> = Vec::new();
    for _ in 0..passes {
        let mut current = copy_values(&start, route)?;
        starts.clear();
        growth(&mut starts, moves.len(), route)?;
        for (clock_move, delay) in moves.iter().zip(delays) {
            let next = advance(&current, delay.as_ref(), clock_move, route)?;
            starts.push(current);
            current = next;
        }
        if current == start {
            return Ok(Some(starts));
        }
        start = current;
    }
    Ok(None)
}

/// The instants of a delay of `span` (`None`: forever) at which one of
/// `constraints` changes truth, with the points between them: the delay's
/// start, each guard constant crossed strictly inside it, its end, and the
/// midpoints of consecutive ones.
fn instants_of<'c>(
    constraints: impl Iterator<Item = &'c PlaceConstraint>,
    values: &[Value],
    span: Option<&Rational>,
    route: &(impl Route + ?Sized),
) -> Result<Vec<Rational>, Unread> {
    let start = zero(route)?;
    let one = whole(&Integer::one(), route)?;
    let two = rational(RationalArithmetic::Add(&one, &one), route)
        .map_err(exact(ClockReadError::Midpoint))?;
    let mut crossings = Vec::new();
    growth(&mut crossings, 1, route)?;
    crossings.push(copy_rational(&start, route)?);
    if let Some(span) = span {
        for constraint in constraints {
            if let Some(Some(value)) = values.get(constraint.place()) {
                let at = rational(
                    RationalArithmetic::Subtract(constraint.bound(), value),
                    route,
                )
                .map_err(exact(ClockReadError::Guard))?;
                if order(&at, &start, route)?.is_gt() && order(&at, span, route)?.is_lt() {
                    growth(&mut crossings, 1, route)?;
                    crossings.push(at);
                }
            }
        }
        growth(&mut crossings, 1, route)?;
        crossings.push(copy_rational(span, route)?);
    }
    // The crossings in exact order, each once.
    let mut points: Vec<Rational> = Vec::new();
    growth(&mut points, crossings.len(), route)?;
    for crossing in crossings {
        let mut at = points.len();
        let mut held = false;
        for (index, point) in points.iter().enumerate() {
            let ordering = order(point, &crossing, route)?;
            if ordering.is_eq() {
                held = true;
                break;
            }
            if ordering.is_gt() {
                at = index;
                break;
            }
        }
        if !held {
            points.insert(at, crossing);
        }
    }
    let mut instants = Vec::new();
    growth(&mut instants, points.len().saturating_mul(2), route)?;
    for (position, point) in points.iter().enumerate() {
        instants.push(copy_rational(point, route)?);
        if let Some(next) = points.get(position + 1) {
            let sum = rational(RationalArithmetic::Add(point, next), route)
                .map_err(exact(ClockReadError::Midpoint))?;
            instants.push(
                rational(RationalArithmetic::Divide(&sum, &two), route)
                    .map_err(exact(ClockReadError::Midpoint))?,
            );
        }
    }
    Ok(instants)
}

/// Whether some part of `parts` holds `instant` past `values`.
fn part_holds(
    parts: &[Vec<PlaceConstraint>],
    values: &[Value],
    instant: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<bool, Stop> {
    for part in parts {
        if own_holds(part, values, instant, route)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Each loop step's delay segments, in loop order.
pub(crate) type LoopSegments = Vec<Vec<Segment>>;

/// For each loop step, the segments of its delay with the transitions each
/// enables. `candidates[j]` are the abstract candidates the step leaves,
/// `taken[j]` what it takes and `delays[j]` the delay before it (`None` for
/// an idle tail that waits forever). `Ok(Ok(None))` when one abstract clock
/// valuation cannot follow the loop, and `Ok(Err(_))` when the abstract
/// subject cannot be read or the inputs disagree in length.
///
/// # Errors
///
/// A stop of the route, carried as it is.
pub(crate) fn loop_segments(
    abstract_system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    candidates: &[&[ModelState]],
    taken: &[Taken],
    delays: &[Option<Rational>],
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Option<LoopSegments>, ClockReadError>, ExpansionFailure> {
    match read_loop(abstract_system, timed, (candidates, taken, delays), ctx) {
        Ok(segments) => Ok(Ok(segments)),
        Err(Unread::Fault(fault)) => Ok(Err(fault)),
        Err(Unread::Stopped(stop)) => Err(stop),
    }
}

/// [`loop_segments`] with its fault and its stop in one error.
fn read_loop(
    abstract_system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    (candidates, taken, delays): (&[&[ModelState]], &[Taken], &[Option<Rational>]),
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Vec<Vec<Segment>>>, Unread> {
    if candidates.len() != taken.len() || taken.len() != delays.len() {
        return Err(ClockReadError::LoopShape.into());
    }
    let places = timed.places().len();
    let mut moves = Vec::new();
    growth(&mut moves, taken.len(), &*ctx)?;
    for (candidates, taken) in candidates.iter().zip(taken) {
        match clock_step(abstract_system, timed, candidates, taken, ctx)? {
            Ok(step) => moves.push(ClockMove::of(step.as_ref(), &*ctx)?),
            Err(()) => return Ok(None),
        }
    }
    let Some(starts) = settled_starts(&moves, delays, places, places + 2, &*ctx)? else {
        return Ok(None);
    };
    let mut loop_segments = Vec::new();
    growth(&mut loop_segments, moves.len(), &*ctx)?;
    for ((candidates, values), delay) in candidates.iter().zip(&starts).zip(delays) {
        let held = enablings(abstract_system, timed, candidates, ctx)?;
        let invariants = candidate_invariants(abstract_system, timed, candidates, ctx)?;
        let ctx: &EvalContext<'_> = ctx;
        // A terminal stutter waits past every constant.
        let waiting;
        let ageing: &[Value] = if delay.is_none() {
            waiting = past_every_constant(places, ctx)?;
            &waiting
        } else {
            values
        };
        let constraints = held
            .iter()
            .flat_map(|entry| entry.parts.iter().flatten())
            .chain(invariants.iter().flat_map(|(_, _, own)| own.iter()));
        let instants = instants_of(constraints, values, delay.as_ref(), ctx)?;
        let mut segments = Vec::new();
        growth(&mut segments, instants.len(), ctx)?;
        for instant in &instants {
            let mut alive: Vec<(usize, Vec<u8>)> = Vec::new();
            for (ordinal, key, own) in &invariants {
                if own_holds(own, ageing, instant, ctx).map_err(exact(ClockReadError::Invariant))? {
                    growth(&mut alive, 1, ctx)?;
                    alive.push((*ordinal, key.clone()));
                }
            }
            let mut enabled: SegmentEnabled = Vec::new();
            for entry in &held {
                let lives = alive
                    .iter()
                    .any(|(ordinal, key)| *ordinal == entry.ordinal && *key == entry.key);
                if !lives
                    || !part_holds(&entry.parts, values, instant, ctx)
                        .map_err(exact(ClockReadError::Guard))?
                {
                    continue;
                }
                let listed = enabled.iter().any(|(ordinal, key, transition)| {
                    *ordinal == entry.ordinal
                        && *key == entry.key
                        && *transition == entry.transition
                });
                if !listed {
                    growth(&mut enabled, 1, ctx)?;
                    enabled.push((entry.ordinal, entry.key.clone(), entry.transition.clone()));
                }
            }
            segments.push(Segment { enabled, alive });
        }
        loop_segments.push(segments);
    }
    Ok(Some(loop_segments))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certificate::exact_ops::RouteParts;
    use filament_exact::IntegerArithmetic;
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;

    fn route(fixture: &FixtureContext) -> RouteParts<'_> {
        RouteParts {
            bounds: fixture.bounds(),
            storage: fixture.storage().clone(),
        }
    }

    fn rational(numerator: i64, denominator: i64) -> Rational {
        let fixture = FixtureContext::new();
        let route = route(&fixture);
        let count = |value: i64| {
            (0..value.unsigned_abs()).fold(Integer::zero(), |sum, _| {
                let step = if value >= 0 {
                    IntegerArithmetic::Add(&sum, &Integer::one())
                } else {
                    IntegerArithmetic::Subtract(&sum, &Integer::one())
                };
                crate::certificate::exact_ops::integer(step, &route).expect("a small integer")
            })
        };
        crate::certificate::exact_ops::ratio(&count(numerator), &count(denominator), &route)
            .expect("a nonzero denominator")
    }

    fn whole(value: i64) -> Rational {
        rational(value, 1)
    }

    fn some(value: i64) -> Value {
        Some(whole(value))
    }

    fn part(place: usize, op: ClockOp, bound: i64) -> Vec<PlaceConstraint> {
        vec![PlaceConstraint::new(place, op, whole(bound))]
    }

    fn instants(
        parts: &[Vec<PlaceConstraint>],
        values: &[Value],
        span: Option<&Rational>,
    ) -> Vec<Rational> {
        let fixture = FixtureContext::new();
        let route = route(&fixture);
        match instants_of(parts.iter().flatten(), values, span, &route) {
            Ok(instants) => instants,
            Err(_) => panic!("the instants of a small delay"),
        }
    }

    fn enabled_at<'i>(
        parts: &[Vec<PlaceConstraint>],
        values: &[Value],
        instants: &'i [Rational],
    ) -> Vec<&'i Rational> {
        let fixture = FixtureContext::new();
        let route = route(&fixture);
        instants
            .iter()
            .filter(|instant| part_holds(parts, values, instant, &route).expect("holds"))
            .collect()
    }

    /// "Timed subjects": a clock the loop never resets is past every
    /// constant, so a lower bound on it holds and an upper bound or an
    /// equality fails.
    #[trace("TC-2536")]
    #[test]
    fn an_unreset_clock_holds_each_lower_bound_and_fails_each_upper_bound() {
        let fixture = FixtureContext::new();
        let route = route(&fixture);
        let after = whole(5);
        let bound = whole(2);
        for (op, expected) in [
            (ClockOp::Greater, true),
            (ClockOp::GreaterOrEqual, true),
            (ClockOp::Less, false),
            (ClockOp::LessOrEqual, false),
            (ClockOp::Equal, false),
        ] {
            assert_eq!(
                holds(op, None, &after, &bound, &route).expect("holds"),
                expected,
                "{op:?}"
            );
        }
    }

    /// A finite clock compares by its value past the delay.
    #[trace("TC-2536")]
    #[test]
    fn a_finite_clock_compares_by_its_value_after_the_delay() {
        let fixture = FixtureContext::new();
        let route = route(&fixture);
        let value = whole(1);
        let at = |op, after, bound| {
            holds(op, Some(&value), &whole(after), &whole(bound), &route).expect("holds")
        };
        assert!(at(ClockOp::Equal, 1, 2));
        assert!(!at(ClockOp::Equal, 2, 2));
        assert!(at(ClockOp::LessOrEqual, 1, 2));
        assert!(!at(ClockOp::Less, 1, 2));
        assert!(at(ClockOp::GreaterOrEqual, 1, 2));
        assert!(!at(ClockOp::Greater, 1, 2));
    }

    /// An equality guard is enabled only at the point where the clock
    /// crosses its constant, and that point is an instant of the delay.
    #[trace("TC-2536")]
    #[test]
    fn an_equality_guard_is_enabled_only_at_its_crossing_point() {
        let parts = vec![part(0, ClockOp::Equal, 1)];
        let values = vec![some(0)];
        let span = whole(2);
        let instants = instants(&parts, &values, Some(&span));
        assert_eq!(enabled_at(&parts, &values, &instants), [&whole(1)]);
        assert!(instants.len() > 3, "points and stretches: {instants:?}");
    }

    /// A crossing exactly at the end of the delay is the delay's end, not a
    /// crossing inside it, and the end is enabled.
    #[trace("TC-2536")]
    #[test]
    fn a_crossing_at_the_end_of_the_delay_is_the_end_instant() {
        let parts = vec![part(0, ClockOp::GreaterOrEqual, 2)];
        let values = vec![some(0)];
        let span = whole(2);
        let instants = instants(&parts, &values, Some(&span));
        assert_eq!(instants.first(), Some(&whole(0)));
        assert_eq!(instants.last(), Some(&whole(2)));
        assert_eq!(enabled_at(&parts, &values, &instants), [&whole(2)]);
    }

    /// A terminal stutter waits forever: one instant, read with every clock
    /// past every constant.
    #[trace("TC-2536")]
    #[test]
    fn a_terminal_stutter_reads_one_instant_past_every_constant() {
        let parts = vec![part(0, ClockOp::GreaterOrEqual, 7)];
        let values: Vec<Value> = vec![None];
        let instants = instants(&parts, &values, None);
        assert_eq!(instants, [whole(0)]);
        assert_eq!(enabled_at(&parts, &values, &instants).len(), 1);
        let upper = vec![part(0, ClockOp::LessOrEqual, 7)];
        assert!(enabled_at(&upper, &values, &instants).is_empty());
    }

    /// A carry from an unreset clock leaves the destination past every
    /// constant; a reset makes a finite value that grows with the delay.
    #[trace("TC-2536")]
    #[test]
    fn a_carry_from_an_unreset_clock_stays_past_every_constant() {
        let fixture = FixtureContext::new();
        let route = route(&fixture);
        let moved = ClockMove {
            carries: vec![(1, 0)],
            resets: Vec::new(),
        };
        let after = advance(&[None, some(1)], Some(&whole(1)), &moved, &route).expect("advance");
        assert_eq!(after, [None, None]);
        let reset = ClockMove {
            carries: Vec::new(),
            resets: vec![(0, whole(0))],
        };
        let after = advance(&[None, None], Some(&whole(3)), &reset, &route).expect("advance");
        assert_eq!(after, [some(0), None]);
        let after =
            advance(&after, Some(&whole(3)), &ClockMove::default(), &route).expect("advance");
        assert_eq!(after, [some(3), None]);
    }

    /// A loop that resets its clock settles on the reset value; one that
    /// needs more passes than allowed settles on none.
    #[trace("TC-2536")]
    #[test]
    fn a_valuation_that_does_not_settle_in_the_passes_is_none() {
        let fixture = FixtureContext::new();
        let route = route(&fixture);
        let reset = ClockMove {
            carries: Vec::new(),
            resets: vec![(0, whole(0))],
        };
        let chain = || ClockMove {
            carries: vec![(1, 0)],
            resets: vec![(0, whole(0))],
        };
        let delays = [Some(whole(1))];
        let starts = settled_starts(std::slice::from_ref(&reset), &delays, 1, 3, &route)
            .expect("no stop")
            .expect("settles");
        assert_eq!(starts, [[some(0)]]);
        // The carry chain needs a pass to fill the second clock.
        assert!(settled_starts(&[chain()], &delays, 2, 1, &route)
            .expect("no stop")
            .is_none());
        assert!(settled_starts(&[chain()], &delays, 2, 4, &route)
            .expect("no stop")
            .is_some());
    }
}
