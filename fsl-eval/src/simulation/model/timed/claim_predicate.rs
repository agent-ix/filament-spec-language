// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-420 "Windows on an idle tail", FR-230 "Clock constraints and
//! guards": a claim predicate read at a timed state.
//!
//! A predicate that reads the discrete state only is read through the one
//! state-predicate route ([`ModelSystem::state_predicates`]). One that reads
//! a clock of the claim's `over` object is a disjunction of convex parts:
//! each part's data predicate is read through that same route at the
//! discrete state, and the parts whose data holds are kept with their clock
//! constraints placed on the `over` object's clock places. The reading then
//! answers at any clock valuation of that discrete state, and gives the
//! delays after which it holds: a stutter position of an idle tail stamped
//! `t0 + d` has the clocks of the tail's first position advanced by `d`,
//! since nothing resets a clock there (FSpec FR-416 "Positions").

use std::cmp::Ordering;

use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::task::ClockOp;
use filament_exact::{ObjectReference, Rational, Stop, Value};
use fsl_eval_kernel::try_sort_by;

use crate::context::EvalContext;
use ix_trace_rs::implements;

use super::super::state_predicate::PredicateReading;
use super::super::walk::stop;
use super::super::BROKEN;
use super::{ClockValuation, PlaceConstraint, TimedState, TimedSystem};
use crate::simulation::expansion::ExpansionFailure;
use crate::temporal::Numbers;

/// One interval of delays `d > 0`: its lower end, whether it holds that
/// end, and its upper end with whether it holds it, `None` when unbounded.
/// Its ends are ordered under bounds, so it has no `Clone`.
#[derive(Debug, Eq, PartialEq)]
pub struct DelaySpan {
    lower: Rational,
    lower_closed: bool,
    upper: Option<(Rational, bool)>,
}

impl DelaySpan {
    /// Every delay `d > 0`.
    fn positive(numbers: Numbers<'_>) -> Result<Self, Stop> {
        Ok(Self {
            lower: numbers.zero()?,
            lower_closed: false,
            upper: None,
        })
    }

    /// The lower end and whether the interval holds it.
    pub fn lower(&self) -> (&Rational, bool) {
        (&self.lower, self.lower_closed)
    }

    /// The upper end and whether the interval holds it; `None` when it is
    /// unbounded.
    pub fn upper(&self) -> Option<(&Rational, bool)> {
        self.upper.as_ref().map(|(value, closed)| (value, *closed))
    }

    fn is_empty(&self, numbers: Numbers<'_>) -> Result<bool, Stop> {
        Ok(match &self.upper {
            None => false,
            Some((upper, upper_closed)) => match numbers.order(&self.lower, upper)? {
                Ordering::Less => false,
                Ordering::Equal => !(self.lower_closed && *upper_closed),
                Ordering::Greater => true,
            },
        })
    }

    /// Raise the lower end to `edge` where that narrows the interval.
    fn raise(&mut self, edge: &Rational, closed: bool, numbers: Numbers<'_>) -> Result<(), Stop> {
        let higher = match numbers.order(&self.lower, edge)? {
            Ordering::Less => true,
            Ordering::Equal => self.lower_closed && !closed,
            Ordering::Greater => false,
        };
        if higher {
            self.lower = numbers.copy(edge)?;
            self.lower_closed = closed;
        }
        Ok(())
    }

    /// Lower the upper end to `edge` where that narrows the interval.
    fn lower_to(
        &mut self,
        edge: &Rational,
        closed: bool,
        numbers: Numbers<'_>,
    ) -> Result<(), Stop> {
        let lower = match &self.upper {
            None => true,
            Some((upper, upper_closed)) => match numbers.order(edge, upper)? {
                Ordering::Less => true,
                Ordering::Equal => *upper_closed && !closed,
                Ordering::Greater => false,
            },
        };
        if lower {
            self.upper = Some((numbers.copy(edge)?, closed));
        }
        Ok(())
    }

    /// The interval cut by `value + d op bound`.
    fn cut(
        mut self,
        value: &Rational,
        op: ClockOp,
        bound: &Rational,
        numbers: Numbers<'_>,
    ) -> Result<Self, Stop> {
        let edge = numbers.sub(bound, value)?;
        match op {
            ClockOp::GreaterOrEqual => self.raise(&edge, true, numbers)?,
            ClockOp::Greater => self.raise(&edge, false, numbers)?,
            ClockOp::LessOrEqual => self.lower_to(&edge, true, numbers)?,
            ClockOp::Less => self.lower_to(&edge, false, numbers)?,
            ClockOp::Equal => {
                self.raise(&edge, true, numbers)?;
                self.lower_to(&edge, true, numbers)?;
            }
        }
        Ok(self)
    }

    /// Whether this interval, starting no later than `other`, overlaps it
    /// or touches it with no gap.
    fn joins(&self, other: &Self, numbers: Numbers<'_>) -> Result<bool, Stop> {
        Ok(match &self.upper {
            None => true,
            Some((upper, upper_closed)) => match numbers.order(&other.lower, upper)? {
                Ordering::Less => true,
                Ordering::Equal => *upper_closed || other.lower_closed,
                Ordering::Greater => false,
            },
        })
    }

    /// Whether this interval's upper end is at least `other`'s.
    fn reaches_past(&self, other: &Self, numbers: Numbers<'_>) -> Result<bool, Stop> {
        Ok(match (&self.upper, &other.upper) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some((mine, mine_closed)), Some((theirs, theirs_closed))) => {
                match numbers.order(mine, theirs)? {
                    Ordering::Greater => true,
                    Ordering::Equal => *mine_closed || !theirs_closed,
                    Ordering::Less => false,
                }
            }
        })
    }
}

/// A set of delays `d > 0`: a finite union of disjoint intervals in
/// ascending order. It is the set of delays after which a clock-reading
/// predicate holds at a discrete state: each convex part cuts `d > 0` by
/// its constraints' bounds, and the set is the union of the parts.
#[derive(Debug, Default, Eq, PartialEq)]
pub struct DelaySet(Vec<DelaySpan>);

impl DelaySet {
    /// Every delay `d > 0`.
    ///
    /// # Errors
    ///
    /// The stop of building its lower end under the bounds of `ctx`.
    pub fn every(ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        Ok(Self(vec![DelaySpan::positive(Numbers::of(ctx))?]))
    }

    /// The disjoint intervals, in ascending order.
    pub fn intervals(&self) -> &[DelaySpan] {
        &self.0
    }

    /// Whether no delay is in the set.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn union(intervals: Vec<DelaySpan>, numbers: Numbers<'_>) -> Result<Self, Stop> {
        let mut kept = Vec::new();
        for interval in intervals {
            if !interval.is_empty(numbers)? {
                kept.push(interval);
            }
        }
        try_sort_by(&mut kept, |left, right| {
            Ok(numbers
                .order(&left.lower, &right.lower)?
                .then_with(|| right.lower_closed.cmp(&left.lower_closed)))
        })?;
        let mut merged: Vec<DelaySpan> = Vec::with_capacity(kept.len());
        for interval in kept {
            match merged.last_mut() {
                Some(last) if last.joins(&interval, numbers)? => {
                    if interval.reaches_past(last, numbers)? {
                        last.upper = interval.upper;
                    }
                }
                _ => merged.push(interval),
            }
        }
        Ok(Self(merged))
    }

    /// The set restricted to `(0, upto]`, every delay when `upto` is
    /// `None`.
    ///
    /// # Errors
    ///
    /// The stop of a bounded ordering or arithmetic under `ctx`.
    pub fn up_to(self, upto: Option<&Rational>, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        let Some(upto) = upto else {
            return Ok(self);
        };
        let numbers = Numbers::of(ctx);
        let zero = numbers.zero()?;
        let mut cut = Vec::with_capacity(self.0.len());
        for interval in self.0 {
            cut.push(interval.cut(&zero, ClockOp::LessOrEqual, upto, numbers)?);
        }
        Self::union(cut, numbers)
    }

    /// Whether the set holds every delay of `(0, upto]`, every delay
    /// `d > 0` when `upto` is `None`.
    ///
    /// # Errors
    ///
    /// The stop of a bounded ordering or copy under `ctx`.
    pub fn covers(&self, upto: Option<&Rational>, ctx: &EvalContext<'_>) -> Result<bool, Stop> {
        let numbers = Numbers::of(ctx);
        let span = DelaySpan {
            upper: match upto {
                Some(upto) => Some((numbers.copy(upto)?, true)),
                None => None,
            },
            ..DelaySpan::positive(numbers)?
        };
        if span.is_empty(numbers)? {
            return Ok(true);
        }
        match self.0.first() {
            Some(first) => Ok(first.lower.is_zero() && first.reaches_past(&span, numbers)?),
            None => Ok(false),
        }
    }
}

/// A claim predicate read at a discrete state: the reading of a predicate
/// over the discrete state, or the placed parts of one that reads a clock.
#[derive(Debug)]
pub enum TimedReading {
    /// A predicate that reads no clock, as the state-predicate route reads
    /// it: its truth is the same at every clock valuation.
    Discrete(PredicateReading),
    /// The parts of a clock-reading predicate whose data holds at the
    /// discrete state, each the conjunction of its constraints over clock
    /// places: the predicate holds at a valuation where some part's
    /// constraints all hold.
    Clocked(Vec<Vec<PlaceConstraint>>),
}

impl TimedReading {
    /// The reading at the clock valuation `clocks`.
    ///
    /// # Errors
    ///
    /// The stop of a bounded comparison under `ctx`.
    pub fn at(
        &self,
        clocks: &ClockValuation,
        ctx: &EvalContext<'_>,
    ) -> Result<PredicateReading, Stop> {
        Ok(match self {
            Self::Discrete(reading) => reading.clone(),
            Self::Clocked(parts) => {
                if super::any_part_holds(parts, clocks, ctx)? {
                    PredicateReading::True
                } else {
                    PredicateReading::False
                }
            }
        })
    }

    /// The delays `d > 0` after which the predicate holds from `clocks`,
    /// the discrete state unchanged: `None` where it has no truth value.
    ///
    /// # Errors
    ///
    /// The stop of a bounded ordering or arithmetic under `ctx`.
    pub fn holds_after(
        &self,
        clocks: &ClockValuation,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<DelaySet>, Stop> {
        let numbers = Numbers::of(ctx);
        Ok(match self {
            Self::Discrete(PredicateReading::True) => Some(DelaySet::every(ctx)?),
            Self::Discrete(PredicateReading::False) => Some(DelaySet::default()),
            Self::Discrete(PredicateReading::Undefined { .. } | PredicateReading::Refused(_)) => {
                None
            }
            Self::Clocked(parts) => {
                let mut intervals = Vec::with_capacity(parts.len());
                for part in parts {
                    let mut interval = DelaySpan::positive(numbers)?;
                    for constraint in part {
                        let Some(value) = clocks.get(constraint.place()) else {
                            return Ok(None);
                        };
                        interval =
                            interval.cut(value, constraint.op(), constraint.bound(), numbers)?;
                    }
                    intervals.push(interval);
                }
                Some(DelaySet::union(intervals, numbers)?)
            }
        })
    }

    /// The predicate's one truth value at every delay of `(0, upto]` from
    /// `clocks` (every `d > 0` when `upto` is `None`), or `None` where it
    /// takes both, or has none.
    ///
    /// # Errors
    ///
    /// The stop of a bounded ordering or arithmetic under `ctx`.
    pub fn constant_after(
        &self,
        clocks: &ClockValuation,
        upto: Option<&Rational>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<bool>, Stop> {
        let Some(holds) = self.holds_after(clocks, ctx)? else {
            return Ok(None);
        };
        let holds = holds.up_to(upto, ctx)?;
        Ok(if holds.is_empty() {
            Some(false)
        } else if holds.covers(upto, ctx)? {
            Some(true)
        } else {
            None
        })
    }
}

impl TimedSystem<'_, '_> {
    /// Each of `predicates` at the discrete state of `state`, with the
    /// claim's `over` parameter bound to its binding. A predicate that reads
    /// a clock has a part whose data does not hold dropped, and its other
    /// parts' constraints placed on the bound object's clocks; the first
    /// data predicate of its parts with no truth value is its reading.
    ///
    /// # Errors
    ///
    /// As [`ModelSystem::state_predicates`](super::super::ModelSystem::state_predicates);
    /// `runtime_invariant`/`established-invariant-broken` for a
    /// clock-reading predicate with no `over` binding, or a constraint on a
    /// clock the bound object does not hold.
    #[implements("FR-921-AC-33")]
    pub fn claim_readings(
        &self,
        state: &TimedState,
        predicates: &[(&CheckedPredicate, Option<&ObjectReference>)],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<TimedReading>, ExpansionFailure> {
        let predicates = predicates
            .iter()
            .map(|(predicate, over)| (*predicate, *over, Vec::new()))
            .collect::<Vec<_>>();
        self.claim_readings_bound(state, &predicates, ctx)
    }

    /// Read each original timed predicate with its additional declared bound
    /// arguments, including an on-each activation instance. Clock-part data
    /// and discrete predicates retain the same binding and cancellation.
    ///
    /// # Errors
    /// As [`Self::claim_readings`] and the original bound predicate reader.
    #[implements("FR-875-AC-9", "FR-875-AC-10", "FR-921-AC-33", "FR-230-AC-78")]
    pub fn claim_readings_bound(
        &self,
        state: &TimedState,
        predicates: &[(
            &CheckedPredicate,
            Option<&ObjectReference>,
            Vec<filament_exact::Value>,
        )],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<TimedReading>, ExpansionFailure> {
        let mut readings = Vec::with_capacity(predicates.len());
        for (predicate, over, arguments) in predicates {
            ctx.bounds().poll().map_err(super::super::walk::stopped)?;
            let Some(parts) = predicate.clock_parts() else {
                let reading = self
                    .system
                    .state_predicates_bound(
                        state.discrete(),
                        &[(*predicate, *over, copied_values(arguments, ctx)?)],
                        ctx,
                    )?
                    .pop()
                    .ok_or_else(|| stop(BROKEN))?;
                readings.push(TimedReading::Discrete(reading));
                continue;
            };
            let object = over.ok_or_else(|| stop(BROKEN))?;
            let mut placed = Vec::with_capacity(parts.len());
            let mut unread = None;
            for part in parts {
                let data = match part.data() {
                    None => PredicateReading::True,
                    Some(data) => self
                        .system
                        .state_predicates_bound(
                            state.discrete(),
                            &[(data, Some(object), copied_values(arguments, ctx)?)],
                            ctx,
                        )?
                        .pop()
                        .ok_or_else(|| stop(BROKEN))?,
                };
                match data {
                    PredicateReading::True => {
                        let layout = super::initial_nested::funded(ctx, |policy| {
                            self.layout(state.discrete(), policy)
                        })?;
                        placed.push(self.placed(
                            state.discrete(),
                            object,
                            part.clocks(),
                            &layout,
                            ctx,
                        )?);
                    }
                    PredicateReading::False => {}
                    other => {
                        unread = Some(other);
                        break;
                    }
                }
            }
            readings.push(match unread {
                Some(reading) => TimedReading::Discrete(reading),
                None => TimedReading::Clocked(placed),
            });
        }
        Ok(readings)
    }
}

/// A copy of each of `values` under the bounds of `ctx`.
fn copied_values(values: &[Value], ctx: &EvalContext<'_>) -> Result<Vec<Value>, ExpansionFailure> {
    let mut copies = Vec::new();
    copies.try_reserve_exact(values.len()).map_err(|_| {
        ExpansionFailure::allocation(values.len().saturating_mul(std::mem::size_of::<Value>()))
    })?;
    for value in values {
        copies.push(
            value
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?,
        );
    }
    Ok(copies)
}

#[cfg(test)]
mod tests {
    use filament_exact::Integer;
    use ix_trace_rs::trace;

    use super::*;

    /// A bound `numerator / denominator` ms.
    type Bound = (ClockOp, i64, i64);

    fn ratio(numerator: i64, denominator: i64, ctx: &EvalContext<'_>) -> Rational {
        Numbers::of(ctx)
            .ratio(&Integer::from(numerator), &Integer::from(denominator))
            .expect("a small ratio fits the test bounds")
    }

    fn ms(value: i64, ctx: &EvalContext<'_>) -> Rational {
        ratio(value, 1, ctx)
    }

    fn clocked(parts: &[&[Bound]], ctx: &EvalContext<'_>) -> TimedReading {
        TimedReading::Clocked(
            parts
                .iter()
                .map(|part| {
                    part.iter()
                        .map(|&(op, numerator, denominator)| {
                            PlaceConstraint::new(0, op, ratio(numerator, denominator, ctx))
                        })
                        .collect()
                })
                .collect(),
        )
    }

    fn valuation(value: i64, ctx: &EvalContext<'_>) -> ClockValuation {
        ClockValuation::new(vec![ms(value, ctx)], ctx.bounds(), ctx.builder())
            .expect("a one-place valuation fits the test storage")
    }

    fn interval(lower: Rational, lower_closed: bool, upper: Option<(Rational, bool)>) -> DelaySpan {
        DelaySpan {
            lower,
            lower_closed,
            upper,
        }
    }

    fn held_after(reading: &TimedReading, at: &ClockValuation, ctx: &EvalContext<'_>) -> DelaySet {
        reading
            .holds_after(at, ctx)
            .expect("ample bounds")
            .expect("a truth value")
    }

    /// FR-230 "Clock constraints and guards" over a stutter position: at
    /// `x = 1 ms`, `x >= 2 ms` holds after `[1 ms, inf)`, `x > 1 ms` after
    /// every delay, and `x <= 1/2 ms` after none.
    #[trace("TC-709")]
    #[test]
    fn a_clock_constraint_holds_after_the_delays_its_bound_cuts() {
        crate::simulation::test_route::with_ctx(|ctx| {
            let ctx = &*ctx;
            let at = valuation(1, ctx);
            let cases = [
                (
                    clocked(&[&[(ClockOp::GreaterOrEqual, 2, 1)]], ctx),
                    vec![interval(ms(1, ctx), true, None)],
                ),
                (
                    clocked(&[&[(ClockOp::Greater, 1, 1)]], ctx),
                    vec![interval(ms(0, ctx), false, None)],
                ),
                (clocked(&[&[(ClockOp::LessOrEqual, 1, 2)]], ctx), Vec::new()),
                (
                    clocked(&[&[(ClockOp::Equal, 3, 1)]], ctx),
                    vec![interval(ms(2, ctx), true, Some((ms(2, ctx), true)))],
                ),
                (
                    clocked(&[&[(ClockOp::Greater, 1, 1), (ClockOp::Less, 3, 1)]], ctx),
                    vec![interval(ms(0, ctx), false, Some((ms(2, ctx), false)))],
                ),
            ];
            for (reading, expected) in cases {
                assert_eq!(
                    held_after(&reading, &at, ctx).intervals(),
                    expected.as_slice(),
                    "{reading:?}"
                );
            }
        });
    }

    /// Two parts that touch are one interval; two that do not stay two.
    #[trace("TC-709")]
    #[test]
    fn the_parts_of_a_clock_predicate_are_one_union() {
        crate::simulation::test_route::with_ctx(|ctx| {
            let ctx = &*ctx;
            let at = valuation(0, ctx);
            let touching = clocked(
                &[
                    &[(ClockOp::LessOrEqual, 1, 1)],
                    &[(ClockOp::Greater, 1, 1), (ClockOp::Less, 2, 1)],
                ],
                ctx,
            );
            assert_eq!(
                held_after(&touching, &at, ctx).intervals(),
                [interval(ms(0, ctx), false, Some((ms(2, ctx), false)))]
            );
            let apart = clocked(
                &[&[(ClockOp::Less, 1, 1)], &[(ClockOp::Greater, 1, 1)]],
                ctx,
            );
            assert_eq!(
                held_after(&apart, &at, ctx).intervals(),
                [
                    interval(ms(0, ctx), false, Some((ms(1, ctx), false))),
                    interval(ms(1, ctx), false, None)
                ]
            );
        });
    }

    /// Wake's idle tail starts at `x = 1 ms` and the window `[0, 4 ms]` holds
    /// its delays `(0, 3 ms]`: `x > 1 ms` is true on all of them, `x >= 2 ms`
    /// only from 1 ms, and `x <= 1/2 ms` on none. The open end at 0 keeps the
    /// tail's first position out: `x > 1 ms` is false there and true after.
    #[trace("TC-709")]
    #[test]
    fn a_clock_predicate_is_constant_on_a_tail_only_where_no_bound_cuts_it() {
        crate::simulation::test_route::with_ctx(|ctx| {
            let ctx = &*ctx;
            let at = valuation(1, ctx);
            let upto = ms(3, ctx);
            let constant = |bound: Bound| {
                clocked(&[&[bound]], ctx)
                    .constant_after(&at, Some(&upto), ctx)
                    .expect("ample bounds")
            };
            assert_eq!(constant((ClockOp::Greater, 1, 1)), Some(true));
            assert_eq!(constant((ClockOp::GreaterOrEqual, 2, 1)), None);
            assert_eq!(constant((ClockOp::LessOrEqual, 1, 2)), Some(false));
            assert_eq!(constant((ClockOp::GreaterOrEqual, 5, 1)), Some(false));
            assert!(matches!(
                clocked(&[&[(ClockOp::Greater, 1, 1)]], ctx).at(&at, ctx),
                Ok(PredicateReading::False)
            ));
        });
    }

    /// A predicate over the discrete state holds after every delay or none.
    #[trace("TC-709")]
    #[test]
    fn a_discrete_reading_is_constant_at_every_delay() {
        crate::simulation::test_route::with_ctx(|ctx| {
            let ctx = &*ctx;
            let at = valuation(1, ctx);
            assert_eq!(
                TimedReading::Discrete(PredicateReading::True).holds_after(&at, ctx),
                Ok(Some(DelaySet::every(ctx).expect("ample bounds")))
            );
            assert_eq!(
                TimedReading::Discrete(PredicateReading::False).constant_after(&at, None, ctx),
                Ok(Some(false))
            );
        });
    }
}
