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

use filament_checked::model::probabilistic::{CheckedPredicate};
use filament_checked::model::task::ClockOp;
use filament_exact::{Integer, ObjectReference, Rational};

use ix_trace_rs::implements;

use super::super::state_predicate::PredicateReading;
use super::super::walk::stop;
use super::super::BROKEN;
use super::{ClockValuation, PlaceConstraint, TimedState, TimedSystem};
use crate::simulation::expansion::ExpansionStop;

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

/// One interval of delays `d > 0`: its lower end, whether it holds that
/// end, and its upper end with whether it holds it, `None` when unbounded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DelaySpan {
    lower: Rational,
    lower_closed: bool,
    upper: Option<(Rational, bool)>,
}

impl DelaySpan {
    /// Every delay `d > 0`.
    fn positive() -> Self {
        Self {
            lower: zero(),
            lower_closed: false,
            upper: None,
        }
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

    fn is_empty(&self) -> bool {
        match &self.upper {
            None => false,
            Some((upper, upper_closed)) => match self.lower.cmp(upper) {
                std::cmp::Ordering::Less => false,
                std::cmp::Ordering::Equal => !(self.lower_closed && *upper_closed),
                std::cmp::Ordering::Greater => true,
            },
        }
    }

    /// The interval cut by `value + d op bound`.
    fn cut(mut self, value: &Rational, op: ClockOp, bound: &Rational) -> Self {
        let edge = bound.sub(value);
        let raise = |interval: &mut Self, closed: bool| {
            let higher = match interval.lower.cmp(&edge) {
                std::cmp::Ordering::Less => true,
                std::cmp::Ordering::Equal => interval.lower_closed && !closed,
                std::cmp::Ordering::Greater => false,
            };
            if higher {
                interval.lower = edge.clone();
                interval.lower_closed = closed;
            }
        };
        let lower = |interval: &mut Self, closed: bool| {
            let lower = match &interval.upper {
                None => true,
                Some((upper, upper_closed)) => match edge.cmp(upper) {
                    std::cmp::Ordering::Less => true,
                    std::cmp::Ordering::Equal => *upper_closed && !closed,
                    std::cmp::Ordering::Greater => false,
                },
            };
            if lower {
                interval.upper = Some((edge.clone(), closed));
            }
        };
        match op {
            ClockOp::GreaterOrEqual => raise(&mut self, true),
            ClockOp::Greater => raise(&mut self, false),
            ClockOp::LessOrEqual => lower(&mut self, true),
            ClockOp::Less => lower(&mut self, false),
            ClockOp::Equal => {
                raise(&mut self, true);
                lower(&mut self, true);
            }
        }
        self
    }

    /// Whether this interval, starting no later than `other`, overlaps it
    /// or touches it with no gap.
    fn joins(&self, other: &Self) -> bool {
        match &self.upper {
            None => true,
            Some((upper, upper_closed)) => match other.lower.cmp(upper) {
                std::cmp::Ordering::Less => true,
                std::cmp::Ordering::Equal => *upper_closed || other.lower_closed,
                std::cmp::Ordering::Greater => false,
            },
        }
    }

    /// Whether this interval's upper end is at least `other`'s.
    fn reaches_past(&self, other: &Self) -> bool {
        match (&self.upper, &other.upper) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some((mine, mine_closed)), Some((theirs, theirs_closed))) => match mine.cmp(theirs) {
                std::cmp::Ordering::Greater => true,
                std::cmp::Ordering::Equal => *mine_closed || !theirs_closed,
                std::cmp::Ordering::Less => false,
            },
        }
    }
}

/// A set of delays `d > 0`: a finite union of disjoint intervals in
/// ascending order. It is the set of delays after which a clock-reading
/// predicate holds at a discrete state: each convex part cuts `d > 0` by
/// its constraints' bounds, and the set is the union of the parts.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DelaySet(Vec<DelaySpan>);

impl DelaySet {
    /// Every delay `d > 0`.
    pub fn every() -> Self {
        Self(vec![DelaySpan::positive()])
    }

    /// The disjoint intervals, in ascending order.
    pub fn intervals(&self) -> &[DelaySpan] {
        &self.0
    }

    /// Whether no delay is in the set.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn union(intervals: Vec<DelaySpan>) -> Self {
        let mut intervals: Vec<DelaySpan> = intervals
            .into_iter()
            .filter(|interval| !interval.is_empty())
            .collect();
        intervals.sort_by(|left, right| {
            left.lower
                .cmp(&right.lower)
                .then_with(|| right.lower_closed.cmp(&left.lower_closed))
        });
        let mut merged: Vec<DelaySpan> = Vec::with_capacity(intervals.len());
        for interval in intervals {
            match merged.last_mut() {
                Some(last) if last.joins(&interval) => {
                    if interval.reaches_past(last) {
                        last.upper = interval.upper;
                    }
                }
                _ => merged.push(interval),
            }
        }
        Self(merged)
    }

    /// The set restricted to `(0, upto]`, every delay when `upto` is
    /// `None`.
    #[must_use]
    pub fn up_to(&self, upto: Option<&Rational>) -> Self {
        let Some(upto) = upto else {
            return self.clone();
        };
        Self::union(
            self.0
                .iter()
                .cloned()
                .map(|interval| interval.cut(&zero(), ClockOp::LessOrEqual, upto))
                .collect(),
        )
    }

    /// Whether the set holds every delay of `(0, upto]`, every delay
    /// `d > 0` when `upto` is `None`.
    pub fn covers(&self, upto: Option<&Rational>) -> bool {
        let span = DelaySpan {
            upper: upto.map(|upto| (upto.clone(), true)),
            ..DelaySpan::positive()
        };
        if span.is_empty() {
            return true;
        }
        self.0
            .first()
            .is_some_and(|first| first.lower.is_zero() && first.reaches_past(&span))
    }
}

/// A claim predicate read at a discrete state: the reading of a predicate
/// over the discrete state, or the placed parts of one that reads a clock.
#[derive(Clone, Debug)]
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
    pub fn at(&self, clocks: &ClockValuation) -> PredicateReading {
        match self {
            Self::Discrete(reading) => reading.clone(),
            Self::Clocked(parts) => {
                if parts
                    .iter()
                    .any(|part| part.iter().all(|constraint| constraint.holds(clocks)))
                {
                    PredicateReading::True
                } else {
                    PredicateReading::False
                }
            }
        }
    }

    /// The delays `d > 0` after which the predicate holds from `clocks`,
    /// the discrete state unchanged: `None` where it has no truth value.
    pub fn holds_after(&self, clocks: &ClockValuation) -> Option<DelaySet> {
        match self {
            Self::Discrete(PredicateReading::True) => Some(DelaySet::every()),
            Self::Discrete(PredicateReading::False) => Some(DelaySet::default()),
            Self::Discrete(PredicateReading::Undefined { .. } | PredicateReading::Refused(_)) => {
                None
            }
            Self::Clocked(parts) => {
                let mut intervals = Vec::with_capacity(parts.len());
                for part in parts {
                    let mut interval = DelaySpan::positive();
                    for constraint in part {
                        let value = clocks.get(constraint.place())?;
                        interval = interval.cut(value, constraint.op(), constraint.bound());
                    }
                    intervals.push(interval);
                }
                Some(DelaySet::union(intervals))
            }
        }
    }

    /// The predicate's one truth value at every delay of `(0, upto]` from
    /// `clocks` (every `d > 0` when `upto` is `None`), or `None` where it
    /// takes both, or has none.
    pub fn constant_after(&self, clocks: &ClockValuation, upto: Option<&Rational>) -> Option<bool> {
        let holds = self.holds_after(clocks)?.up_to(upto);
        if holds.is_empty() {
            Some(false)
        } else if holds.covers(upto) {
            Some(true)
        } else {
            None
        }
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
    ) -> Result<Vec<TimedReading>, ExpansionStop> {
        let predicates = predicates
            .iter()
            .map(|(predicate, over)| (*predicate, *over, Vec::new()))
            .collect::<Vec<_>>();
        self.claim_readings_bound_with_cancel(state, &predicates, &filament_exact::Cancel::new())
    }

    /// Read each original timed predicate with its additional declared bound
    /// arguments, including an on-each activation instance. Clock-part data
    /// and discrete predicates retain the same binding and cancellation.
    ///
    /// # Errors
    /// As [`Self::claim_readings`] and the original bound predicate reader.
    #[implements("FR-875-AC-9", "FR-875-AC-10", "FR-921-AC-33")]
    pub fn claim_readings_bound_with_cancel(
        &self,
        state: &TimedState,
        predicates: &[(
            &CheckedPredicate,
            Option<&ObjectReference>,
            Vec<filament_exact::Value>,
        )],
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<TimedReading>, ExpansionStop> {
        let mut readings = Vec::with_capacity(predicates.len());
        for (predicate, over, arguments) in predicates {
            cancel.poll();
            if cancel.tripped().is_some() {
                return Err(super::super::walk::exhausted(
                    crate::simulation::ExpansionLimit::EvaluationMeter(
                        filament_exact::LimitKind::WorkUnits,
                    ),
                ));
            }
            let Some(parts) = predicate.clock_parts() else {
                let reading = self
                    .system
                    .state_predicates_bound_with_cancel(
                        state.discrete(),
                        &[(*predicate, *over, arguments.clone())],
                        cancel,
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
                        .state_predicates_bound_with_cancel(
                            state.discrete(),
                            &[(data, Some(object), arguments.clone())],
                            cancel,
                        )?
                        .pop()
                        .ok_or_else(|| stop(BROKEN))?,
                };
                match data {
                    PredicateReading::True => {
                        // 4f: `ClaimClockPart::clocks()` yields (constraint, site) pairs once the
                        // probabilistic records move; `placed` takes constraints only.
                        placed.push(
                            self.placed(
                                state.discrete(),
                                object,
                                &part
                                    .clocks()
                                    .iter()
                                    .map(|(c, _)| c.clone())
                                    .collect::<Vec<_>>(),
                            )?,
                        );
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

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    fn ms(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    fn half() -> Rational {
        Rational::new(Integer::from(1_i64), Integer::from(2_i64)).expect("nonzero")
    }

    fn clocked(parts: &[&[(ClockOp, Rational)]]) -> TimedReading {
        TimedReading::Clocked(
            parts
                .iter()
                .map(|part| {
                    part.iter()
                        .map(|(op, bound)| PlaceConstraint::new(0, *op, bound.clone()))
                        .collect()
                })
                .collect(),
        )
    }

    fn interval(lower: Rational, lower_closed: bool, upper: Option<(Rational, bool)>) -> DelaySpan {
        DelaySpan {
            lower,
            lower_closed,
            upper,
        }
    }

    /// FR-230 "Clock constraints and guards" over a stutter position: at
    /// `x = 1 ms`, `x >= 2 ms` holds after `[1 ms, inf)`, `x > 1 ms` after
    /// every delay, and `x <= 1/2 ms` after none.
    #[trace("TC-709")]
    #[test]
    fn a_clock_constraint_holds_after_the_delays_its_bound_cuts() {
        let at = ClockValuation::new(vec![ms(1)]);
        let cases = [
            (
                clocked(&[&[(ClockOp::GreaterOrEqual, ms(2))]]),
                vec![interval(ms(1), true, None)],
            ),
            (
                clocked(&[&[(ClockOp::Greater, ms(1))]]),
                vec![interval(ms(0), false, None)],
            ),
            (clocked(&[&[(ClockOp::LessOrEqual, half())]]), Vec::new()),
            (
                clocked(&[&[(ClockOp::Equal, ms(3))]]),
                vec![interval(ms(2), true, Some((ms(2), true)))],
            ),
            (
                clocked(&[&[(ClockOp::Greater, ms(1)), (ClockOp::Less, ms(3))]]),
                vec![interval(ms(0), false, Some((ms(2), false)))],
            ),
        ];
        for (reading, expected) in cases {
            assert_eq!(
                reading.holds_after(&at).expect("a truth value").intervals(),
                expected.as_slice(),
                "{reading:?}"
            );
        }
    }

    /// Two parts that touch are one interval; two that do not stay two.
    #[trace("TC-709")]
    #[test]
    fn the_parts_of_a_clock_predicate_are_one_union() {
        let at = ClockValuation::new(vec![ms(0)]);
        let touching = clocked(&[
            &[(ClockOp::LessOrEqual, ms(1))],
            &[(ClockOp::Greater, ms(1)), (ClockOp::Less, ms(2))],
        ]);
        assert_eq!(
            touching
                .holds_after(&at)
                .expect("a truth value")
                .intervals(),
            [interval(ms(0), false, Some((ms(2), false)))]
        );
        let apart = clocked(&[&[(ClockOp::Less, ms(1))], &[(ClockOp::Greater, ms(1))]]);
        assert_eq!(
            apart.holds_after(&at).expect("a truth value").intervals(),
            [
                interval(ms(0), false, Some((ms(1), false))),
                interval(ms(1), false, None)
            ]
        );
    }

    /// Wake's idle tail starts at `x = 1 ms` and the window `[0, 4 ms]` holds
    /// its delays `(0, 3 ms]`: `x > 1 ms` is true on all of them, `x >= 2 ms`
    /// only from 1 ms, and `x <= 1/2 ms` on none. The open end at 0 keeps the
    /// tail's first position out: `x > 1 ms` is false there and true after.
    #[trace("TC-709")]
    #[test]
    fn a_clock_predicate_is_constant_on_a_tail_only_where_no_bound_cuts_it() {
        let at = ClockValuation::new(vec![ms(1)]);
        let upto = ms(3);
        assert_eq!(
            clocked(&[&[(ClockOp::Greater, ms(1))]]).constant_after(&at, Some(&upto)),
            Some(true)
        );
        assert_eq!(
            clocked(&[&[(ClockOp::GreaterOrEqual, ms(2))]]).constant_after(&at, Some(&upto)),
            None
        );
        assert_eq!(
            clocked(&[&[(ClockOp::LessOrEqual, half())]]).constant_after(&at, Some(&upto)),
            Some(false)
        );
        assert_eq!(
            clocked(&[&[(ClockOp::GreaterOrEqual, ms(5))]]).constant_after(&at, Some(&upto)),
            Some(false)
        );
        assert!(matches!(
            clocked(&[&[(ClockOp::Greater, ms(1))]]).at(&at),
            PredicateReading::False
        ));
    }

    /// A predicate over the discrete state holds after every delay or none.
    #[trace("TC-709")]
    #[test]
    fn a_discrete_reading_is_constant_at_every_delay() {
        let at = ClockValuation::new(vec![ms(1)]);
        assert_eq!(
            TimedReading::Discrete(PredicateReading::True).holds_after(&at),
            Some(DelaySet::every())
        );
        assert_eq!(
            TimedReading::Discrete(PredicateReading::False).constant_after(&at, None),
            Some(false)
        );
    }
}
