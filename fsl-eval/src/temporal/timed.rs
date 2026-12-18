// SPDX-License-Identifier: AGPL-3.0-or-later
//! The layer-5 reference evaluator of a clause under the timed profile
//! `filament.temporal.timed/v1` (FSL FR-234 "Pointwise meaning"; FSpec FR-416;
//! ADR-026 DF-3, DF-7).
//!
//! A formula is read at positions. Each position carries an exact rational
//! time stamp, non-negative and non-decreasing; positions with equal stamps
//! keep their step order. `eventually_I p` holds at `i` when some `j >= i`
//! has `τ_j − τ_i` in `I` and `p` at `j`; `p until_I q` when some such `j`
//! has `q` and every `k` with `i <= k < j` has `p`; `once`, `historically`,
//! `since` and `triggered` read `τ_i − τ_j` over `j <= i`; `always` and
//! `release` are the duals. An operator with no interval reads `[0, ∞)`.
//! Membership of a difference in an interval is decided in exact arithmetic
//! with each end's openness ([`TimedInterval::contains`]).
//!
//! The trace is a finite prefix of a time-divergent behaviour whose
//! continuation is unknown (FR-231 "Inputs"): a position past the prefix
//! has a stamp no less than the last one and an unknown letter, so values
//! are Kleene's three. A future operator whose interval still reaches past
//! the last stamp is `Unknown` unless the prefix decides it; past operators
//! read only represented positions, and no position precedes 0.
//!
//! A timed lasso (FR-231 "Evaluation", ADR-026 CT-2, CT-3) repeats its loop
//! forever: the position `k` past the represented trace is the loop position
//! it wraps to, with its stamp grown by the loop's total delay `D` once per
//! repetition. The evaluator unrolls the loop enough times that every node's
//! value is the same on every later repetition, then reads a future scan
//! that runs off the unrolled trace through the last repetition, shifting
//! stamps by `D`; a scan over an unbounded window stops once it has covered
//! one full period past the window's lower end. Every value of a lasso is
//! two-valued except an undefined atom's.
//!
//! Work: one unit for each atom read at a position, one for each (node,
//! position) value and one for each window position a scan reads.

use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, CheckedInterval, CheckedTemporalClause, FormulaNode,
    TemporalProfile, UnaryTemporal,
};
use filament_exact::{Charge, ChargePoint, Incomplete, Integer, Meter, NonZeroInteger, Rational};
use filament_semantic_value::bound::TimedInterval;
use ix_trace_rs::implements;

use super::letters::{AtomReading, LetterStop, TemporalLetters, UndefinedCause};
use super::outcome::{
    InsufficientDataEvaluation, TemporalOutcome, TemporalRefusal, UndefinedEvaluation,
};
use super::plan::fault;
use super::position::{PositionRefusal, TemporalPosition};

mod plan_funding;

/// The named point every unit of work charges, as the step evaluator does:
/// `temporal.visit`.
pub(super) const VISIT: ChargePoint = ChargePoint::TemporalVisit;

/// A finite timed trace (FR-231 "Inputs"): the time stamp of each position,
/// in the clause binding's unit, non-negative and non-decreasing. It is a
/// prefix of a time-divergent behaviour whose continuation is unknown.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedTrace {
    pub(super) stamps: Vec<Rational>,
    /// The latest time through which a finite recording is complete.
    pub(super) through: Option<Rational>,
    /// The loop a timed lasso repeats forever; none for a finite prefix.
    pub(super) looping: Option<TimedLoop>,
    /// The stamp at which a time-lock stops time (FR-416), and whether the
    /// run reaches it: a strict bound is approached, never reached. Only a
    /// measure that completes a window reads it ([`Self::locked_at`]).
    pub(super) locked: Option<(Rational, bool)>,
}

/// The loop of a timed lasso (ADR-026 CT-2): the position its end re-enters
/// and its total delay.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct TimedLoop {
    pub(super) start: usize,
    pub(super) delay: Rational,
}

impl TimedTrace {
    /// The trace whose position `i` has the stamp `stamps[i]`, refusing an
    /// empty trace, a negative stamp and a stamp below its predecessor.
    #[implements("FR-1012-AC-19")]
    pub fn new(stamps: Vec<Rational>) -> Result<Self, TemporalRefusal> {
        match Self::new_with_operations(stamps, |left, right| {
            Ok::<_, std::convert::Infallible>(left.cmp(right))
        }) {
            Ok(result) => result,
            Err(impossible) => match impossible {},
        }
    }

    /// Validate original stamps through the caller's native funding callback.
    /// Ready stamp storage is moved, not copied or charged a second time.
    ///
    /// # Errors
    /// Original native funding failure is separate from trace-shape refusal.
    #[implements("FR-1012-AC-19")]
    pub(crate) fn new_with_funding<E>(
        stamps: Vec<Rational>,
        before: &mut impl FnMut(filament_exact::ValueFundingRequest) -> Result<(), E>,
    ) -> Result<Result<Self, TemporalRefusal>, filament_exact::ValueFundingError<E>> {
        Self::new_with_operations(stamps, |left, right| {
            left.compare_with_funding(right, before)
        })
    }

    #[implements("FR-1012-AC-19")]
    fn new_with_operations<E>(
        stamps: Vec<Rational>,
        compare: impl FnMut(&Rational, &Rational) -> Result<std::cmp::Ordering, E>,
    ) -> Result<Result<Self, TemporalRefusal>, E> {
        if let Some(refusal) = validate_stamps_with(&stamps, compare)? {
            return Ok(Err(refusal));
        }
        Ok(Ok(Self {
            stamps,
            through: None,
            looping: None,
            locked: None,
        }))
    }

    /// The finite trace that ends in a time-lock at `stamp` (FR-416): time
    /// stops there, so no position is stamped after it. `reached` is false
    /// where the admissible delay is bounded strictly and the bound is only
    /// approached. A window that closes after the lock reads as the lock
    /// leaves it (FR-407 "Time windows"), not as an unfinished recording.
    ///
    /// # Errors
    ///
    /// [`TemporalRefusal::LockBeforeLastStamp`] where `stamp` precedes the
    /// last position, and [`TemporalRefusal::LockedLasso`] for a
    /// lasso, whose time diverges.
    pub fn locked_at(mut self, stamp: Rational, reached: bool) -> Result<Self, TemporalRefusal> {
        if self.looping.is_some() {
            return Err(TemporalRefusal::LockedLasso);
        }
        if self.stamps.last().is_some_and(|last| &stamp < last) {
            return Err(TemporalRefusal::LockBeforeLastStamp);
        }
        self.locked = Some((stamp, reached));
        Ok(self)
    }

    /// The finite trace whose recording is complete through `through`.
    pub fn through(stamps: Vec<Rational>, through: Rational) -> Result<Self, TemporalRefusal> {
        let mut trace = Self::new(stamps)?;
        if trace.stamps.last().is_some_and(|last| &through < last) {
            return Err(TemporalRefusal::ThroughBeforeLastStamp);
        }
        trace.through = Some(through);
        Ok(trace)
    }

    /// The timed lasso whose represented positions have `stamps` and whose
    /// end re-enters position `loop_start` after the loop's total delay
    /// `loop_delay` (ADR-026 CT-2): the position after the last is
    /// `loop_start` again, stamped `stamps[loop_start] + loop_delay`. Refuses
    /// what [`Self::new`] refuses, a `loop_start` that is not a represented
    /// position, a non-positive delay (the behaviour would not be
    /// time-divergent), and a delay that puts the re-entered position before
    /// the last represented one.
    #[implements("FR-1012-AC-19")]
    pub fn lasso(
        stamps: Vec<Rational>,
        loop_start: u64,
        loop_delay: Rational,
    ) -> Result<Self, TemporalRefusal> {
        let trace = Self::new(stamps)?;
        match Self::lasso_with_operations(
            trace,
            loop_start,
            loop_delay,
            |left, right| Ok::<_, std::convert::Infallible>(left.cmp(right)),
            |left, right| Ok::<_, std::convert::Infallible>(left.add(right)),
        ) {
            Ok(result) => result,
            Err(impossible) => match impossible {},
        }
    }

    /// The same original timed lasso with funded numeric validation.
    ///
    /// # Errors
    /// Original funding failure remains separate from the original refusal.
    #[implements("FR-1012-AC-19")]
    pub(crate) fn lasso_with_funding<E>(
        stamps: Vec<Rational>,
        loop_start: u64,
        loop_delay: Rational,
        before: &mut impl FnMut(filament_exact::ValueFundingRequest) -> Result<(), E>,
    ) -> Result<Result<Self, TemporalRefusal>, filament_exact::ValueFundingError<E>> {
        let trace = match Self::new_with_funding(stamps, before)? {
            Ok(trace) => trace,
            Err(refusal) => return Ok(Err(refusal)),
        };
        let original = std::cell::RefCell::new(before);
        Self::lasso_with_operations(
            trace,
            loop_start,
            loop_delay,
            |left, right| left.compare_with_funding(right, &mut **original.borrow_mut()),
            |left, right| left.add_with_funding(right, &mut **original.borrow_mut()),
        )
    }

    #[implements("FR-1012-AC-19")]
    fn lasso_with_operations<E>(
        trace: Self,
        loop_start: u64,
        loop_delay: Rational,
        mut compare: impl FnMut(&Rational, &Rational) -> Result<std::cmp::Ordering, E>,
        mut add: impl FnMut(&Rational, &Rational) -> Result<Rational, E>,
    ) -> Result<Result<Self, TemporalRefusal>, E> {
        let Some(start) = usize::try_from(loop_start)
            .ok()
            .filter(|start| *start < trace.stamps.len())
        else {
            return Ok(Err(TemporalRefusal::EmptyLoop));
        };
        if !compare(&loop_delay, &Rational::from_integer(Integer::zero()))?.is_gt() {
            return Ok(Err(TemporalRefusal::NonPositiveLoopDelay));
        }
        let reentry = add(&trace.stamps[start], &loop_delay)?;
        if let Some(last) = trace.stamps.last() {
            if compare(&reentry, last)?.is_lt() {
                return Ok(Err(TemporalRefusal::LoopReentersBeforeLastStamp));
            }
        }
        Ok(Ok(Self {
            looping: Some(TimedLoop {
                start,
                delay: loop_delay,
            }),
            through: None,
            ..trace
        }))
    }

    /// The time stamp of each represented position, in position order.
    pub fn stamps(&self) -> &[Rational] {
        &self.stamps
    }

    /// Whether this is a timed lasso.
    pub fn is_lasso(&self) -> bool {
        self.looping.is_some()
    }
}

/// Kleene's three values, ordered `False < Unknown < True`.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Tri {
    False,
    Unknown,
    True,
}

impl Tri {
    fn of(value: bool) -> Self {
        if value {
            Self::True
        } else {
            Self::False
        }
    }

    fn negate(self) -> Self {
        match self {
            Self::False => Self::True,
            Self::Unknown => Self::Unknown,
            Self::True => Self::False,
        }
    }

    fn flip(self, dual: bool) -> Self {
        if dual {
            self.negate()
        } else {
            self
        }
    }
}

/// Why evaluation stopped before a value.
pub(super) enum Stop {
    Incomplete(Incomplete),
    FamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    Refused(TemporalRefusal),
}

impl From<Incomplete> for Stop {
    fn from(incomplete: Incomplete) -> Self {
        Self::Incomplete(incomplete)
    }
}

impl From<LetterStop> for Stop {
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn from(stop: LetterStop) -> Self {
        match stop {
            LetterStop::PopulationRefused { at, refusal } => {
                Self::Refused(TemporalRefusal::PopulationRefused { at, refusal })
            }
            LetterStop::NativeConstruction(outcome) => {
                Self::Refused(TemporalRefusal::NativeConstruction(outcome))
            }
            LetterStop::Encoding(error) => Self::Refused(TemporalRefusal::Encoding(error)),
            LetterStop::Incomplete(incomplete) => Self::Incomplete(incomplete),
            LetterStop::FamilyIncomplete(cause) => Self::FamilyIncomplete(cause),
            LetterStop::Window(refusal) => Self::Refused(TemporalRefusal::Window(refusal)),
            LetterStop::Fault(internal) => Self::Refused(TemporalRefusal::Fault(internal)),
            // A timed clause is read by letters that keep a refused
            // condition as a fault.
            LetterStop::Refused => Self::Refused(TemporalRefusal::Fault(fault(
                "timed-atom-condition-refused",
            ))),
            // A timed clause's atoms are `holds` conditions, which hold no
            // window aggregate.
            LetterStop::WindowLimit(_) => {
                Self::Refused(TemporalRefusal::Fault(fault("timed-atom-holds-no-window")))
            }
        }
    }
}

fn broken(invariant: &'static str) -> Stop {
    Stop::Refused(TemporalRefusal::Fault(fault(invariant)))
}

/// The interval an operator reads: its timed interval, or `[0, ∞)` for an
/// unbounded operator.
#[derive(Clone, Copy)]
struct Window<'a>(Option<&'a TimedInterval>);

impl<'a> Window<'a> {
    fn of(interval: Option<&'a CheckedInterval>) -> Result<Self, Stop> {
        match interval {
            None => Ok(Self(None)),
            Some(CheckedInterval::Timed(interval)) => Ok(Self(Some(interval))),
            Some(CheckedInterval::Steps(_)) => Err(broken("timed-clause-holds-timed-intervals")),
        }
    }

    /// Whether the difference `offset >= 0` lies in the window.
    fn contains(self, offset: &Rational) -> bool {
        self.0.is_none_or(|interval| interval.contains(offset))
    }

    /// Whether some difference of the window is at least `offset`.
    fn reaches(self, offset: &Rational) -> bool {
        self.0.is_none_or(|interval| interval.reaches(offset))
    }

    /// Whether `through` closes every possible position in this window.
    fn complete_by(self, offset: &Rational) -> bool {
        self.0
            .and_then(TimedInterval::upper)
            .is_some_and(|upper| upper <= offset)
    }
}

/// The repetition of a timed lasso's last unrolled loop copy (FR-231
/// "Evaluation"): a position past the unrolled trace is its image in that
/// copy, `loop_len` positions long, its stamp grown by `delay` per
/// repetition.
#[derive(Clone, Copy)]
struct Tail<'a> {
    loop_len: usize,
    delay: &'a Rational,
}

/// The reference evaluator over one trace.
struct Evaluator<'a> {
    stamps: &'a [Rational],
    /// The lasso's repetition past the last stamp; none for a finite prefix.
    tail: Option<Tail<'a>>,
    /// The finite recording's completeness boundary; none for an open prefix.
    trace_through: Option<&'a Rational>,
    meter: &'a mut Meter,
    fund_plan_word: bool,
    /// The value of each formula node at each position, once computed.
    values: Vec<Vec<Tri>>,
}

impl Evaluator<'_> {
    fn charge(&mut self) -> Result<(), Stop> {
        self.meter.charge(Charge::new(VISIT))?;
        Ok(())
    }

    fn value(&self, node: usize, position: usize) -> Result<Tri, Stop> {
        self.values
            .get(node)
            .and_then(|values| values.get(position))
            .copied()
            .ok_or_else(|| broken("operand-valued-first"))
    }

    fn stamp(&self, position: usize) -> Result<&Rational, Stop> {
        self.stamps
            .get(position)
            .ok_or_else(|| broken("position-has-a-stamp"))
    }

    fn origin_stamp(&mut self, position: usize) -> Result<Rational, Stop> {
        let stamp = self
            .stamps
            .get(position)
            .ok_or_else(|| broken("position-has-a-stamp"))?;
        if self.fund_plan_word {
            plan_funding::copy_stamp(stamp, self.meter)
        } else {
            Ok(stamp.clone())
        }
    }

    fn difference(
        &mut self,
        position: usize,
        origin: &Rational,
        future: bool,
    ) -> Result<Rational, Stop> {
        let stamp = self
            .stamps
            .get(position)
            .ok_or_else(|| broken("position-has-a-stamp"))?;
        let (left, right) = if future {
            (stamp, origin)
        } else {
            (origin, stamp)
        };
        self.subtract(left, right)
    }

    fn subtract(&mut self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        if self.fund_plan_word {
            plan_funding::number(self.meter, |mut fund| {
                left.sub_with_funding(right, &mut fund)
            })
        } else {
            Ok(left.sub(right))
        }
    }

    fn reaches(&mut self, window: Window<'_>, offset: &Rational) -> Result<bool, Stop> {
        if !self.fund_plan_word {
            return Ok(window.reaches(offset));
        }
        let Some((limit, closed)) = window
            .0
            .and_then(|w| w.upper().map(|upper| (upper, w.upper_closed())))
        else {
            return Ok(true);
        };
        let order = plan_funding::number(self.meter, |mut fund| {
            offset.compare_with_funding(limit, &mut fund)
        })?;
        Ok(order.is_lt() || (closed && order.is_eq()))
    }

    fn within_lower(&mut self, window: Window<'_>, offset: &Rational) -> Result<bool, Stop> {
        if !self.fund_plan_word {
            return Ok(window.contains(offset));
        }
        let Some(interval) = window.0 else {
            return Ok(true);
        };
        let order = plan_funding::number(self.meter, |mut fund| {
            offset.compare_with_funding(interval.lower(), &mut fund)
        })?;
        Ok(order.is_gt() || (interval.lower_closed() && order.is_eq()))
    }

    /// Whether the finite recording reaches the upper edge of `window`.
    /// Tick-plan evaluation funds this rational comparison on its original
    /// meter; ordinary finite-prefix evaluation keeps its existing path.
    #[implements("FR-1012-AC-23")]
    fn complete_by(&mut self, window: Window<'_>, offset: &Rational) -> Result<bool, Stop> {
        if !self.fund_plan_word {
            return Ok(window.complete_by(offset));
        }
        let Some(upper) = window.0.and_then(TimedInterval::upper) else {
            return Ok(false);
        };
        let order = plan_funding::number(self.meter, |mut fund| {
            upper.compare_with_funding(offset, &mut fund)
        })?;
        Ok(!order.is_gt())
    }

    /// `eventually`/`until` at `i` (`always`/`release` when `dual`): the
    /// witness `witness`, guarded by `guard` over the positions before it.
    fn future(
        &mut self,
        i: usize,
        window: Window<'_>,
        guard: Option<usize>,
        witness: usize,
        dual: bool,
    ) -> Result<Tri, Stop> {
        let here = self.origin_stamp(i)?;
        let mut acc = Tri::False;
        let mut held = Tri::True;
        for j in i..self.stamps.len() {
            self.charge()?;
            let offset = self.difference(j, &here, true)?;
            if !self.reaches(window, &offset)? {
                // Every later position, represented or not, lies past the
                // window.
                return Ok(acc.flip(dual));
            }
            if self.within_lower(window, &offset)? {
                let found = self.value(witness, j)?.flip(dual);
                acc = acc.max(found.min(held));
            }
            if let Some(guard) = guard {
                held = held.min(self.value(guard, j)?.flip(dual));
            }
            if acc == Tri::True || held == Tri::False {
                return Ok(acc.flip(dual));
            }
        }
        if let Some(tail) = self.tail {
            return self.future_past_the_trace(tail, here, window, guard, witness, dual, acc, held);
        }
        // A position past the prefix has a stamp of at least the last one.
        let last_index = self
            .stamps
            .len()
            .checked_sub(1)
            .ok_or_else(|| broken("trace-not-empty"))?;
        let last = self.difference(last_index, &here, true)?;
        let through_remainder = match self.trace_through {
            Some(through) if self.fund_plan_word => {
                Some(plan_funding::number(self.meter, |mut fund| {
                    through.sub_with_funding(&here, &mut fund)
                })?)
            }
            Some(through) => Some(through.sub(&here)),
            None => None,
        };
        let incomplete_through = match through_remainder.as_ref() {
            Some(remaining) => !self.complete_by(window, remaining)?,
            None => true,
        };
        if self.reaches(window, &last)? && incomplete_through {
            acc = acc.max(held.min(Tri::Unknown));
        }
        Ok(acc.flip(dual))
    }

    /// The rest of a future scan over a lasso, from the position after the
    /// unrolled trace: each position is its image in the last loop copy,
    /// shifted by whole delays. `acc` and `held` are the scan so far.
    #[allow(clippy::too_many_arguments)]
    fn future_past_the_trace(
        &mut self,
        tail: Tail<'_>,
        here: Rational,
        window: Window<'_>,
        guard: Option<usize>,
        witness: usize,
        dual: bool,
        mut acc: Tri,
        mut held: Tri,
    ) -> Result<Tri, Stop> {
        let len = self.stamps.len();
        let first = len
            .checked_sub(tail.loop_len)
            .ok_or_else(|| broken("loop-within-trace"))?;
        let mut repetition = 1_u64;
        let mut copy = first;
        let mut in_window = 0_usize;
        loop {
            self.charge()?;
            let count = Rational::from_integer(Integer::from(repetition));
            let base = self.stamp(copy)?;
            let stamp = if self.fund_plan_word {
                let base = &self.stamps[copy];
                let amount = plan_funding::number(self.meter, |mut fund| {
                    tail.delay.mul_with_funding(&count, &mut fund)
                })?;
                plan_funding::number(self.meter, |mut fund| {
                    base.add_with_funding(&amount, &mut fund)
                })?
            } else {
                base.add(&tail.delay.mul(&count))
            };
            let offset = self.subtract(&stamp, &here)?;
            if !self.reaches(window, &offset)? {
                return Ok(acc.flip(dual));
            }
            let inside = self.within_lower(window, &offset)?;
            if inside {
                let found = self.value(witness, copy)?.flip(dual);
                acc = acc.max(found.min(held));
            }
            if let Some(guard) = guard {
                held = held.min(self.value(guard, copy)?.flip(dual));
            }
            // Every position class of the loop has been read inside the
            // window once `loop_len` consecutive positions were: positions
            // that share a stamp are separate classes, so a stamp-based test
            // would stop early.
            in_window = if inside { in_window + 1 } else { 0 };
            if acc == Tri::True || held == Tri::False || in_window >= tail.loop_len {
                return Ok(acc.flip(dual));
            }
            copy += 1;
            if copy == len {
                copy = first;
                repetition = repetition
                    .checked_add(1)
                    .ok_or(Stop::Refused(TemporalRefusal::TraceTooLong))?;
            }
        }
    }

    /// `once`/`since` at `i` (`historically`/`triggered` when `dual`).
    fn past(
        &mut self,
        i: usize,
        window: Window<'_>,
        guard: Option<usize>,
        witness: usize,
        dual: bool,
    ) -> Result<Tri, Stop> {
        let here = self.origin_stamp(i)?;
        let mut acc = Tri::False;
        let mut held = Tri::True;
        for j in (0..=i).rev() {
            self.charge()?;
            let offset = self.difference(j, &here, false)?;
            if !self.reaches(window, &offset)? {
                break;
            }
            if self.within_lower(window, &offset)? {
                let found = self.value(witness, j)?.flip(dual);
                acc = acc.max(found.min(held));
            }
            if let Some(guard) = guard {
                held = held.min(self.value(guard, j)?.flip(dual));
            }
            if acc == Tri::True || held == Tri::False {
                break;
            }
        }
        Ok(acc.flip(dual))
    }

    /// The value of the non-atom `node` at position `i`, its operands
    /// valued at every position already.
    fn node(&mut self, node: &FormulaNode, i: usize) -> Result<Tri, Stop> {
        self.charge()?;
        Ok(match node {
            FormulaNode::Constant(value) => Tri::of(*value),
            FormulaNode::Holds => return Err(broken("atom-read-from-letters")),
            FormulaNode::Aggregate => {
                return Err(broken("aggregate-atom-under-timed-profile"));
            }
            FormulaNode::Not(operand) => self.value(operand.index(), i)?.negate(),
            FormulaNode::And(left, right) => self
                .value(left.index(), i)?
                .min(self.value(right.index(), i)?),
            FormulaNode::Or(left, right) => self
                .value(left.index(), i)?
                .max(self.value(right.index(), i)?),
            FormulaNode::Implies(left, right) => self
                .value(left.index(), i)?
                .negate()
                .max(self.value(right.index(), i)?),
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => {
                let window = Window::of(interval.as_ref())?;
                let operand = operand.index();
                match operator {
                    UnaryTemporal::Eventually => self.future(i, window, None, operand, false)?,
                    UnaryTemporal::Always => self.future(i, window, None, operand, true)?,
                    UnaryTemporal::Once => self.past(i, window, None, operand, false)?,
                    UnaryTemporal::Historically => self.past(i, window, None, operand, true)?,
                }
            }
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => {
                let window = Window::of(interval.as_ref())?;
                let (left, right) = (Some(left.index()), right.index());
                match operator {
                    BinaryTemporal::Until => self.future(i, window, left, right, false)?,
                    BinaryTemporal::Release => self.future(i, window, left, right, true)?,
                    BinaryTemporal::Since => self.past(i, window, left, right, false)?,
                    BinaryTemporal::Triggered => self.past(i, window, left, right, true)?,
                }
            }
        })
    }
}

#[derive(Default)]
struct ReadAtoms {
    undefined: Option<UndefinedEvaluation>,
    insufficient: Option<InsufficientDataEvaluation>,
    population_refusal: Option<(TemporalPosition, filament_exact::Refusal)>,
}

/// Read every atom of `formula` at every represented position of the
/// trace, in position order and then atom order, stopping at the first
/// undefined atom: it and every later position read `Unknown`. The unrolled
/// copies of a lasso's loop read the letters of the positions they repeat.
fn read_atoms<L: TemporalLetters>(
    formula: &CheckedFormula,
    evaluator: &mut Evaluator<'_>,
    letters: &mut L,
    represented: usize,
    loop_start: usize,
) -> Result<ReadAtoms, Stop> {
    let mut read = ReadAtoms::default();
    for position in 0..represented {
        let at =
            TemporalPosition::new(u64::try_from(position).map_err(|_| broken("position-in-u64"))?);
        match super::letters::enter_position(letters, at, evaluator.meter) {
            Ok(()) => {}
            Err(LetterStop::PopulationRefused { refusal, .. }) => {
                read.population_refusal = Some((at, refusal));
                return Ok(read);
            }
            Err(LetterStop::Refused) => {
                return Err(Stop::Refused(TemporalRefusal::ConditionRefused { at }))
            }
            Err(stop) => return Err(stop.into()),
        }
        for atom in atom_indices(formula) {
            evaluator.charge()?;
            let id = formula
                .node_id(atom)
                .ok_or_else(|| broken("atom-has-node-id"))?;
            let value = match letters.atom(id, at, &mut *evaluator.meter)? {
                AtomReading::True => Tri::True,
                AtomReading::False => Tri::False,
                AtomReading::Undefined(UndefinedCause::InsufficientData(data)) => {
                    if read.insufficient.is_none() {
                        read.insufficient = Some(InsufficientDataEvaluation { at, atom: id, data });
                    }
                    Tri::Unknown
                }
                AtomReading::Undefined(cause) => {
                    for atom in atom_indices(formula) {
                        if let Some(values) = evaluator.values.get_mut(atom) {
                            values.truncate(position);
                            values.resize(evaluator.stamps.len(), Tri::Unknown);
                        }
                    }
                    read.undefined = Some(UndefinedEvaluation { at, cause });
                    return Ok(read);
                }
            };
            let slot = evaluator
                .values
                .get_mut(atom)
                .and_then(|values| values.get_mut(position))
                .ok_or_else(|| broken("atom-slot-allocated"))?;
            *slot = value;
        }
    }
    // Position `k >= represented` repeats `loop_start + (k - loop_start) %
    // loop_len`.
    let loop_len = represented - loop_start;
    for atom in atom_indices(formula) {
        if let Some(values) = evaluator.values.get_mut(atom) {
            for position in represented..values.len() {
                let image = loop_start + (position - loop_start) % loop_len;
                values[position] = values[image];
            }
        }
    }
    Ok(read)
}

fn atom_indices(formula: &CheckedFormula) -> impl Iterator<Item = usize> + '_ {
    formula
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, node)| matches!(node, FormulaNode::Holds))
        .map(|(index, _)| index)
}

/// Evaluate `clause`'s formula at `position` of the timed `trace`, ignoring
/// its activation and fairness (FR-234 "Pointwise meaning"): `Holds` and
/// `Violated` are the formula's value there, `Pending` a value the prefix
/// does not decide, and `Undefined` an atom with no value at a position
/// the value depends on.
///
/// Refuses a clause not checked under the timed profile and a position the
/// trace does not represent.
pub fn evaluate_timed_at<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: &TimedTrace,
    position: TemporalPosition,
    letters: &mut L,
    meter: &mut Meter,
) -> Result<TemporalOutcome, TemporalRefusal> {
    if clause.profile() != TemporalProfile::Timed {
        return Err(TemporalRefusal::NotTimedProfile {
            profile: clause.profile(),
        });
    }
    evaluate_timed_formula_at(clause.formula(), trace, position, letters, meter)
}

/// [`evaluate_timed_at`] over a formula checked under the timed profile
/// that no clause carries, such as a probabilistic claim's event.
///
/// # Errors
///
/// A position the trace does not represent, and a formula the timed profile
/// does not admit.
#[implements("FR-234-AC-4")]
pub fn evaluate_timed_formula_at<L: TemporalLetters>(
    formula: &CheckedFormula,
    trace: &TimedTrace,
    position: TemporalPosition,
    letters: &mut L,
    meter: &mut Meter,
) -> Result<TemporalOutcome, TemporalRefusal> {
    evaluate_formula_at(formula, trace, position, letters, meter, false)
}

/// Read an activation's actual entry in the shared unrolled table, preserving
/// its transient past instead of mapping it to the settled final copy.
#[implements("FR-1012-AC-17")]
pub(super) fn evaluate_activation_at<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: &TimedTrace,
    position: TemporalPosition,
    letters: &mut L,
    meter: &mut Meter,
) -> Result<TemporalOutcome, TemporalRefusal> {
    if clause.profile() != TemporalProfile::Timed {
        return Err(TemporalRefusal::NotTimedProfile {
            profile: clause.profile(),
        });
    }
    evaluate_formula_at(clause.formula(), trace, position, letters, meter, true)
}

#[cfg(test)]
mod through_funding_tests {
    use super::*;
    use filament_exact::ScalarLimits;
    use ix_trace_rs::trace;

    fn rational(numerator: u64, denominator: u64) -> Rational {
        Rational::from_integer(Integer::from(numerator))
            .div(&Rational::from_integer(Integer::from(denominator)))
            .expect("non-zero denominator")
    }

    fn evaluator<'a>(meter: &'a mut Meter) -> Evaluator<'a> {
        Evaluator {
            stamps: &[],
            tail: None,
            trace_through: None,
            meter,
            fund_plan_word: true,
            values: Vec::new(),
        }
    }

    #[trace("FR-1012-AC-23")]
    #[test]
    fn finite_through_completeness_keeps_the_closed_upper_boundary() {
        let interval = filament_semantic_value::bound::TimedInterval::new(
            rational(0, 1),
            true,
            rational(1, 1),
            true,
        )
        .expect("valid interval");
        let window = Window(Some(&interval));
        for (through, complete) in [
            (rational(1, 2), false),
            (rational(1, 1), true),
            (rational(3, 2), true),
        ] {
            let trace = TimedTrace::through(vec![rational(0, 1)], through.clone())
                .expect("valid finite through trace");
            let mut meter = Meter::new(crate::test_support::scalar_limits());
            let mut evaluator = Evaluator {
                stamps: &trace.stamps,
                tail: None,
                trace_through: trace.through.as_ref(),
                meter: &mut meter,
                fund_plan_word: true,
                values: vec![vec![Tri::False]],
            };
            assert_eq!(
                evaluator
                    .future(0, window, None, 0, false)
                    .unwrap_or_else(|_| panic!("funded finite through evaluation is admitted")),
                if complete { Tri::False } else { Tri::Unknown },
                "through={through}",
            );
        }
    }

    #[trace("FR-1012-AC-23")]
    #[test]
    fn finite_through_comparison_keeps_the_first_meter_denial() {
        let interval = filament_semantic_value::bound::TimedInterval::new(
            rational(0, 1),
            true,
            rational(1, 1),
            true,
        )
        .expect("valid interval");
        let mut limits: ScalarLimits = *Meter::new(crate::test_support::scalar_limits()).limits();
        limits.work_units = 0;
        let mut meter = Meter::new(limits);
        assert!(matches!(
            evaluator(&mut meter).complete_by(Window(Some(&interval)), &rational(1, 1)),
            Err(Stop::Incomplete(_)),
        ));

        let cancel = filament_exact::Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let mut meter =
            Meter::new(crate::test_support::scalar_limits()).with_cancel(cancel.clone());
        assert!(matches!(
            evaluator(&mut meter).complete_by(Window(Some(&interval)), &rational(1, 1)),
            Err(Stop::Incomplete(_)),
        ));
        assert_eq!(
            cancel.tripped(),
            Some(filament_exact::CancelCause::Requested)
        );
    }
}

/// Enumerate the prefix, every transient loop copy and one settled loop copy.
/// The existing stabilization proof bounds all past memories of the body.
#[implements("FR-1012-AC-17")]
pub(super) fn activation_positions(
    clause: &CheckedTemporalClause,
    trace: &TimedTrace,
    meter: &mut Meter,
) -> Result<std::ops::Range<usize>, Stop> {
    let end = match clause.activation() {
        filament_checked::model::temporal::Activation::Origin => 1,
        filament_checked::model::temporal::Activation::Each { .. } => match &trace.looping {
            Some(looping) => plan_funding::position_count(trace, looping, clause.formula(), meter)?,
            None => trace.stamps.len(),
        },
    };
    Ok(0..end)
}

#[implements("FR-1012-AC-17")]
fn evaluate_formula_at<L: TemporalLetters>(
    formula: &CheckedFormula,
    trace: &TimedTrace,
    position: TemporalPosition,
    letters: &mut L,
    meter: &mut Meter,
    activation: bool,
) -> Result<TemporalOutcome, TemporalRefusal> {
    let represented = trace.stamps.len();
    let stamps = match (&trace.looping, activation) {
        (None, false) => Ok(trace.stamps.clone()),
        (None, true) => plan_funding::copy_trace(trace, meter),
        (Some(looping), false) => unrolled(trace, looping, formula, meter),
        (Some(looping), true) => plan_funding::unroll(trace, looping, formula, meter),
    };
    let stamps = match stamps {
        Ok(stamps) => stamps,
        Err(Stop::Incomplete(incomplete)) => return Ok(TemporalOutcome::Incomplete(incomplete)),
        Err(Stop::FamilyIncomplete(cause)) => return Ok(TemporalOutcome::FamilyIncomplete(cause)),
        Err(Stop::Refused(refusal)) => return Err(refusal),
    };
    let tail = trace.looping.as_ref();
    let loop_start = tail.map_or(0, |looping| looping.start);
    let loop_len = represented - loop_start;
    let at = match &trace.looping {
        None => usize::try_from(position.index())
            .ok()
            .filter(|at| *at < represented)
            .ok_or(PositionRefusal::OutsideTrace { position })?,
        // A position past the represented trace is read at the same place
        // of the last unrolled copy, where every value has settled.
        Some(_) => {
            let position =
                usize::try_from(position.index()).map_err(|_| TemporalRefusal::TraceTooLong)?;
            if position < represented || (activation && position < stamps.len()) {
                position
            } else {
                stamps.len() - loop_len + (position - loop_start) % loop_len
            }
        }
    };
    let values = if activation {
        match plan_funding::table(formula.nodes().len(), stamps.len(), meter) {
            Ok(values) => values,
            Err(Stop::Incomplete(incomplete)) => {
                return Ok(TemporalOutcome::Incomplete(incomplete))
            }
            Err(Stop::FamilyIncomplete(cause)) => {
                return Ok(TemporalOutcome::FamilyIncomplete(cause))
            }
            Err(Stop::Refused(refusal)) => return Err(refusal),
        }
    } else {
        vec![vec![Tri::Unknown; stamps.len()]; formula.nodes().len()]
    };
    let mut evaluator = Evaluator {
        stamps: &stamps,
        tail: tail.map(|looping| Tail {
            loop_len,
            delay: &looping.delay,
        }),
        trace_through: trace.through.as_ref(),
        meter,
        fund_plan_word: activation,
        values,
    };
    match evaluate(
        formula,
        &mut evaluator,
        letters,
        at,
        represented,
        loop_start,
    ) {
        Ok((value, read)) => Ok(match (value, read.undefined, read.insufficient) {
            (_, Some(undefined), _) => TemporalOutcome::Undefined(undefined),
            (Tri::False, None, None) => TemporalOutcome::Violated { at: position },
            (_, None, Some(insufficient)) => TemporalOutcome::InsufficientData(insufficient),
            (Tri::True, None, None) => TemporalOutcome::Holds,
            (Tri::Unknown, None, None) => TemporalOutcome::Pending,
        }),
        Err(Stop::Incomplete(incomplete)) => Ok(TemporalOutcome::Incomplete(incomplete)),
        Err(Stop::FamilyIncomplete(cause)) => Ok(TemporalOutcome::FamilyIncomplete(cause)),
        Err(Stop::Refused(refusal)) => Err(refusal),
    }
}

/// The value of `formula`'s root at `at`, and the first undefined atom.
/// The arena puts an operator before its operands, so a reverse pass values
/// every operand first.
fn evaluate<L: TemporalLetters>(
    formula: &CheckedFormula,
    evaluator: &mut Evaluator<'_>,
    letters: &mut L,
    at: usize,
    represented: usize,
    loop_start: usize,
) -> Result<(Tri, ReadAtoms), Stop> {
    let mut read = read_atoms(formula, evaluator, letters, represented, loop_start)?;
    if let Some((denied, refusal)) = read.population_refusal.take() {
        // An earlier violation is usable only if the admitted prefix proves
        // it without the denied stamp, the lasso, or recording completeness.
        let admitted = usize::try_from(denied.index()).unwrap_or(0);
        if at < admitted {
            evaluator.stamps = &evaluator.stamps[..admitted];
            evaluator.tail = None;
            evaluator.trace_through = None;
            if matches!(solve_formula(formula, evaluator, at), Ok(Tri::False)) {
                return Ok((Tri::False, read));
            }
        }
        return Err(Stop::Refused(TemporalRefusal::PopulationRefused {
            at: denied,
            refusal,
        }));
    }
    Ok((solve_formula(formula, evaluator, at)?, read))
}

fn solve_formula(
    formula: &CheckedFormula,
    evaluator: &mut Evaluator<'_>,
    at: usize,
) -> Result<Tri, Stop> {
    for (index, node) in formula.nodes().iter().enumerate().rev() {
        if matches!(node, FormulaNode::Holds) {
            continue;
        }
        for position in 0..evaluator.stamps.len() {
            let value = evaluator.node(node, position)?;
            let slot = evaluator
                .values
                .get_mut(index)
                .and_then(|values| values.get_mut(position))
                .ok_or_else(|| broken("node-slot-allocated"))?;
            *slot = value;
        }
    }
    evaluator.value(formula.root().index(), at)
}

/// The stamps of `trace`'s lasso with its loop repeated until every node's
/// value is the same on every later repetition (ADR-026 CT-3): the loop
/// repeats `floor(sum of finite upper bounds / D) + #temporal nodes + 3`
/// times, each repetition adding the loop's total delay `D` to the stamps of
/// the loop's positions.
///
/// Why that suffices: a future node reads its operands at later positions
/// and is periodic wherever they are, so it moves the point from which a
/// value repeats by no repetition. A past node with window upper bound `b`
/// reads back at most `b` ms, that is `ceil(b / D)` repetitions, and one
/// more for the repetition it sits in, so it moves the point from which its
/// value repeats by at most `ceil(b / D) + 1` repetitions past its operands'.
/// Along any nesting chain these add to at most `sum(b) / D + #temporal`
/// plus one for the prefix, which `floor(..) + #temporal + 3` covers with
/// two to spare, so every node, the root included, repeats in the last copy.
fn unrolled(
    trace: &TimedTrace,
    looping: &TimedLoop,
    formula: &CheckedFormula,
    meter: &mut Meter,
) -> Result<Vec<Rational>, Stop> {
    let reach = formula
        .nodes()
        .iter()
        .filter_map(|node| match node {
            FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
                match interval {
                    Some(CheckedInterval::Timed(interval)) => {
                        Some(interval.upper().unwrap_or(interval.lower()))
                    }
                    Some(CheckedInterval::Steps(_)) | None => None,
                }
            }
            _ => None,
        })
        .fold(Rational::from_integer(Integer::zero()), |sum, upper| {
            sum.add(upper)
        });
    let temporal = formula
        .nodes()
        .iter()
        .filter(|node| matches!(node, FormulaNode::Unary { .. } | FormulaNode::Binary { .. }))
        .count();
    let periods = reach
        .div(&looping.delay)
        .and_then(|periods| {
            let denominator = NonZeroInteger::try_from(periods.denominator()).ok()?;
            Some(periods.numerator().div_mod_floor(denominator).0)
        })
        .and_then(|periods| periods.to_u64())
        .and_then(|periods| periods.checked_add(u64::try_from(temporal).ok()?))
        .and_then(|copies| copies.checked_add(3))
        .ok_or(Stop::Refused(TemporalRefusal::TraceTooLong))?;
    let loop_stamps = &trace.stamps[looping.start..];
    let mut stamps = trace.stamps.clone();
    let mut shift = Rational::from_integer(Integer::zero());
    for _ in 0..periods {
        shift = shift.add(&looping.delay);
        for _ in loop_stamps {
            meter.charge(Charge::new(VISIT))?;
        }
        stamps.extend(loop_stamps.iter().map(|stamp| stamp.add(&shift)));
    }
    Ok(stamps)
}

#[implements("FR-1012-AC-19")]
fn validate_stamps_with<E>(
    stamps: &[Rational],
    mut compare: impl FnMut(&Rational, &Rational) -> Result<std::cmp::Ordering, E>,
) -> Result<Option<TemporalRefusal>, E> {
    let zero = Rational::from_integer(Integer::zero());
    let mut previous = &zero;
    for (index, stamp) in stamps.iter().enumerate() {
        if compare(stamp, previous)?.is_lt() {
            let position = TemporalPosition::new(u64::try_from(index).unwrap_or(u64::MAX));
            return Ok(Some(if compare(stamp, &zero)?.is_lt() {
                TemporalRefusal::NegativeStamp { position }
            } else {
                TemporalRefusal::DecreasingStamp { position }
            }));
        }
        previous = stamp;
    }
    Ok(stamps.is_empty().then_some(TemporalRefusal::EmptyTrace))
}
