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
//! Steps: each atom read at a position, each (node, position) value and each
//! window position a scan reads is one dispatch of the context's step
//! counter, which is a diagnostic and never a bound. The derived tables (the
//! unrolled stamps of a lasso and the table of node values) reserve their
//! bytes from the context's pending owner while they live.

use crate::context::EvalContext;
use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, CheckedInterval, CheckedTemporalClause, FormulaNode,
    TemporalProfile, UnaryTemporal,
};
use filament_exact::{OrderingOperator, Rational};
use filament_semantic_value::bound::TimedInterval;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

use super::letters::{AtomReading, LetterStop, TemporalLetters, UndefinedCause};
use super::numbers::Numbers;
use super::outcome::{
    InsufficientDataEvaluation, TemporalOutcome, TemporalRefusal, UndefinedEvaluation,
};
use super::plan::fault;
use super::position::{PositionRefusal, TemporalPosition};

mod carry;
mod prepare;

pub use carry::{TimedCarry, TimedCarryMark};
use carry::Derived;

/// The positions and completeness boundary [`TimedTrace::cut_at`] set aside.
pub(in crate::temporal) struct Rest {
    stamps: std::vec::IntoIter<Rational>,
    through: Option<Rational>,
}

/// A finite timed trace (FR-231 "Inputs"): the time stamp of each position,
/// in the clause binding's unit, non-negative and non-decreasing. It is a
/// prefix of a time-divergent behaviour whose continuation is unknown.
#[derive(Debug, Eq, PartialEq)]
pub struct TimedTrace {
    pub(super) stamps: Vec<Rational>,
    /// The absolute index of the first retained stamp.
    pub(super) base: usize,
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
#[derive(Debug, Eq, PartialEq)]
pub(super) struct TimedLoop {
    pub(super) start: usize,
    pub(super) delay: Rational,
}

impl TimedTrace {
    /// The trace whose position `i` has the stamp `stamps[i]`, refusing an
    /// empty trace, a negative stamp and a stamp below its predecessor. The
    /// stamps are compared under the bounds and storage of `ctx`.
    ///
    /// # Errors
    ///
    /// The shape refusals above, and [`TemporalRefusal::Stopped`] where a
    /// comparison stops at a bound or an interruption.
    #[implements("FR-1012-AC-19")]
    pub fn new(stamps: Vec<Rational>, ctx: &EvalContext<'_>) -> Result<Self, TemporalRefusal> {
        let numbers = Numbers::of(ctx);
        if let Some(refusal) =
            validate_stamps(&stamps, &numbers).map_err(|stop| super::visit::refusal(ctx, stop))?
        {
            return Err(refusal);
        }
        Ok(Self {
            stamps,
            base: 0,
            through: None,
            looping: None,
            locked: None,
        })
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
    /// last position, [`TemporalRefusal::LockedLasso`] for a
    /// lasso, whose time diverges, and [`TemporalRefusal::Stopped`] where the
    /// comparison stops at a bound or an interruption.
    pub fn locked_at(
        mut self,
        stamp: Rational,
        reached: bool,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TemporalRefusal> {
        if self.looping.is_some() {
            return Err(TemporalRefusal::LockedLasso);
        }
        if let Some(last) = self.stamps.last() {
            let before = Numbers::of(ctx)
                .holds(OrderingOperator::Less, &stamp, last)
                .map_err(|stop| super::visit::refusal(ctx, stop))?;
            if before {
                return Err(TemporalRefusal::LockBeforeLastStamp);
            }
        }
        self.locked = Some((stamp, reached));
        Ok(self)
    }

    /// The finite trace whose recording is complete through `through`.
    ///
    /// # Errors
    ///
    /// What [`Self::new`] refuses, and [`TemporalRefusal::ThroughBeforeLastStamp`].
    pub fn through(
        stamps: Vec<Rational>,
        through: Rational,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TemporalRefusal> {
        let mut trace = Self::new(stamps, ctx)?;
        if let Some(last) = trace.stamps.last() {
            let before = Numbers::of(ctx)
                .holds(OrderingOperator::Less, &through, last)
                .map_err(|stop| super::visit::refusal(ctx, stop))?;
            if before {
                return Err(TemporalRefusal::ThroughBeforeLastStamp);
            }
        }
        trace.through = Some(through);
        Ok(trace)
    }

    /// Whether an `on each` clause steps this trace position by position: a
    /// finite recording.
    pub(in crate::temporal) fn steps(&self) -> bool {
        self.looping.is_none() && self.locked.is_none()
    }

    pub(in crate::temporal) fn position_count(&self) -> usize {
        self.base.saturating_add(self.stamps.len())
    }

    /// Cut the trace to its first `length` positions, without its
    /// completeness boundary, and hand out the rest to be added back one
    /// position at a time.
    pub(in crate::temporal) fn cut_at(&mut self, length: usize) -> Rest {
        let retained = length.saturating_sub(self.base).min(self.stamps.len());
        let later = self.stamps.split_off(retained);
        Rest {
            stamps: later.into_iter(),
            through: self.through.take(),
        }
    }

    /// Add positions of `rest` up to `length`; the whole trace takes its
    /// completeness boundary back.
    pub(in crate::temporal) fn grow(&mut self, rest: &mut Rest, length: usize) {
        while self.position_count() < length {
            let Some(stamp) = rest.stamps.next() else {
                break;
            };
            self.stamps.push(stamp);
        }
        if rest.stamps.len() == 0 {
            self.through = rest.through.take();
        }
    }

    /// Put back everything [`Self::cut_at`] handed out.
    pub(in crate::temporal) fn join(&mut self, rest: Rest) {
        self.stamps.extend(rest.stamps);
        if rest.through.is_some() {
            self.through = rest.through;
        }
    }

    /// Take the completeness boundary off, or put one back: what the stamps
    /// say before the values at the newest one are read is read without it.
    pub(in crate::temporal) fn replace_through(
        &mut self,
        through: Option<Rational>,
    ) -> Option<Rational> {
        std::mem::replace(&mut self.through, through)
    }

    /// [`Self::new`] for the growing trace `carry` follows: `stamps` are the
    /// stamps after the ones `carry` holds, and only they are checked. The
    /// trace holds every stamp until `carry` takes them back.
    ///
    /// # Errors
    ///
    /// What [`Self::new`] refuses.
    #[implements("FR-820-AC-5")]
    pub fn new_carried(
        stamps: Vec<Rational>,
        carry: &mut TimedCarry,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TemporalRefusal> {
        let stamps = carry.check_out(stamps, ctx)?;
        Ok(Self {
            stamps,
            base: carry.position_base(),
            through: None,
            looping: None,
            locked: None,
        })
    }

    /// [`Self::through`] for the growing trace `carry` follows.
    ///
    /// # Errors
    ///
    /// What [`Self::through`] refuses.
    pub fn through_carried(
        stamps: Vec<Rational>,
        through: Rational,
        carry: &mut TimedCarry,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TemporalRefusal> {
        let held = carry.stamp_count();
        let mut trace = Self::new_carried(stamps, carry, ctx)?;
        if let Some(last) = trace.stamps.last() {
            let before = Numbers::of(ctx)
                .holds(OrderingOperator::Less, &through, last)
                .map_err(|stop| super::visit::refusal(ctx, stop));
            match before {
                Ok(false) => {}
                Ok(true) => {
                    carry.take_back_to(std::mem::take(&mut trace.stamps), held);
                    return Err(TemporalRefusal::ThroughBeforeLastStamp);
                }
                Err(refusal) => {
                    carry.take_back_to(std::mem::take(&mut trace.stamps), held);
                    return Err(refusal);
                }
            }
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
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TemporalRefusal> {
        let trace = Self::new(stamps, ctx)?;
        let stopped = |stop| super::visit::refusal(ctx, stop);
        let Some(start) = usize::try_from(loop_start)
            .ok()
            .filter(|start| *start < trace.stamps.len())
        else {
            return Err(TemporalRefusal::EmptyLoop);
        };
        let numbers = Numbers::of(ctx);
        let zero = numbers.zero().map_err(stopped)?;
        if !numbers
            .holds(OrderingOperator::Greater, &loop_delay, &zero)
            .map_err(stopped)?
        {
            return Err(TemporalRefusal::NonPositiveLoopDelay);
        }
        let reentry = numbers
            .add(&trace.stamps[start], &loop_delay)
            .map_err(stopped)?;
        if let Some(last) = trace.stamps.last() {
            if numbers
                .holds(OrderingOperator::Less, &reentry, last)
                .map_err(stopped)?
            {
                return Err(TemporalRefusal::LoopReentersBeforeLastStamp);
            }
        }
        Ok(Self {
            looping: Some(TimedLoop {
                start,
                delay: loop_delay,
            }),
            through: None,
            ..trace
        })
    }

    /// A copy of this trace under the bounds and storage of `ctx`.
    ///
    /// # Errors
    ///
    /// The stop of a copy that exceeds a bound or is interrupted.
    pub fn copy(&self, ctx: &EvalContext<'_>) -> Result<Self, TemporalRefusal> {
        let numbers = Numbers::of(ctx);
        let stopped = |stop| super::visit::refusal(ctx, stop);
        let mut stamps = Vec::new();
        stamps.try_reserve_exact(self.stamps.len()).map_err(|_| {
            TemporalRefusal::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: self
                    .stamps
                    .len()
                    .saturating_mul(std::mem::size_of::<Rational>()),
            })
        })?;
        for stamp in &self.stamps {
            stamps.push(numbers.copy(stamp).map_err(stopped)?);
        }
        let one = |value: &Rational| numbers.copy(value).map_err(stopped);
        Ok(Self {
            stamps,
            base: self.base,
            through: self.through.as_ref().map(one).transpose()?,
            looping: match &self.looping {
                Some(looping) => Some(TimedLoop {
                    start: looping.start,
                    delay: one(&looping.delay)?,
                }),
                None => None,
            },
            locked: match &self.locked {
                Some((stamp, reached)) => Some((one(stamp)?, *reached)),
                None => None,
            },
        })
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
    Incomplete(Box<StopRecord>),
    FamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    Refused(TemporalRefusal),
}

impl From<Box<StopRecord>> for Stop {
    fn from(record: Box<StopRecord>) -> Self {
        Self::Incomplete(record)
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
struct Evaluator<'a, 'c> {
    stamps: &'a [Rational],
    /// The lasso's repetition past the last stamp; none for a finite prefix.
    tail: Option<Tail<'a>>,
    /// The finite recording's completeness boundary; none for an open prefix.
    trace_through: Option<&'a Rational>,
    ctx: &'a mut EvalContext<'c>,
    /// The value of each formula node at each position, once computed.
    values: Vec<Vec<Tri>>,
    /// The nodes valued from their operand's last known values rather than
    /// stored: empty for an evaluation that stores every node.
    derived: Vec<Option<Derived>>,
}

impl<'a> Evaluator<'a, '_> {
    /// One dispatch of the step counter.
    fn dispatch(&mut self) -> Result<(), Stop> {
        super::visit::visit(self.ctx)?;
        Ok(())
    }

    /// An exact-number operation under the bounds and storage of the
    /// context, its kernel stop read at this point of the evaluation.
    fn number<T>(
        &self,
        apply: impl FnOnce(&Numbers<'_>) -> Result<T, filament_exact::Stop>,
    ) -> Result<T, Stop> {
        apply(&Numbers::of(&*self.ctx)).map_err(|stop| prepare::kernel(&*self.ctx, stop))
    }

    fn value(&self, node: usize, position: usize) -> Result<Tri, Stop> {
        if let Some(Some(derived)) = self.derived.get(node) {
            return Ok(derived.value(position));
        }
        self.values
            .get(node)
            .and_then(|values| values.get(position))
            .copied()
            .ok_or_else(|| broken("operand-valued-first"))
    }

    fn stamp(&self, position: usize) -> Result<&'a Rational, Stop> {
        let stamps: &'a [Rational] = self.stamps;
        stamps
            .get(position)
            .ok_or_else(|| broken("position-has-a-stamp"))
    }

    fn difference(
        &self,
        position: usize,
        origin: &Rational,
        future: bool,
    ) -> Result<Rational, Stop> {
        let stamp = self.stamp(position)?;
        let (left, right) = if future {
            (stamp, origin)
        } else {
            (origin, stamp)
        };
        self.number(|numbers| numbers.sub(left, right))
    }

    /// Whether some difference of the window is at least `offset`.
    fn reaches(&self, window: Window<'_>, offset: &Rational) -> Result<bool, Stop> {
        let Some(interval) = window.0 else {
            return Ok(true);
        };
        self.number(|numbers| interval.reaches(offset, numbers.bounds(), numbers.storage()))
    }

    /// Whether `offset` is within the window's lower end; the upper end is
    /// [`Self::reaches`].
    fn within_lower(&self, window: Window<'_>, offset: &Rational) -> Result<bool, Stop> {
        let Some(interval) = window.0 else {
            return Ok(true);
        };
        let operator = if interval.lower_closed() {
            OrderingOperator::GreaterOrEqual
        } else {
            OrderingOperator::Greater
        };
        self.number(|numbers| numbers.holds(operator, offset, interval.lower()))
    }

    /// Whether the finite recording reaches the upper edge of `window`.
    #[implements("FR-1012-AC-23")]
    fn complete_by(&self, window: Window<'_>, offset: &Rational) -> Result<bool, Stop> {
        let Some(upper) = window.0.and_then(TimedInterval::upper) else {
            return Ok(false);
        };
        self.number(|numbers| numbers.holds(OrderingOperator::LessOrEqual, upper, offset))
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
        let here = self.stamp(i)?;
        let mut acc = Tri::False;
        let mut held = Tri::True;
        for j in i..self.stamps.len() {
            self.dispatch()?;
            let offset = self.difference(j, here, true)?;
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
        let last = self.difference(last_index, here, true)?;
        let through_remainder = match self.trace_through {
            Some(through) => Some(self.number(|numbers| numbers.sub(through, here))?),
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
        here: &Rational,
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
            self.dispatch()?;
            let base = self.stamp(copy)?;
            let stamp = self.number(|numbers| {
                let count = numbers.count(repetition)?;
                let amount = numbers.mul(tail.delay, &count)?;
                numbers.add(base, &amount)
            })?;
            let offset = self.number(|numbers| numbers.sub(&stamp, here))?;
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
        let here = self.stamp(i)?;
        let mut acc = Tri::False;
        let mut held = Tri::True;
        for j in (0..=i).rev() {
            self.dispatch()?;
            let offset = self.difference(j, here, false)?;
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
        self.dispatch()?;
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
    evaluator: &mut Evaluator<'_, '_>,
    letters: &mut L,
    represented: usize,
    loop_start: usize,
) -> Result<ReadAtoms, Stop> {
    let mut read = ReadAtoms::default();
    for position in 0..represented {
        let at =
            TemporalPosition::new(u64::try_from(position).map_err(|_| broken("position-in-u64"))?);
        match super::letters::enter_position(letters, at, evaluator.ctx) {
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
            evaluator.dispatch()?;
            let id = formula
                .node_id(atom)
                .ok_or_else(|| broken("atom-has-node-id"))?;
            let value = match letters.atom(id, at, &mut *evaluator.ctx)? {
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
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    if clause.profile() != TemporalProfile::Timed {
        return Err(TemporalRefusal::NotTimedProfile {
            profile: clause.profile(),
        });
    }
    evaluate_timed_formula_at(clause.formula(), trace, position, letters, ctx)
}

/// [`evaluate_timed_at`] over a trace that grows from one call to the next,
/// reading only the positions `carry` has not settled.
///
/// # Errors
///
/// What [`evaluate_timed_at`] refuses.
#[implements("FR-820-AC-5")]
pub fn evaluate_timed_at_carried<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: &TimedTrace,
    position: TemporalPosition,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
    carry: &mut TimedCarry,
) -> Result<TemporalOutcome, TemporalRefusal> {
    if clause.profile() != TemporalProfile::Timed {
        return Err(TemporalRefusal::NotTimedProfile {
            profile: clause.profile(),
        });
    }
    // An atom that reads a capture reads the capture of the activation it is
    // valued for, so the values of one activation are not the next one's.
    if !clause.captures().is_empty() {
        return evaluate_timed_at(clause, trace, position, letters, ctx);
    }
    let read = trace.position_count();
    carry.evaluate(clause.formula(), trace, (position, read), letters, ctx)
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
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    evaluate_node_at(formula, formula.root().index(), trace, position, letters, ctx)
}

/// [`evaluate_timed_formula_at`] for the value of the node `target` of
/// `formula`.
fn evaluate_node_at<L: TemporalLetters>(
    formula: &CheckedFormula,
    target: usize,
    trace: &TimedTrace,
    position: TemporalPosition,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    evaluate_formula_at((formula, target), trace, position, letters, ctx, false)
}

/// Where a position lies to the window of the `always` an origin activation
/// reads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::temporal) enum AlwaysWindow {
    Before,
    Inside,
    Past,
}

/// Where the last position of `trace` lies to the window of the `always` at
/// `formula`'s root, activated at the first; `Err` is the outcome of a stop.
#[implements("FR-643-AC-18")]
pub(in crate::temporal) fn always_window(
    formula: &CheckedFormula,
    trace: &TimedTrace,
    origin: Option<&Rational>,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<AlwaysWindow, TemporalOutcome>, TemporalRefusal> {
    let evaluator = Evaluator {
        stamps: trace.stamps.as_slice(),
        tail: None,
        trace_through: None,
        ctx,
        values: Vec::new(),
        derived: Vec::new(),
    };
    let read = || {
        let Some(FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            interval,
            ..
        }) = formula.nodes().get(formula.root().index())
        else {
            return Err(broken("origin-breaches-are-of-an-always"));
        };
        let window = Window::of(interval.as_ref())?;
        let last = evaluator
            .stamps
            .len()
            .checked_sub(1)
            .ok_or_else(|| broken("trace-not-empty"))?;
        let first = match origin {
            Some(origin) => origin,
            None => evaluator.stamp(0)?,
        };
        let offset = evaluator.difference(last, first, true)?;
        Ok(if !evaluator.reaches(window, &offset)? {
            AlwaysWindow::Past
        } else if evaluator.within_lower(window, &offset)? {
            AlwaysWindow::Inside
        } else {
            AlwaysWindow::Before
        })
    };
    match read() {
        Ok(window) => Ok(Ok(window)),
        Err(stop) => outcome_of(stop).map(Err),
    }
}

/// Read an activation's actual entry in the shared unrolled table, preserving
/// its transient past instead of mapping it to the settled final copy.
#[implements("FR-1012-AC-17")]
pub(super) fn evaluate_activation_at<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: &TimedTrace,
    position: TemporalPosition,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    if clause.profile() != TemporalProfile::Timed {
        return Err(TemporalRefusal::NotTimedProfile {
            profile: clause.profile(),
        });
    }
    let formula = clause.formula();
    let whole = (formula, formula.root().index());
    evaluate_formula_at(whole, trace, position, letters, ctx, true)
}

/// Enumerate the prefix, every transient loop copy and one settled loop copy.
/// The existing stabilization proof bounds all past memories of the body.
#[implements("FR-1012-AC-17")]
pub(super) fn activation_positions(
    clause: &CheckedTemporalClause,
    trace: &TimedTrace,
    ctx: &mut EvalContext<'_>,
) -> Result<std::ops::Range<usize>, Stop> {
    let end = match clause.activation() {
        filament_checked::model::temporal::Activation::Origin => 1,
        filament_checked::model::temporal::Activation::Each { .. } => match &trace.looping {
            Some(looping) => prepare::position_count(trace, looping, clause.formula(), ctx)?,
            None => trace.stamps.len(),
        },
    };
    Ok(0..end)
}

#[implements("FR-1012-AC-17")]
fn evaluate_formula_at<L: TemporalLetters>(
    (formula, target): (&CheckedFormula, usize),
    trace: &TimedTrace,
    position: TemporalPosition,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
    activation: bool,
) -> Result<TemporalOutcome, TemporalRefusal> {
    let represented = trace.stamps.len();
    let unrolled = match &trace.looping {
        None => None,
        Some(looping) => match prepare::unroll(trace, looping, formula, ctx) {
            Ok(unrolled) => Some(unrolled),
            Err(stop) => return outcome_of(stop),
        },
    };
    let stamps: &[Rational] = unrolled
        .as_ref()
        .map_or(trace.stamps.as_slice(), |unrolled| {
            unrolled.stamps.as_slice()
        });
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
    let table = match prepare::table(formula.nodes().len(), stamps.len(), ctx) {
        Ok(table) => table,
        Err(stop) => return outcome_of(stop),
    };
    let mut evaluator = Evaluator {
        stamps,
        tail: tail.map(|looping| Tail {
            loop_len,
            delay: &looping.delay,
        }),
        trace_through: trace.through.as_ref(),
        ctx,
        values: table.rows,
        derived: Vec::new(),
    };
    match evaluate(
        (formula, target),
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
        Err(stop) => outcome_of(stop),
    }
}

/// The outcome a stop of the evaluation is.
fn outcome_of(stop: Stop) -> Result<TemporalOutcome, TemporalRefusal> {
    match stop {
        Stop::Incomplete(record) => Ok(TemporalOutcome::Incomplete(record)),
        Stop::FamilyIncomplete(cause) => Ok(TemporalOutcome::FamilyIncomplete(cause)),
        Stop::Refused(refusal) => Err(refusal),
    }
}

/// The value of `formula`'s node `target` at `at`, and the first undefined atom.
/// The arena puts an operator before its operands, so a reverse pass values
/// every operand first.
fn evaluate<L: TemporalLetters>(
    (formula, target): (&CheckedFormula, usize),
    evaluator: &mut Evaluator<'_, '_>,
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
            if matches!(solve_formula(formula, target, evaluator, at), Ok(Tri::False)) {
                return Ok((Tri::False, read));
            }
        }
        return Err(Stop::Refused(TemporalRefusal::PopulationRefused {
            at: denied,
            refusal,
        }));
    }
    Ok((solve_formula(formula, target, evaluator, at)?, read))
}

fn solve_formula(
    formula: &CheckedFormula,
    target: usize,
    evaluator: &mut Evaluator<'_, '_>,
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
    evaluator.value(target, at)
}

/// The refusal of `stamps` as a trace's stamps, if they have one: the first
/// stamp below zero or below its predecessor, or none at all.
#[implements("FR-1012-AC-19")]
fn validate_stamps(
    stamps: &[Rational],
    numbers: &Numbers<'_>,
) -> Result<Option<TemporalRefusal>, filament_exact::Stop> {
    validate_stamps_from(stamps, 0, numbers)
}

/// [`validate_stamps`] for the stamps from position `from` on, the ones before
/// it already checked.
fn validate_stamps_from(
    stamps: &[Rational],
    from: usize,
    numbers: &Numbers<'_>,
) -> Result<Option<TemporalRefusal>, filament_exact::Stop> {
    let zero = numbers.zero()?;
    let from = from.min(stamps.len());
    let mut previous = from.checked_sub(1).and_then(|before| stamps.get(before)).unwrap_or(&zero);
    for (index, stamp) in stamps.iter().enumerate().skip(from) {
        if numbers.holds(OrderingOperator::Less, stamp, previous)? {
            let position = TemporalPosition::new(u64::try_from(index).unwrap_or(u64::MAX));
            return Ok(Some(
                if numbers.holds(OrderingOperator::Less, stamp, &zero)? {
                    TemporalRefusal::NegativeStamp { position }
                } else {
                    TemporalRefusal::DecreasingStamp { position }
                },
            ));
        }
        previous = stamp;
    }
    Ok(stamps.is_empty().then_some(TemporalRefusal::EmptyTrace))
}

#[cfg(test)]
mod through_tests {
    use super::*;
    use crate::temporal::testing::{bounds, value_limits, with_context};
    use filament_exact::{Bounds, Cancel, CancelCause, Integer};
    use ix_trace_rs::trace;

    fn rational(numerator: u64, denominator: u64) -> Rational {
        let (bounds, storage) = (
            bounds(),
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20),
        );
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            &bounds,
            &storage,
        )
        .expect("non-zero denominator")
    }

    fn interval() -> TimedInterval {
        let (bounds, storage) = (
            bounds(),
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20),
        );
        TimedInterval::new(
            rational(0, 1),
            true,
            rational(1, 1),
            true,
            &bounds,
            &storage,
        )
        .expect("valid interval")
    }

    #[trace("FR-1012-AC-23")]
    #[test]
    fn finite_through_completeness_keeps_the_closed_upper_boundary() {
        let interval = interval();
        let window = Window(Some(&interval));
        for (through, complete) in [
            (rational(1, 2), false),
            (rational(1, 1), true),
            (rational(3, 2), true),
        ] {
            let bounds = bounds();
            with_context(&bounds, |ctx| {
                let trace = TimedTrace::through(vec![rational(0, 1)], through, &*ctx)
                    .expect("valid finite through trace");
                let mut evaluator = Evaluator {
                    stamps: &trace.stamps,
                    tail: None,
                    trace_through: trace.through.as_ref(),
                    ctx,
                    values: vec![vec![Tri::False]],
                    derived: Vec::new(),
                };
                assert_eq!(
                    evaluator
                        .future(0, window, None, 0, false)
                        .unwrap_or_else(|_| panic!("finite through evaluation is admitted")),
                    if complete { Tri::False } else { Tri::Unknown },
                );
            });
        }
    }

    #[trace("FR-1012-AC-23")]
    #[test]
    fn a_cancelled_comparison_is_a_stop_and_not_a_value() {
        let interval = interval();
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let bounds = Bounds::new(value_limits(), cancel.clone());
        with_context(&bounds, |ctx| {
            let evaluator = Evaluator {
                stamps: &[],
                tail: None,
                trace_through: None,
                ctx,
                values: Vec::new(),
                derived: Vec::new(),
            };
            assert!(matches!(
                evaluator.complete_by(Window(Some(&interval)), &rational(1, 1)),
                Err(Stop::Incomplete(_)),
            ));
        });
        assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
    }
}
