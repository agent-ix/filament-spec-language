// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference readings of FR-407's measures on one timed behaviour:
//! `elapsed`, and `steps`, `accumulate` and a `fraction` within a time
//! horizon (FSpec FR-407 "Bounded measures" and "Time windows").
//!
//! The behaviour is a [`TimedTrace`] and each predicate its truth at each
//! represented position; a lasso's later position reads the position it
//! repeats. A reader of a concrete run takes the trace and the truths from
//! the run; this module is the one reading of a measure over them. A finite trace is a prefix of unknown continuation, so a reading
//! it does not decide is [`MeasureReading::Pending`].
//!
//! Steps: one dispatch of the context's step counter for each position read.

use crate::context::EvalContext;
use filament_exact::{OrderingOperator, Rational};
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

use super::numbers::Numbers;
use super::outcome::TemporalRefusal;
use super::plan::fault;
use super::position::{PositionRefusal, TemporalPosition};
use super::timed::TimedTrace;
use super::visit::{self, Kernel};

/// What one measure reads on one behaviour.
#[derive(Debug, PartialEq)]
pub enum MeasureReading {
    /// The behaviour has no position that starts the measure.
    NotActivated,
    /// The horizon ended the measure before its end predicate held: greater
    /// than every finite threshold.
    Censored,
    /// The measure's value.
    Value(Rational),
    /// The positions of a weighted fraction's window weigh nothing, so it
    /// has no value.
    NoWeight,
    /// The recorded prefix does not decide the measure.
    Pending,
    /// A bound or an interruption stopped the reading.
    Incomplete(Box<StopRecord>),
}

/// Why a scan ended without the position it looked for.
enum Missed {
    /// No later position lies within the horizon.
    Closed,
    /// The prefix ends before the horizon does.
    Open,
}

enum Stop {
    Incomplete(Box<StopRecord>),
    Refused(TemporalRefusal),
}

impl From<Box<StopRecord>> for Stop {
    fn from(record: Box<StopRecord>) -> Self {
        Self::Incomplete(record)
    }
}

/// The stop a kernel `stop` that arose in a measure's arithmetic is.
fn kernel(ctx: &EvalContext<'_>, stop: filament_exact::Stop) -> Stop {
    match visit::kernel(ctx, stop) {
        Kernel::Record(record) => Stop::Incomplete(record),
        Kernel::Allocation(requested) => Stop::Refused(TemporalRefusal::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        )),
        Kernel::Refused(_) => Stop::Refused(TemporalRefusal::Fault(fault(
            "kernel-operation-refused-an-admitted-operand",
        ))),
    }
}

/// One trace read position by position.
struct Reader<'a, 'c> {
    trace: &'a TimedTrace,
    ctx: &'a mut EvalContext<'c>,
}

impl Reader<'_, '_> {
    /// An exact-number operation under the bounds and storage of the
    /// context.
    fn number<T>(
        &self,
        apply: impl FnOnce(&Numbers<'_>) -> Result<T, filament_exact::Stop>,
    ) -> Result<T, Stop> {
        apply(&Numbers::of(&*self.ctx)).map_err(|stop| kernel(&*self.ctx, stop))
    }

    /// The represented position that position `k` reads and its time stamp,
    /// or `None` past the end of a finite trace.
    fn at(&mut self, k: usize) -> Result<Option<(usize, Rational)>, Stop> {
        visit::visit(self.ctx).map_err(Stop::Incomplete)?;
        if let Some(stamp) = self.trace.stamps.get(k) {
            return Ok(Some((k, self.number(|numbers| numbers.copy(stamp))?)));
        }
        let Some(looping) = &self.trace.looping else {
            return Ok(None);
        };
        let past = k - self.trace.stamps.len();
        let length = self.trace.stamps.len() - looping.start;
        let image = looping.start + past % length;
        let repetitions = u64::try_from(past / length)
            .ok()
            .and_then(|whole| whole.checked_add(1))
            .ok_or(Stop::Refused(TemporalRefusal::TraceTooLong))?;
        let stamp = self
            .trace
            .stamps
            .get(image)
            .ok_or(Stop::Refused(TemporalRefusal::Fault(fault(
                "position-has-a-stamp",
            ))))?;
        let shifted = self.number(|numbers| {
            let shift = numbers.mul(&looping.delay, &numbers.from_count(repetitions)?)?;
            numbers.add(stamp, &shift)
        })?;
        Ok(Some((image, shifted)))
    }

    /// The first position at or after `from` whose stamp is at most `horizon`
    /// after `origin` and at which `truths` holds, with its time stamp.
    fn first(
        &mut self,
        from: usize,
        origin: &Rational,
        horizon: &Rational,
        truths: &[bool],
    ) -> Result<Result<(usize, Rational), Missed>, Stop> {
        let mut k = from;
        loop {
            let Some((image, stamp)) = self.at(k)? else {
                return Ok(Err(self.end_of_prefix(origin, horizon)?));
            };
            let beyond = self.number(|numbers| {
                let elapsed = numbers.sub(&stamp, origin)?;
                numbers.holds(OrderingOperator::Greater, &elapsed, horizon)
            })?;
            if beyond {
                return Ok(Err(Missed::Closed));
            }
            if truth(truths, image)? {
                return Ok(Ok((k, stamp)));
            }
            k += 1;
        }
    }

    /// Where the trace ends in a time-lock: whether it stops time before the
    /// window closing at `close` completes. `None` for a trace with no lock.
    /// A strict bound at `close` is only approached, so it stops the window.
    fn lock_against(&self, close: &Rational) -> Result<Option<bool>, Stop> {
        let Some((stamp, reached)) = self.trace.locked.as_ref() else {
            return Ok(None);
        };
        let order = self.number(|numbers| numbers.order(stamp, close))?;
        Ok(Some(order.is_lt() || (order.is_eq() && !reached)))
    }

    fn end_of_prefix(&self, origin: &Rational, horizon: &Rational) -> Result<Missed, Stop> {
        let Some(through) = self.trace.through.as_ref() else {
            return Ok(Missed::Open);
        };
        let closed = self.number(|numbers| {
            let remaining = numbers.sub(through, origin)?;
            numbers.holds(OrderingOperator::GreaterOrEqual, &remaining, horizon)
        })?;
        Ok(if closed { Missed::Closed } else { Missed::Open })
    }

    /// The represented position `position` and its stamp.
    fn represented(&self, position: TemporalPosition) -> Result<(usize, Rational), Stop> {
        let (index, stamp) = usize::try_from(position.index())
            .ok()
            .and_then(|index| Some((index, self.trace.stamps.get(index)?)))
            .ok_or_else(|| outside(position))?;
        Ok((index, self.number(|numbers| numbers.copy(stamp))?))
    }
}

fn outside(position: TemporalPosition) -> Stop {
    Stop::Refused(PositionRefusal::OutsideTrace { position }.into())
}

fn truth(truths: &[bool], image: usize) -> Result<bool, Stop> {
    truths.get(image).copied().ok_or_else(|| {
        outside(TemporalPosition::new(
            u64::try_from(image).unwrap_or(u64::MAX),
        ))
    })
}

fn settled(reading: Result<MeasureReading, Stop>) -> Result<MeasureReading, TemporalRefusal> {
    match reading {
        Ok(reading) => Ok(reading),
        Err(Stop::Incomplete(record)) => Ok(MeasureReading::Incomplete(record)),
        Err(Stop::Refused(refusal)) => Err(refusal),
    }
}

/// `elapsed from holds(A) until holds(B) within horizon`, read from the
/// activating position `activation`: the time from the first position at or
/// after it where `from` holds, however late, to the first position at or
/// after that where `until` holds, censored when the elapsed time passes
/// `horizon` first.
///
/// # Errors
///
/// A position the trace or a truth slice does not represent.
#[implements("FSpec-FR-407-AC-26")]
pub fn timed_elapsed(
    trace: &TimedTrace,
    activation: TemporalPosition,
    from: &[bool],
    until: &[bool],
    horizon: &Rational,
    ctx: &mut EvalContext<'_>,
) -> Result<MeasureReading, TemporalRefusal> {
    let mut reader = Reader { trace, ctx };
    settled((|| {
        let (mut start, _) = reader.represented(activation)?;
        // A lasso repeats its letters, so a predicate that holds at no
        // represented position from here on holds at none later.
        let reachable = trace
            .looping
            .as_ref()
            .map_or(start, |looping| start.max(looping.start))
            .saturating_add(trace.stamps.len());
        let started = loop {
            let Some((image, stamp)) = reader.at(start)? else {
                return Ok(MeasureReading::Pending);
            };
            if truth(from, image)? {
                break stamp;
            }
            start += 1;
            if trace.is_lasso() && start > reachable {
                return Ok(MeasureReading::NotActivated);
            }
        };
        Ok(match reader.first(start, &started, horizon, until)? {
            Ok((_, ended)) => {
                MeasureReading::Value(reader.number(|numbers| numbers.sub(&ended, &started))?)
            }
            Err(Missed::Closed) => MeasureReading::Censored,
            Err(Missed::Open) => MeasureReading::Pending,
        })
    })())
}

/// The positions a `steps` or `accumulate` measure runs between: the first
/// position of the window where `from` holds and the first position of the
/// window at or after it where `until` holds, or the reading where there are
/// not both.
fn between(
    reader: &mut Reader<'_, '_>,
    activation: TemporalPosition,
    from: &[bool],
    until: &[bool],
    horizon: &Rational,
) -> Result<Result<(usize, usize), MeasureReading>, Stop> {
    let (start, origin) = reader.represented(activation)?;
    let first = match reader.first(start, &origin, horizon, from)? {
        Ok((first, _)) => first,
        Err(Missed::Closed) => return Ok(Err(MeasureReading::NotActivated)),
        Err(Missed::Open) => return Ok(Err(MeasureReading::Pending)),
    };
    Ok(match reader.first(first, &origin, horizon, until)? {
        Ok((last, _)) => Ok((first, last)),
        Err(Missed::Closed) => Err(MeasureReading::Censored),
        Err(Missed::Open) => Err(MeasureReading::Pending),
    })
}

/// `steps from holds(A) until holds(B) within horizon` with a time horizon,
/// read from the activating position `activation`: the steps from the first
/// position of the window where `from` holds to the first position of the
/// window at or after it where `until` holds.
///
/// # Errors
///
/// As [`timed_elapsed`].
#[implements("FSpec-FR-407-AC-23")]
pub fn timed_steps(
    trace: &TimedTrace,
    activation: TemporalPosition,
    from: &[bool],
    until: &[bool],
    horizon: &Rational,
    ctx: &mut EvalContext<'_>,
) -> Result<MeasureReading, TemporalRefusal> {
    let mut reader = Reader { trace, ctx };
    settled((|| {
        Ok(
            match between(&mut reader, activation, from, until, horizon)? {
                Ok((first, last)) => {
                    let steps = u64::try_from(last - first).unwrap_or(u64::MAX);
                    MeasureReading::Value(reader.number(|numbers| numbers.from_count(steps))?)
                }
                Err(reading) => reading,
            },
        )
    })())
}

/// `accumulate R from holds(A) until holds(B) within horizon` with a time
/// horizon over a finite trace, between the positions [`timed_steps`] reads:
/// the sum of `rewards[k]`, `R` of the step into position `k`, over the
/// positions after the first up to the second.
///
/// # Errors
///
/// As [`timed_elapsed`], and a position `rewards` has no entry for.
#[implements("FSpec-FR-407-AC-23")]
pub fn timed_accumulate(
    trace: &TimedTrace,
    activation: TemporalPosition,
    from: &[bool],
    until: &[bool],
    rewards: &[Rational],
    horizon: &Rational,
    ctx: &mut EvalContext<'_>,
) -> Result<MeasureReading, TemporalRefusal> {
    let mut reader = Reader { trace, ctx };
    settled((|| {
        let (first, last) = match between(&mut reader, activation, from, until, horizon)? {
            Ok(positions) => positions,
            Err(reading) => return Ok(reading),
        };
        let mut sum = reader.number(|numbers| numbers.zero())?;
        for k in first + 1..=last {
            let reward = entry(rewards, k)?;
            sum = reader.number(|numbers| numbers.add(&sum, reward))?;
        }
        Ok(MeasureReading::Value(sum))
    })())
}

fn entry(values: &[Rational], k: usize) -> Result<&Rational, Stop> {
    values
        .get(k)
        .ok_or_else(|| outside(TemporalPosition::new(u64::try_from(k).unwrap_or(u64::MAX))))
}

/// How a fraction weighs the positions of its window.
#[derive(Clone, Copy)]
enum Weigh<'w> {
    /// Every position 1.
    Positions,
    /// Position `k` by the `k`th entry.
    Given(&'w [Rational]),
    /// Each position by the time the trace spends there within the window.
    Delay,
}

#[implements("FSpec-FR-407-AC-27")]
fn fraction(
    trace: &TimedTrace,
    activation: TemporalPosition,
    holds: &[bool],
    horizon: &Rational,
    weigh: Weigh<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<MeasureReading, TemporalRefusal> {
    let mut reader = Reader { trace, ctx };
    settled((|| {
        let (start, origin) = reader.represented(activation)?;
        let close = reader.number(|numbers| numbers.add(&origin, horizon))?;
        let zero = reader.number(|numbers| numbers.zero())?;
        let mut held = reader.number(|numbers| numbers.zero())?;
        let mut total = reader.number(|numbers| numbers.zero())?;
        let mut read = false;
        let mut k = start;
        loop {
            let Some((image, stamp)) = reader.at(k)? else {
                // A time-lock before the window completes counts 0, weighted
                // or not (FR-407-AC-27); one at or past its close leaves the
                // window as read.
                match reader.lock_against(&close)? {
                    Some(true) => return Ok(MeasureReading::Value(zero)),
                    Some(false) => break,
                    None => {}
                }
                if matches!(reader.end_of_prefix(&origin, horizon)?, Missed::Open) {
                    return Ok(MeasureReading::Pending);
                }
                break;
            };
            if reader.number(|numbers| numbers.holds(OrderingOperator::Greater, &stamp, &close))? {
                break;
            }
            read = true;
            let weight = match weigh {
                Weigh::Positions => reader.number(|numbers| numbers.one())?,
                Weigh::Given(weights) => {
                    let weight = entry(weights, k)?;
                    reader.number(|numbers| numbers.copy(weight))?
                }
                // The step that leaves the position lands at the next stamp;
                // one past the window, and an idle tail, give `close`.
                Weigh::Delay => {
                    let next = match reader.at(k + 1)? {
                        Some((_, next))
                            if reader.number(|numbers| {
                                numbers.holds(OrderingOperator::Less, &next, &close)
                            })? =>
                        {
                            next
                        }
                        Some(_) | None => reader.number(|numbers| numbers.copy(&close))?,
                    };
                    reader.number(|numbers| numbers.sub(&next, &stamp))?
                }
            };
            if truth(holds, image)? {
                held = reader.number(|numbers| numbers.add(&held, &weight))?;
            }
            total = reader.number(|numbers| numbers.add(&total, &weight))?;
            k += 1;
        }
        // The activating position is in its own window, so only a negative
        // horizon leaves the window empty.
        if !read {
            return Ok(MeasureReading::NotActivated);
        }
        Ok(reader
            .number(|numbers| numbers.div(&held, &total))?
            .map_or(MeasureReading::NoWeight, MeasureReading::Value))
    })())
}

/// `fraction holds(P) over [0, horizon]` with a time horizon, unweighted,
/// read from the activating position `activation`: the positions of the
/// window where `holds` holds over the positions of the window.
///
/// # Errors
///
/// As [`timed_elapsed`].
#[implements("FSpec-FR-407-AC-21")]
pub fn timed_fraction(
    trace: &TimedTrace,
    activation: TemporalPosition,
    holds: &[bool],
    horizon: &Rational,
    ctx: &mut EvalContext<'_>,
) -> Result<MeasureReading, TemporalRefusal> {
    fraction(trace, activation, holds, horizon, Weigh::Positions, ctx)
}

/// [`timed_fraction`] `weighted by R` over a finite trace: `weights[k]` is
/// `R` of the step that leaves position `k`, 0 where none does.
///
/// # Errors
///
/// As [`timed_elapsed`], and a position `weights` has no entry for.
#[implements("FSpec-FR-407-AC-22")]
pub fn timed_weighted_fraction(
    trace: &TimedTrace,
    activation: TemporalPosition,
    holds: &[bool],
    weights: &[Rational],
    horizon: &Rational,
    ctx: &mut EvalContext<'_>,
) -> Result<MeasureReading, TemporalRefusal> {
    fraction(
        trace,
        activation,
        holds,
        horizon,
        Weigh::Given(weights),
        ctx,
    )
}

/// [`timed_fraction`] `weighted by delay`: each position of the window
/// weighs the time to the next position, clipped to the window; the last
/// position of a complete trace weighs the time to the window's end.
///
/// # Errors
///
/// As [`timed_elapsed`].
#[implements("FSpec-FR-407-AC-20")]
pub fn timed_delay_fraction(
    trace: &TimedTrace,
    activation: TemporalPosition,
    holds: &[bool],
    horizon: &Rational,
    ctx: &mut EvalContext<'_>,
) -> Result<MeasureReading, TemporalRefusal> {
    fraction(trace, activation, holds, horizon, Weigh::Delay, ctx)
}
