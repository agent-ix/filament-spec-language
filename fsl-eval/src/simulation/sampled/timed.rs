// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-253/FR-254: exact conditioning of timed delay laws over enabled windows.

use std::cmp::Ordering;

use filament_checked::model::probabilistic::DelayDistribution;
use filament_exact::{Integer, Rational, Stop, StorageBox};
use filament_semantic_value::catalog::InternalFault;
use ix_trace_rs::implements;

use super::super::bounds::{exp_neg, ln, significant_floor, BoundsFailure};
use super::super::choice::{
    uniform_grid_value, weighted_choice_counted, ChoicePoint, WeightsRefusal,
};
use super::super::model::DelayInterval;
use super::held;
use crate::context::EvalContext;
use crate::temporal::Numbers;

/// Why a delay law has no supported draw in an enabled window.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TimedDelayRefusal {
    /// No support point or positive probability mass intersects the window.
    #[error("the delay distribution has no mass in its window")]
    NoMass,
    /// A uniform distribution over an unbounded window has no finite law.
    #[error("a uniform delay has an unbounded window")]
    UnboundedUniform,
    /// The requested uniform grid exponent is above the sampler's 256-bit
    /// draw domain.
    #[error("delay grid exponent {q} exceeds 256")]
    GridExponent {
        /// The refused exponent.
        q: u32,
    },
    /// An exponential delay's rounding up to the `2^-q` grid left its
    /// interval and the interval holds no multiple of `2^-q` (FSpec FR-420).
    #[error("the delay interval holds no multiple of the delay grid")]
    NoGridPoint,
    /// An exact-arithmetic invariant broke.
    #[error("internal fault: {0:?}")]
    Internal(InternalFault),
    /// The draw stopped under its bounds before it settled.
    #[error("the delay draw stopped: {0:?}")]
    Stopped(Stop),
}

impl From<InternalFault> for TimedDelayRefusal {
    fn from(fault: InternalFault) -> Self {
        Self::Internal(fault)
    }
}

impl From<Stop> for TimedDelayRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<BoundsFailure> for TimedDelayRefusal {
    fn from(failure: BoundsFailure) -> Self {
        match failure {
            BoundsFailure::Fault(fault) => Self::Internal(fault),
            BoundsFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// One delay drawn from a law, and what drawing it used.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedDelayDraw {
    /// The drawn delay.
    pub delay: StorageBox<Rational>,
    /// The probability of this draw: a discrete delay's weight over the
    /// enabled weights, `1/n` over `n` points, `2^-q` on the grid, and 1
    /// where the delay is determined.
    pub probability: StorageBox<Rational>,
    /// Whether the draw used the sampler choice it was given, so the next
    /// draw or tie-break takes the next choice index.
    pub consumed_choice: bool,
}

impl TimedDelayDraw {
    /// A delay the law and the windows determine, with no choice.
    fn determined(delay: Rational, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        Ok(Self {
            delay: held(delay, ctx)?,
            probability: held(Numbers::of(ctx).one()?, ctx)?,
            consumed_choice: false,
        })
    }

    /// A delay taken from the grid value of one choice. At `q = 0` the grid
    /// is the one value 0 and no choice is used.
    fn on_grid(delay: Rational, q: u32, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        Ok(Self {
            delay: held(delay, ctx)?,
            probability: held(grid_step(q, 0, &Numbers::of(ctx))?, ctx)?,
            consumed_choice: q > 0,
        })
    }
}

/// `2^-(q + extra)`, the spacing of the delay grid of `q` refined `extra`
/// times. Callers reach it only after [`grid`] admitted `q`, so the doubling
/// runs at most 257 times.
fn grid_step(q: u32, extra: u32, numbers: &Numbers<'_>) -> Result<Rational, Stop> {
    let mut power = Integer::one();
    for _ in 0..q.saturating_add(extra) {
        power = numbers.integer_add(&power, &power)?;
    }
    numbers.ratio(&Integer::one(), &power)
}

/// Draw one exact delay from `distribution` conditioned on the union of
/// `windows`, using `at` as its one sampler choice (FR-253/FR-254). The
/// delay returned is always one the windows include.
///
/// # Errors
///
/// A [`TimedDelayRefusal`] where the law has no supported draw in the
/// windows; [`TimedDelayRefusal::Stopped`] where the exact arithmetic stops
/// under the bounds of `ctx`.
#[implements("FSpec-FR-420-AC-2")]
pub fn draw_timed_delay(
    distribution: &DelayDistribution,
    windows: &[DelayInterval],
    at: ChoicePoint,
    q: u32,
    ctx: &EvalContext<'_>,
) -> Result<TimedDelayDraw, TimedDelayRefusal> {
    let numbers = Numbers::of(ctx);
    match distribution {
        DelayDistribution::Discrete(support) => {
            let mut delays = Vec::new();
            let mut weights = Vec::new();
            for (delay, weight) in support {
                let mut enabled = false;
                for window in windows {
                    if window.contains(delay, ctx)? {
                        enabled = true;
                        break;
                    }
                }
                if enabled {
                    delays.push(delay);
                    weights.push(numbers.copy(weight)?);
                }
            }
            draw_listed(&delays, &weights, at, ctx)
        }
        DelayDistribution::Uniform => draw_uniform(&ranges(windows, None, ctx)?, at, q, ctx),
        DelayDistribution::UniformRange { lower, upper } => {
            let ranges = ranges(windows, Some((lower, upper)), ctx)?;
            // A law over `[a, b]` with `a < b` has no mass on points alone.
            if numbers.order(lower, upper)? == Ordering::Less && !any_length(&ranges, ctx)? {
                return Err(TimedDelayRefusal::NoMass);
            }
            draw_uniform(&ranges, at, q, ctx)
        }
        DelayDistribution::Exponential { rate } => {
            let ranges = ranges(windows, None, ctx)?;
            let u = grid(at, q, ctx)?;
            let delay = conditioned_exponential(rate, &ranges, &u, q, ctx)?;
            Ok(TimedDelayDraw::on_grid(delay, q, ctx)?)
        }
    }
}

/// Whether any of `ranges` has positive length.
fn any_length(ranges: &[DelayInterval], ctx: &EvalContext<'_>) -> Result<bool, Stop> {
    for range in ranges {
        if range.has_length(ctx)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Draw one of finitely many `delays` by exact `weights`; one delay uses no
/// choice.
fn draw_listed(
    delays: &[&Rational],
    weights: &[Rational],
    at: ChoicePoint,
    ctx: &EvalContext<'_>,
) -> Result<TimedDelayDraw, TimedDelayRefusal> {
    let numbers = Numbers::of(ctx);
    if let [delay] = delays {
        return Ok(TimedDelayDraw::determined(numbers.copy(delay)?, ctx)?);
    }
    if delays.is_empty() {
        return Err(TimedDelayRefusal::NoMass);
    }
    let (selected, _) = weighted_choice_counted(at, weights, ctx.bounds(), ctx.builder());
    let index = selected.map_err(|refusal| match refusal {
        WeightsRefusal::Stopped(stop) => TimedDelayRefusal::Stopped(stop),
        _ => TimedDelayRefusal::NoMass,
    })?;
    let (Some(delay), Some(weight)) = (delays.get(index), weights.get(index)) else {
        return Err(TimedDelayRefusal::NoMass);
    };
    let mut total = numbers.zero()?;
    for weight in weights {
        total = numbers.add(&total, weight)?;
    }
    let probability = numbers
        .div(weight, &total)?
        .ok_or(TimedDelayRefusal::NoMass)?;
    Ok(TimedDelayDraw {
        delay: held(numbers.copy(delay)?, ctx)?,
        probability: held(probability, ctx)?,
        consumed_choice: true,
    })
}

/// The delays of `windows`, within `clip` where the law has a support, as
/// disjoint intervals in time order.
fn ranges(
    windows: &[DelayInterval],
    clip: Option<(&Rational, &Rational)>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<DelayInterval>, TimedDelayRefusal> {
    let clip = match clip {
        Some((lower, upper)) => Some(DelayInterval::closed(lower, upper, ctx)?),
        None => None,
    };
    let mut ranges = Vec::with_capacity(windows.len());
    for window in windows {
        let range = match &clip {
            Some(clip) => window.meet(clip, ctx)?,
            None => window.clone(),
        };
        if !range.is_empty(ctx)? {
            ranges.push(range);
        }
    }
    if ranges.is_empty() {
        Err(TimedDelayRefusal::NoMass)
    } else {
        Ok(DelayInterval::union(ranges, ctx)?)
    }
}

/// `delay`, or where it is at or past an excluded end of `range`, the delay
/// `2^-(q+1)` of the range's length inside that end (`unbounded` stands for
/// the length of an unbounded range). An included end is kept.
fn inside(
    delay: Rational,
    range: &DelayInterval,
    q: u32,
    unbounded: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<Rational, Stop> {
    let numbers = Numbers::of(ctx);
    let (lower, lower_closed) = range.lower();
    let upper = range.upper();
    let length = match upper {
        Some((upper, _)) => numbers.sub(upper, lower)?,
        None => numbers.copy(unbounded)?,
    };
    let step = numbers.mul(&length, &grid_step(q, 1, &numbers)?)?;
    if numbers.order(&delay, lower)? != Ordering::Greater {
        return if lower_closed {
            numbers.copy(lower)
        } else {
            numbers.add(lower, &step)
        };
    }
    match upper {
        Some((upper, closed)) if numbers.order(&delay, upper)? != Ordering::Less => {
            if closed {
                numbers.copy(upper)
            } else {
                numbers.sub(upper, &step)
            }
        }
        _ => Ok(delay),
    }
}

/// The greatest multiple of `step` that is at most `value`, and whether
/// `value` is itself that multiple.
fn grid_floor(
    value: &Rational,
    step: &Rational,
    numbers: &Numbers<'_>,
) -> Result<(Rational, bool), TimedDelayRefusal> {
    let scaled = numbers.div(value, step)?.ok_or(GRID_DIVISOR)?;
    let (index, remainder) = numbers.floor_divide(scaled.numerator(), scaled.denominator())?;
    let point = numbers.mul(&numbers.rational(&index)?, step)?;
    Ok((point, remainder.is_zero()))
}

const GRID_DIVISOR: InternalFault = InternalFault::new("timed-delay", "nonzero-grid-divisor");

/// `delay` of an exponential law, which `inside` has moved into `range`,
/// rounded up to a multiple of `2^-q`. A result outside `range` becomes the
/// greatest multiple of `2^-q` inside it, and a range with none refuses
/// (FSpec FR-420 "Delay from the grid value").
#[implements("FSpec-FR-420-AC-17", "FSpec-FR-420-AC-18")]
fn on_grid(
    delay: Rational,
    range: &DelayInterval,
    q: u32,
    ctx: &EvalContext<'_>,
) -> Result<Rational, TimedDelayRefusal> {
    let numbers = Numbers::of(ctx);
    let step = grid_step(q, 0, &numbers)?;
    let (floor, exact) = grid_floor(&delay, &step, &numbers)?;
    let rounded = if exact {
        floor
    } else {
        numbers.add(&floor, &step)?
    };
    let Some((upper, closed)) = range.upper() else {
        return Ok(rounded);
    };
    match numbers.order(&rounded, upper)? {
        Ordering::Less => return Ok(rounded),
        Ordering::Equal if closed => return Ok(rounded),
        Ordering::Equal | Ordering::Greater => {}
    }
    // The greatest multiple at or below the upper end, below it if excluded.
    let (floor, exact) = grid_floor(upper, &step, &numbers)?;
    let point = if exact && !closed {
        numbers.sub(&floor, &step)?
    } else {
        floor
    };
    let (lower, lower_closed) = range.lower();
    match numbers.order(&point, lower)? {
        Ordering::Greater => Ok(point),
        Ordering::Equal if lower_closed => Ok(point),
        Ordering::Equal | Ordering::Less => Err(TimedDelayRefusal::NoGridPoint),
    }
}

fn draw_uniform(
    ranges: &[DelayInterval],
    at: ChoicePoint,
    q: u32,
    ctx: &EvalContext<'_>,
) -> Result<TimedDelayDraw, TimedDelayRefusal> {
    if ranges.iter().any(|range| range.upper().is_none()) {
        return Err(TimedDelayRefusal::UnboundedUniform);
    }
    if any_length(ranges, ctx)? {
        let u = grid(at, q, ctx)?;
        let delay = conditioned_uniform(ranges, &u, q, ctx)?;
        return Ok(TimedDelayDraw::on_grid(delay, q, ctx)?);
    }
    // A set of zero length is uniform over its points.
    let numbers = Numbers::of(ctx);
    let points: Vec<_> = ranges.iter().map(|range| range.lower().0).collect();
    let mut weights = Vec::with_capacity(points.len());
    for _ in &points {
        weights.push(numbers.one()?);
    }
    draw_listed(&points, &weights, at, ctx)
}

/// The uniform law over the bounded `ranges` at the grid value `u` in
/// `[0, 1)`: uniform in length, so a point beside an interval has no mass.
#[implements("FSpec-FR-420-AC-2")]
fn conditioned_uniform(
    ranges: &[DelayInterval],
    u: &Rational,
    q: u32,
    ctx: &EvalContext<'_>,
) -> Result<Rational, TimedDelayRefusal> {
    let numbers = Numbers::of(ctx);
    let mut long = Vec::with_capacity(ranges.len());
    for range in ranges {
        if !range.has_length(ctx)? {
            continue;
        }
        if let Some((upper, _)) = range.upper() {
            long.push((range, numbers.sub(upper, range.lower().0)?));
        }
    }
    let zero = numbers.zero()?;
    let mut total = numbers.zero()?;
    for (_, length) in &long {
        total = numbers.add(&total, length)?;
    }
    let mut remaining = numbers.mul(&total, u)?;
    for (range, length) in long {
        if numbers.order(&remaining, &length)? != Ordering::Greater {
            let delay = numbers.add(range.lower().0, &remaining)?;
            return Ok(inside(delay, range, q, &zero, ctx)?);
        }
        remaining = numbers.sub(&remaining, &length)?;
    }
    Err(TimedDelayRefusal::NoMass)
}

fn grid(at: ChoicePoint, q: u32, ctx: &EvalContext<'_>) -> Result<Rational, TimedDelayRefusal> {
    uniform_grid_value(at, q, ctx.bounds(), ctx.builder())?
        .ok_or(TimedDelayRefusal::GridExponent { q })
}

/// The significant bits a conditioned survival value keeps, rounded down so
/// the delay rounds up. Its relative error `2^-95` is below FSpec FR-408's
/// `2^-64`.
const SURVIVAL_BITS: u64 = 96;

/// The exponential law of `rate` conditioned on the union of `ranges` (in
/// time order), at the grid value `u` in `[0, 1)`: the delay whose
/// conditional probability below it is `u` (FSpec FR-420).
///
/// Survival is measured from the first interval of positive length, so the
/// law is read the same however late the window starts. An interval from
/// `a` to `b` has mass `E(a) - E(b)` with `E(t) = e^-(rate · (t - first))`.
#[implements("FSpec-FR-420-AC-2")]
fn conditioned_exponential(
    rate: &Rational,
    ranges: &[DelayInterval],
    u: &Rational,
    q: u32,
    ctx: &EvalContext<'_>,
) -> Result<Rational, TimedDelayRefusal> {
    let numbers = Numbers::of(ctx);
    // A continuous law has no mass on points.
    let mut long = Vec::with_capacity(ranges.len());
    for range in ranges {
        if range.has_length(ctx)? {
            long.push(range);
        }
    }
    let Some(first) = long.first().map(|range| range.lower().0) else {
        return Err(TimedDelayRefusal::NoMass);
    };
    let one = numbers.one()?;
    let zero = numbers.zero()?;
    let unbounded = numbers.div(&one, rate)?.ok_or(TimedDelayRefusal::NoMass)?;
    let survival = |at: &Rational| -> Result<StorageBox<Rational>, TimedDelayRefusal> {
        let elapsed = numbers.sub(at, first)?;
        Ok(exp_neg(&numbers.mul(rate, &elapsed)?, ctx.bounds(), ctx.builder())?.lower)
    };
    let mut intervals = Vec::with_capacity(long.len());
    let mut total = numbers.zero()?;
    for range in long {
        let from = survival(range.lower().0)?;
        let to = match range.upper() {
            Some((upper, _)) => survival(upper)?,
            None => held(numbers.zero()?, ctx)?,
        };
        total = numbers.add(&total, &numbers.sub(&from, &to)?)?;
        intervals.push((range, from, to));
    }
    // A single unbounded interval needs no exponential: its survival value
    // is exactly `1 - u`.
    let exact = intervals.len() == 1 && intervals[0].0.upper().is_none();
    let mut remaining = numbers.mul(&total, u)?;
    let last = intervals.len() - 1;
    for (index, (range, from, to)) in intervals.into_iter().enumerate() {
        let mass = numbers.sub(&from, &to)?;
        if numbers.order(&remaining, &mass)? == Ordering::Greater && index < last {
            remaining = numbers.sub(&remaining, &mass)?;
            continue;
        }
        let mut value = numbers.sub(&from, &remaining)?;
        if numbers.order(&value, &zero)? != Ordering::Greater {
            // Only a bounded interval's far end is left within the precision.
            let (upper, _) = range.upper().ok_or(TimedDelayRefusal::NoMass)?;
            let end = inside(numbers.copy(upper)?, range, q, &unbounded, ctx)?;
            return on_grid(end, range, q, ctx);
        }
        if !exact {
            value = significant_floor(&value, SURVIVAL_BITS, ctx.bounds(), ctx.builder())?;
        }
        let inverse = numbers
            .div(&one, &value)?
            .ok_or(TimedDelayRefusal::NoMass)?;
        let elapsed = ln(&inverse, ctx.bounds(), ctx.builder())?.upper;
        let elapsed = numbers
            .div(&elapsed, rate)?
            .ok_or(TimedDelayRefusal::NoMass)?;
        let delay = numbers.add(first, &elapsed)?;
        return on_grid(inside(delay, range, q, &unbounded, ctx)?, range, q, ctx);
    }
    Err(TimedDelayRefusal::NoMass)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    use crate::simulation::test_route::with_ctx;

    fn exact(numerator: i64, denominator: i64, ctx: &EvalContext<'_>) -> Rational {
        Numbers::of(ctx)
            .ratio(&Integer::from(numerator), &Integer::from(denominator))
            .expect("a small rational fits the test bounds")
    }

    fn held_exact(numerator: i64, denominator: i64, ctx: &EvalContext<'_>) -> StorageBox<Rational> {
        held(exact(numerator, denominator, ctx), ctx).expect("the test route holds one rational")
    }

    fn closed(lower: i64, upper: i64, ctx: &EvalContext<'_>) -> DelayInterval {
        DelayInterval::closed(&exact(lower, 1, ctx), &exact(upper, 1, ctx), ctx)
            .expect("ample bounds")
    }

    /// From `lower` to `upper`, each a fraction with its closedness flag.
    fn span(
        lower: ((i64, i64), bool),
        upper: Option<((i64, i64), bool)>,
        ctx: &EvalContext<'_>,
    ) -> DelayInterval {
        DelayInterval::between(
            (held_exact(lower.0 .0, lower.0 .1, ctx), lower.1),
            upper.map(|((numerator, denominator), closed)| {
                (held_exact(numerator, denominator, ctx), closed)
            }),
        )
    }

    /// From `lower` to `upper`, each end as its flag says.
    fn range(lower: (i64, bool), upper: (i64, bool), ctx: &EvalContext<'_>) -> DelayInterval {
        span(((lower.0, 1), lower.1), Some(((upper.0, 1), upper.1)), ctx)
    }

    fn from(lower: i64, closed: bool, ctx: &EvalContext<'_>) -> DelayInterval {
        span(((lower, 1), closed), None, ctx)
    }

    /// The delay of rate 1 at `u`, checked to lie in `[low, high]`, each a
    /// count of ten-millionths or millionths over `scale`.
    fn within(
        ranges: &[DelayInterval],
        u: &Rational,
        (low, high, scale): (i64, i64, i64),
        ctx: &EvalContext<'_>,
    ) {
        let delay =
            conditioned_exponential(&exact(1, 1, ctx), ranges, u, 64, ctx).expect("a delay");
        let numbers = Numbers::of(ctx);
        assert!(
            numbers
                .order(&delay, &exact(low, scale, ctx))
                .expect("ample bounds")
                != Ordering::Less
                && numbers
                    .order(&delay, &exact(high, scale, ctx))
                    .expect("ample bounds")
                    != Ordering::Greater,
            "{delay:?} is outside [{low}, {high}] / {scale}"
        );
    }

    #[trace("FSpec-FR-420-AC-2")]
    #[test]
    fn an_exponential_delay_is_the_inverse_of_the_law_conditioned_on_the_window() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            // Over [0, 1] at u = 1/2: -ln((1 + e^-1) / 2) = 0.37988549304...
            let bounded = [closed(0, 1, ctx)];
            within(
                &bounded,
                &exact(1, 2, ctx),
                (3_798_854, 3_798_855, 10_000_000),
                ctx,
            );
            // Over [0, 1] and [2, 3] at u = 15/16: the mass is
            // (1 - e^-1) + (e^-2 - e^-3) = 0.71766877369..., and the survival
            // value e^-2 - (u · mass - (1 - e^-1)) = 0.09464136672..., whose
            // -ln is 2.35766062...
            let split = [closed(0, 1, ctx), closed(2, 3, ctx)];
            within(
                &split,
                &exact(15, 16, ctx),
                (2_357_660, 2_357_662, 1_000_000),
                ctx,
            );
            // Over [0, inf) at u = 1 - 2^-20: 20 ln 2 = 13.86294361119...
            let unbounded = [from(0, true, ctx)];
            within(
                &unbounded,
                &exact(1_048_575, 1_048_576, ctx),
                (13_862_943, 13_862_944, 1_000_000),
                ctx,
            );
            // A window that starts later shifts the same law: 5 + 0.379885...
            let late = [closed(5, 6, ctx)];
            within(
                &late,
                &exact(1, 2, ctx),
                (53_798_854, 53_798_855, 10_000_000),
                ctx,
            );
        });
    }

    #[trace("FSpec-FR-420-AC-2")]
    #[test]
    fn a_union_counts_each_instant_once_and_keeps_excluded_ones_excluded() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            let union = |intervals| DelayInterval::union(intervals, ctx).expect("ample bounds");
            let closed = |lower, upper| closed(lower, upper, ctx);
            let range = |lower, upper| range(lower, upper, ctx);
            assert_eq!(
                union(vec![closed(4, 5), closed(0, 2), closed(0, 1), closed(2, 3)]),
                vec![closed(0, 3), closed(4, 5)]
            );
            assert_eq!(
                union(vec![from(1, true, ctx), closed(0, 2), closed(3, 4)]),
                vec![from(0, true, ctx)]
            );
            // [0, 1) and (1, 2] both exclude 1; either including it joins them.
            let below = range((0, true), (1, false));
            let above = range((1, false), (2, true));
            assert_eq!(
                union(vec![above.clone(), below.clone()]),
                vec![below.clone(), above.clone()]
            );
            assert_eq!(union(vec![closed(0, 1), above]), vec![closed(0, 2)]);
            assert_eq!(union(vec![below, closed(1, 2)]), vec![closed(0, 2)]);
            // (0, 2] and [0, 1] include 0.
            assert_eq!(
                union(vec![range((0, false), (2, true)), closed(0, 1)]),
                vec![closed(0, 2)]
            );
        });
    }

    /// The one sampler choice at `q = 0` takes `u = 0`.
    fn draw_at_zero(
        distribution: &DelayDistribution,
        window: DelayInterval,
        ctx: &EvalContext<'_>,
    ) -> Result<StorageBox<Rational>, TimedDelayRefusal> {
        let at = ChoicePoint {
            seed: 7,
            trace: 0,
            step: 0,
            choice: 0,
        };
        draw_timed_delay(distribution, &[window], at, 0, ctx).map(|draw| draw.delay)
    }

    fn uniform_range(lower: i64, upper: i64, ctx: &EvalContext<'_>) -> DelayDistribution {
        DelayDistribution::UniformRange {
            lower: exact(lower, 1, ctx),
            upper: exact(upper, 1, ctx),
        }
    }

    fn exponential(rate: i64, ctx: &EvalContext<'_>) -> DelayDistribution {
        DelayDistribution::Exponential {
            rate: exact(rate, 1, ctx),
        }
    }

    #[trace("FSpec-FR-420-AC-2")]
    #[test]
    fn a_law_with_no_mass_in_the_window_draws_nothing() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            let two_to_six = uniform_range(2, 6, ctx);
            // [0, 2) excludes 2; [0, 2] meets [2, 6] in one point of no mass.
            for window in [range((0, true), (2, false), ctx), closed(0, 2, ctx)] {
                assert_eq!(
                    draw_at_zero(&two_to_six, window, ctx),
                    Err(TimedDelayRefusal::NoMass)
                );
            }
            let at_two = uniform_range(2, 2, ctx);
            assert_eq!(
                draw_at_zero(&at_two, closed(0, 2, ctx), ctx),
                Ok(held_exact(2, 1, ctx))
            );
            assert_eq!(
                draw_at_zero(&at_two, range((0, true), (2, false), ctx), ctx),
                Err(TimedDelayRefusal::NoMass)
            );
            // A window that is one point is uniform over that point.
            assert_eq!(
                draw_at_zero(&DelayDistribution::Uniform, closed(2, 2, ctx), ctx),
                Ok(held_exact(2, 1, ctx))
            );
        });
    }

    #[trace("FSpec-FR-420-AC-2")]
    #[test]
    fn a_draw_reports_its_probability_and_whether_it_used_its_choice() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            let at = ChoicePoint {
                seed: 7,
                trace: 0,
                step: 0,
                choice: 0,
            };
            let draw = |distribution: &DelayDistribution, windows: &[DelayInterval], q| {
                let drawn = draw_timed_delay(distribution, windows, at, q, ctx).expect("a draw");
                (drawn.probability, drawn.consumed_choice)
            };
            let closed = |lower, upper| closed(lower, upper, ctx);
            let two_points = [closed(1, 1), closed(3, 3)];
            let three_points = [closed(1, 1), closed(3, 3), closed(5, 5)];
            let at_two = uniform_range(2, 2, ctx);
            let ratio = |numerator, denominator| held_exact(numerator, denominator, ctx);
            for q in [0, 8] {
                // Uniform over finitely many points, at any grid.
                assert_eq!(
                    draw(&DelayDistribution::Uniform, &two_points, q),
                    (ratio(1, 2), true)
                );
                assert_eq!(
                    draw(&DelayDistribution::Uniform, &three_points, q),
                    (ratio(1, 3), true)
                );
                // One delay is determined, however long the window.
                assert_eq!(draw(&at_two, &[closed(0, 4)], q), (ratio(1, 1), false));
                assert_eq!(
                    draw(&DelayDistribution::Uniform, &[closed(2, 2)], q),
                    (ratio(1, 1), false)
                );
            }
            for law in [DelayDistribution::Uniform, exponential(1, ctx)] {
                assert_eq!(draw(&law, &[closed(0, 4)], 0), (ratio(1, 1), false));
                assert_eq!(draw(&law, &[closed(0, 4)], 8), (ratio(1, 256), true));
            }
        });
    }

    #[trace("FSpec-FR-420-AC-2", "FSpec-FR-420-AC-16")]
    #[test]
    fn an_excluded_end_is_never_drawn() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            // (2, 4] at u = 0, q = 0: half the length inside the open end.
            let open = range((2, false), (4, true), ctx);
            assert_eq!(
                draw_at_zero(&DelayDistribution::Uniform, open, ctx),
                Ok(held_exact(3, 1, ctx))
            );
            // An included lower end is drawn.
            assert_eq!(
                draw_at_zero(&DelayDistribution::Uniform, closed(2, 4, ctx), ctx),
                Ok(held_exact(2, 1, ctx))
            );
            // [0, 1) and [2, 3] at u = 1/2 is the boundary at length 1: the
            // open end 1 is not drawn, but 1 - 1/4 at q = 1.
            let split = [range((0, true), (1, false), ctx), closed(2, 3, ctx)];
            assert_eq!(
                conditioned_uniform(&split, &exact(1, 2, ctx), 1, ctx),
                Ok(exact(3, 4, ctx))
            );
            // The same boundary at an included end is drawn.
            let split = [closed(0, 1, ctx), closed(2, 3, ctx)];
            assert_eq!(
                conditioned_uniform(&split, &exact(1, 2, ctx), 1, ctx),
                Ok(exact(1, 1, ctx))
            );
            // A point beside an interval has no mass.
            let beside = [closed(0, 0, ctx), closed(2, 3, ctx)];
            assert_eq!(
                conditioned_uniform(&beside, &exact(0, 1, ctx), 1, ctx),
                Ok(exact(2, 1, ctx))
            );
        });
    }

    #[trace("FSpec-FR-420-AC-16")]
    #[test]
    fn a_quantile_on_an_excluded_end_moves_in_by_two_to_the_minus_q_plus_one() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            // (2, 4] at u = 0, q = 2: the raw delay 2 is excluded, so the
            // delay is 2 + (4 - 2) / 2^(2+1) = 2 + 2/8 = 9/4.
            let open = range((2, false), (4, true), ctx);
            let drawn = conditioned_uniform(&[open], &exact(0, 1, ctx), 2, ctx).expect("a draw");
            assert_eq!(drawn, exact(9, 4, ctx));
        });
    }

    #[trace("FSpec-FR-420-AC-2")]
    #[trace("FSpec-FR-420-AC-17")]
    #[test]
    fn an_exponential_delay_moves_inside_the_window_then_rounds_up_to_the_grid() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            // (2, inf) at rate 2, u = 0, q = 0: the raw delay 2 is excluded,
            // so it moves to 2 + (1/2) / 2^(0+1) = 9/4, which rounds up to the
            // multiple of 2^0, 3.
            assert_eq!(
                draw_at_zero(&exponential(2, ctx), from(2, false, ctx), ctx),
                Ok(held_exact(3, 1, ctx))
            );
            // (2, 4] at rate 1, q = 0: 2 + 2/2 = 3, already a multiple.
            assert_eq!(
                draw_at_zero(&exponential(1, ctx), range((2, false), (4, true), ctx), ctx),
                Ok(held_exact(3, 1, ctx))
            );
            // A uniform delay is never rounded: (2, 5/2] at u = 0 is
            // 2 + (1/2) / 2 = 9/4, off the grid of 2^0.
            let open = span(((2, 1), false), Some(((5, 2), true)), ctx);
            assert_eq!(
                draw_at_zero(&DelayDistribution::Uniform, open, ctx),
                Ok(held_exact(9, 4, ctx))
            );
        });
    }

    #[trace("FSpec-FR-420-AC-18")]
    #[test]
    fn an_exponential_delay_with_no_grid_point_in_its_interval_has_no_draw() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            // [1/2, 3/4] at q = 0: the raw delay 1/2 rounds up to 1, outside,
            // and no multiple of 1 lies in the interval.
            let narrow = span(((1, 2), true), Some(((3, 4), true)), ctx);
            assert_eq!(
                draw_at_zero(&exponential(1, ctx), narrow, ctx),
                Err(TimedDelayRefusal::NoGridPoint)
            );
            // (2, 5/2] at q = 0: 2 + (1/2) / 2 = 9/4 rounds up to 3, outside,
            // and 2 is excluded, so there is none.
            let open = span(((2, 1), false), Some(((5, 2), true)), ctx);
            assert_eq!(
                draw_at_zero(&exponential(1, ctx), open, ctx),
                Err(TimedDelayRefusal::NoGridPoint)
            );
        });
    }

    #[trace("FSpec-FR-420-AC-18")]
    #[test]
    fn an_exponential_delay_rounded_out_of_its_interval_is_the_last_grid_point_inside() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            let one = exact(1, 1, ctx);
            // (1, 9/4] at rate 1, q = 1 (grid 1/2), u = 1 - 2^-20: the
            // quantile is just below 9/4 and above 2, so it rounds up to 5/2,
            // outside; the largest multiple of 1/2 in the interval is 2.
            let u = exact(1_048_575, 1_048_576, ctx);
            let window = span(((1, 1), false), Some(((9, 4), true)), ctx);
            assert_eq!(
                conditioned_exponential(&one, &[window], &u, 1, ctx),
                Ok(exact(2, 1, ctx))
            );
            // The same window with an open upper end 9/4 gives the same 2.
            let window = span(((1, 1), false), Some(((9, 4), false)), ctx);
            assert_eq!(
                conditioned_exponential(&one, &[window], &u, 1, ctx),
                Ok(exact(2, 1, ctx))
            );
            // (1, 2) at q = 1: 2 is excluded, so the last multiple inside is
            // 3/2 when the quantile is above it.
            let window = span(((1, 1), false), Some(((2, 1), false)), ctx);
            assert_eq!(
                conditioned_exponential(&one, &[window], &u, 1, ctx),
                Ok(exact(3, 2, ctx))
            );
        });
    }

    #[test]
    fn an_exponential_law_has_no_mass_on_points() {
        with_ctx(|ctx| {
            let ctx = &*ctx;
            assert_eq!(
                conditioned_exponential(
                    &exact(1, 1, ctx),
                    &[closed(1, 1, ctx)],
                    &exact(1, 2, ctx),
                    64,
                    ctx
                ),
                Err(TimedDelayRefusal::NoMass)
            );
        });
    }
}
