// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-408's fixed-sample (Okamoto) and sequential (SPRT) methods over
//! one test's `α'`, `β'` and the claim's `ι` (ADR-024 ST-4, ST-5, ST-9), in
//! exact rationals with every rounding outward, toward undecided.

use filament_exact::{CancelCause, Integer, Rational, Stop, StorageBox};
use filament_semantic_value::catalog::InternalFault;
use fsl_replay_base::model_check::bound::verdict::{Decision, UndecidedCause};
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{One, ToPrimitive, Zero};

use super::bounds::{ln, quotient, BoundsFailure, StoredBounds};
use super::claim::{ClaimBound, Comparison};
use super::numbers::Numbers;

const BINOMIAL_SCALE: InternalFault = InternalFault::new("statistical-binomial", "positive-scale");
const BINOMIAL_DENOMINATOR: InternalFault =
    InternalFault::new("statistical-binomial", "positive-denominator");
const BINOMIAL_MODE: InternalFault = InternalFault::new("statistical-binomial", "mode-in-range");

/// Why an exact Clopper–Pearson tail computation stopped.
#[derive(Debug)]
pub(crate) enum TailStop {
    /// The run's cancellation or deadline was observed during the tail. A
    /// stop is never a verdict (FSpec FR-408-AC-8).
    Cancelled(CancelCause),
    /// The kernel refused a value or storage bound, or failed physically: a
    /// stop with no decision (FSpec FR-408-AC-8).
    Kernel(Stop),
    /// An invariant of the computation broke.
    Fault(InternalFault),
}

impl From<InternalFault> for TailStop {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for TailStop {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Cancelled { cause } => Self::Cancelled(cause),
            other => Self::Kernel(other),
        }
    }
}

impl From<BoundsFailure> for TailStop {
    fn from(failure: BoundsFailure) -> Self {
        match failure {
            BoundsFailure::Fault(fault) => Self::Fault(fault),
            BoundsFailure::Stopped(stop) => stop.into(),
        }
    }
}

/// Decide `bound` over the interval `[estimate − half_width, estimate +
/// half_width]` (ADR-024 ST-4): a `>= θ` bound accepts when the interval
/// lies at or above `θ` and rejects when it lies below; a `<= θ` bound is
/// symmetric; the strict `< θ` bound accepts only when the interval lies
/// strictly below `θ` and rejects as `<= θ` does. Anything else is
/// undecided.
///
/// # Errors
///
/// The kernel stop of the arithmetic or the ordering.
pub(crate) fn interval_decision(
    bound: &ClaimBound,
    estimate: &Rational,
    half_width: &Rational,
    n: &Numbers<'_>,
) -> Result<(Decision, (Rational, Rational)), Stop> {
    let lower = n.sub(estimate, half_width)?;
    let upper = n.add(estimate, half_width)?;
    let theta: &Rational = &bound.threshold;
    let (accepted, rejected) = match bound.comparison {
        Comparison::AtLeast => (n.ge(&lower, theta)?, n.lt(&upper, theta)?),
        Comparison::AtMost => (n.le(&upper, theta)?, n.gt(&lower, theta)?),
        Comparison::Below => (n.lt(&upper, theta)?, n.gt(&lower, theta)?),
    };
    let decision = if accepted {
        Decision::Accepted
    } else if rejected {
        Decision::Rejected
    } else {
        Decision::Undecided(UndecidedCause::IndifferenceRegion)
    };
    Ok((decision, (lower, upper)))
}

/// Okamoto's sample count `N = ⌈ln(1 / min(α', β')) / (2 ι²)⌉`, with the
/// upper bound of the logarithm, rounded up.
///
/// # Errors
///
/// A broken invariant, or the kernel stop of the arithmetic.
pub(crate) fn okamoto_sample_count(
    alpha: &Rational,
    beta: &Rational,
    iota: &Rational,
    n: &Numbers<'_>,
) -> Result<Integer, BoundsFailure> {
    let least = n.least(alpha, beta)?;
    let log = ln(&quotient(&n.int(1)?, least, n)?, n.bounds(), n.storage())?.upper;
    let denominator = n.mul(&n.int(2)?, &n.mul(iota, iota)?)?;
    Ok(n.ceiling(&quotient(&log, &denominator, n)?)?)
}

/// The Clopper–Pearson method uses Okamoto's fixed sample count (ADR-024
/// ST-11).
///
/// # Errors
///
/// A broken invariant, or the kernel stop of the arithmetic.
pub(crate) fn clopper_pearson_sample_count(
    alpha: &Rational,
    beta: &Rational,
    iota: &Rational,
    n: &Numbers<'_>,
) -> Result<Integer, BoundsFailure> {
    okamoto_sample_count(alpha, beta, iota, n)
}

/// A fixed-point interval `[lower, upper] / scale` for a nonnegative value.
#[derive(Clone, Debug)]
struct BinaryInterval {
    lower: BigInt,
    upper: BigInt,
    scale: BigInt,
}

impl BinaryInterval {
    fn zero(scale: &BigInt) -> Self {
        Self {
            lower: BigInt::zero(),
            upper: BigInt::zero(),
            scale: scale.clone(),
        }
    }

    fn one(scale: &BigInt) -> Self {
        Self {
            lower: scale.clone(),
            upper: scale.clone(),
            scale: scale.clone(),
        }
    }

    fn add_assign(&mut self, other: &Self) {
        self.lower += &other.lower;
        self.upper += &other.upper;
    }

    fn multiplied_by_ratio(
        &self,
        numerator: &BigInt,
        denominator: &BigInt,
    ) -> Result<Self, InternalFault> {
        if denominator <= &BigInt::zero() || numerator < &BigInt::zero() {
            return Err(BINOMIAL_DENOMINATOR);
        }
        Ok(Self {
            lower: (&self.lower * numerator).div_floor(denominator),
            upper: (&self.upper * numerator).div_ceil(denominator),
            scale: self.scale.clone(),
        })
    }
}

/// Which inclusive binomial tail is being bounded.
#[derive(Clone, Copy)]
enum Tail {
    /// `Pr(X >= k)`.
    Upper,
    /// `Pr(X <= k)`.
    Lower,
}

/// The precision specified by ADR-024 ST-9: 96 guard bits plus the ceiling
/// of `log2(n + 1)`.
fn binomial_precision(n: u64) -> u64 {
    96 + u64::from(u64::BITS - n.leading_zeros())
}

/// One outward-rounded binomial tail. The fixed-point weights are scaled
/// relative to the largest term in the requested tail, which preserves
/// relative precision even for a small tail. The loop over the `n + 1` terms
/// polls the run's cancellation at each term.
#[implements("FR-192-AC-8", "FSpec-FR-408-AC-8")]
fn binomial_tail(
    k: u64,
    samples: u64,
    p: &Rational,
    tail_kind: Tail,
    num: &Numbers<'_>,
) -> Result<BinaryInterval, TailStop> {
    let n = samples;
    if k > n {
        return Err(BINOMIAL_MODE.into());
    }
    num.poll()?;
    let scale = BigInt::one() << binomial_precision(n);
    let zero = num.int(0)?;
    let one = num.int(1)?;
    if num.lt(p, &zero)? || num.gt(p, &one)? {
        return Err(BINOMIAL_DENOMINATOR.into());
    }
    if num.order(p, &zero)?.is_eq() {
        let probability = match tail_kind {
            Tail::Upper => u64::from(k == 0),
            Tail::Lower => 1,
        };
        return Ok(if probability == 1 {
            BinaryInterval::one(&scale)
        } else {
            BinaryInterval::zero(&scale)
        });
    }
    if num.order(p, &one)?.is_eq() {
        let probability = match tail_kind {
            Tail::Upper => 1,
            Tail::Lower => u64::from(k == n),
        };
        return Ok(if probability == 1 {
            BinaryInterval::one(&scale)
        } else {
            BinaryInterval::zero(&scale)
        });
    }

    let probability_numerator = num.big(p.numerator())?;
    let probability_denominator = num.big(p.denominator())?;
    let failure_numerator = &probability_denominator - &probability_numerator;
    let mode_product = (BigInt::from(n) + BigInt::one()) * &probability_numerator;
    let mode = mode_product
        .div_floor(&probability_denominator)
        .to_u64()
        .ok_or(BINOMIAL_MODE)?
        .min(n);
    let start = match tail_kind {
        Tail::Upper => k.max(mode),
        Tail::Lower => k.min(mode),
    };
    let in_tail = |index: u64| match tail_kind {
        Tail::Upper => index >= k,
        Tail::Lower => index <= k,
    };

    let mut total = BinaryInterval::zero(&scale);
    let mut selected = BinaryInterval::zero(&scale);
    let mut add = |index: u64, weight: &BinaryInterval| {
        total.add_assign(weight);
        if in_tail(index) {
            selected.add_assign(weight);
        }
    };

    let start_weight = BinaryInterval::one(&scale);
    add(start, &start_weight);

    let mut weight = start_weight;
    for index in start..n {
        num.poll()?;
        let numerator = BigInt::from(n - index) * &probability_numerator;
        let denominator = BigInt::from(index + 1) * &failure_numerator;
        weight = weight.multiplied_by_ratio(&numerator, &denominator)?;
        add(index + 1, &weight);
    }

    weight = BinaryInterval::one(&scale);
    for index in (1..=start).rev() {
        num.poll()?;
        let numerator = BigInt::from(index) * &failure_numerator;
        let denominator = BigInt::from(n - index + 1) * &probability_numerator;
        weight = weight.multiplied_by_ratio(&numerator, &denominator)?;
        add(index - 1, &weight);
    }

    if total.lower <= BigInt::zero() {
        return Err(BINOMIAL_SCALE.into());
    }
    let lower = (&selected.lower * &scale).div_floor(&total.upper);
    let upper = (&selected.upper * &scale)
        .div_ceil(&total.lower)
        .min(scale.clone());
    Ok(BinaryInterval {
        lower,
        upper,
        scale,
    })
}

impl BinaryInterval {
    fn upper_le(
        &self,
        threshold: &Rational,
        strict: bool,
        num: &Numbers<'_>,
    ) -> Result<bool, Stop> {
        let left = &self.upper * num.big(threshold.denominator())?;
        let right = num.big(threshold.numerator())? * &self.scale;
        Ok(if strict { left < right } else { left <= right })
    }
}

/// The exact Clopper–Pearson decision for one binomial count. Only the
/// outward upper tail bounds participate in the decision (ADR-024 ST-9,
/// ST-11).
#[implements("FR-189-AC-16")]
pub(crate) fn clopper_pearson_decision(
    bound: &ClaimBound,
    held: u64,
    samples: u64,
    alpha: &Rational,
    beta: &Rational,
    num: &Numbers<'_>,
) -> Result<Decision, TailStop> {
    let lower = binomial_tail(held, samples, &bound.threshold, Tail::Lower, num)?;
    let upper = binomial_tail(held, samples, &bound.threshold, Tail::Upper, num)?;
    let (accepted, rejected) = match bound.comparison {
        Comparison::AtLeast => (
            upper.upper_le(beta, false, num)?,
            lower.upper_le(alpha, false, num)?,
        ),
        Comparison::AtMost => (
            lower.upper_le(beta, false, num)?,
            upper.upper_le(alpha, false, num)?,
        ),
        Comparison::Below => (
            lower.upper_le(beta, true, num)?,
            upper.upper_le(alpha, false, num)?,
        ),
    };
    Ok(if accepted && rejected {
        Decision::Undecided(UndecidedCause::IndifferenceRegion)
    } else if accepted {
        Decision::Accepted
    } else if rejected {
        Decision::Rejected
    } else {
        Decision::Undecided(UndecidedCause::IndifferenceRegion)
    })
}

/// The outward Clopper–Pearson interval found with 64 bisection steps
/// (ADR-024 ST-11). The lower endpoint uses `β`; the upper endpoint uses
/// `α`.
#[implements("FR-189-AC-16")]
pub(crate) fn clopper_pearson_interval(
    held: u64,
    samples: u64,
    alpha: &Rational,
    beta: &Rational,
    num: &Numbers<'_>,
) -> Result<(Rational, Rational), TailStop> {
    if samples == 0 || held > samples {
        return Err(BINOMIAL_MODE.into());
    }
    let mut lower = num.int(0)?;
    let mut upper = num.int(1)?;
    if held > 0 {
        for _ in 0..64 {
            let middle = num.over_power_of_two(&num.add(&lower, &upper)?, 1)?;
            let tail = binomial_tail(held, samples, &middle, Tail::Upper, num)?;
            if tail.upper_le(beta, false, num)? {
                lower = middle;
            } else {
                upper = middle;
            }
        }
    }
    let lower_endpoint = lower;

    lower = num.int(0)?;
    upper = num.int(1)?;
    if held < samples {
        for _ in 0..64 {
            let middle = num.over_power_of_two(&num.add(&lower, &upper)?, 1)?;
            let tail = binomial_tail(held, samples, &middle, Tail::Lower, num)?;
            if tail.upper_le(alpha, false, num)? {
                upper = middle;
            } else {
                lower = middle;
            }
        }
    }
    Ok((lower_endpoint, upper))
}

/// SPRT's thresholds, each rounded away from zero: the rejection threshold
/// the upper bound of `ln(1/α')`, the acceptance threshold the lower bound
/// of `ln(β')`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SprtThresholds {
    pub(crate) reject: StorageBox<Rational>,
    pub(crate) accept: StorageBox<Rational>,
}

pub(crate) fn sprt_thresholds(
    alpha: &Rational,
    beta: &Rational,
    n: &Numbers<'_>,
) -> Result<SprtThresholds, BoundsFailure> {
    let inverse = quotient(&n.int(1)?, alpha, n)?;
    Ok(SprtThresholds {
        reject: ln(&inverse, n.bounds(), n.storage())?.upper,
        accept: ln(beta, n.bounds(), n.storage())?.lower,
    })
}

/// One test's sequential probability ratio test (ADR-024 ST-5): the bounds
/// on each sample's increment and the counts of holding and failing
/// samples, from which the lower and upper sums follow exactly.
#[derive(Clone, Debug)]
pub(crate) struct Sprt {
    holds: StoredBounds,
    fails: StoredBounds,
    thresholds: SprtThresholds,
    held: u64,
    failed: u64,
}

impl Sprt {
    /// The test of `bound` at `ι` with per-test `α'` and `β'`. For `>= θ`
    /// it tests `H0: p >= θ + ι` against `H1: p <= θ − ι`; a `<= θ` or
    /// `< θ` bound swaps the hypotheses. A holding sample adds
    /// `ln(p1 / p0)`, a failing one `ln((1 − p1) / (1 − p0))`, `p1` the
    /// hypothesis whose acceptance rejects the bound.
    pub(crate) fn new(
        bound: &ClaimBound,
        iota: &Rational,
        alpha: &Rational,
        beta: &Rational,
        n: &Numbers<'_>,
    ) -> Result<Self, BoundsFailure> {
        let above = n.add(&bound.threshold, iota)?;
        let below = n.sub(&bound.threshold, iota)?;
        let (p0, p1) = match bound.comparison {
            Comparison::AtLeast => (above, below),
            Comparison::AtMost | Comparison::Below => (below, above),
        };
        let holds = ln(&quotient(&p1, &p0, n)?, n.bounds(), n.storage())?;
        let one = n.int(1)?;
        let fails = ln(
            &quotient(&n.sub(&one, &p1)?, &n.sub(&one, &p0)?, n)?,
            n.bounds(),
            n.storage(),
        )?;
        Ok(Self {
            holds,
            fails,
            thresholds: sprt_thresholds(alpha, beta, n)?,
            held: 0,
            failed: 0,
        })
    }

    /// Count one sample, by whether its event held.
    pub(crate) fn count(&mut self, held: bool) {
        if held {
            self.held += 1;
        } else {
            self.failed += 1;
        }
    }

    /// The decision the sums reach, if any: rejected when the lower sum
    /// reaches the rejection threshold, accepted when the upper sum reaches
    /// the acceptance threshold.
    ///
    /// # Errors
    ///
    /// The kernel stop of the arithmetic or the ordering.
    pub(crate) fn decision(&self, n: &Numbers<'_>) -> Result<Option<Decision>, Stop> {
        let held = n.count(self.held)?;
        let failed = n.count(self.failed)?;
        let lower = n.add(
            &n.mul(&held, &self.holds.lower)?,
            &n.mul(&failed, &self.fails.lower)?,
        )?;
        if n.ge(&lower, &self.thresholds.reject)? {
            return Ok(Some(Decision::Rejected));
        }
        let upper = n.add(
            &n.mul(&held, &self.holds.upper)?,
            &n.mul(&failed, &self.fails.upper)?,
        )?;
        Ok(n.le(&upper, &self.thresholds.accept)?
            .then_some(Decision::Accepted))
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::Cancel;
    use ix_trace_rs::trace;

    use super::*;
    use crate::statistical::numbers::fixture::Run;

    fn ratio(numerator: i64, denominator: i64, n: &Numbers<'_>) -> Rational {
        quotient(
            &n.int(numerator).expect("numerator"),
            &n.int(denominator).expect("denominator"),
            n,
        )
        .expect("nonzero denominator")
    }

    fn claim_bound(comparison: Comparison, threshold: Rational, n: &Numbers<'_>) -> ClaimBound {
        ClaimBound {
            comparison,
            threshold: n.boxed(threshold).expect("a threshold"),
        }
    }

    fn decimal(digits: &str, scale: u64, n: &Numbers<'_>) -> Rational {
        let value = n
            .integer(&BigInt::parse_bytes(digits.as_bytes(), 10).expect("decimal digits"))
            .expect("an integer");
        n.rational(&value)
            .and_then(|whole| whole.divided_by_power_of_ten(scale, n.bounds(), n.storage()))
            .expect("a decimal")
    }

    /// FR-189-AC-16: the exact binomial tails decide strictly more counts
    /// than Okamoto at the same sample count, and remain undecided in the
    /// gap between their error thresholds.
    #[trace("TC-624", "FR-189-AC-16")]
    #[test]
    fn clopper_pearson_decisions_match_the_fixed_sample_vector() {
        let run = Run::new();
        let n = run.numbers();
        let bound = claim_bound(Comparison::AtLeast, ratio(9, 10, &n), &n);
        let alpha = ratio(1, 100, &n);
        let beta = ratio(1, 100, &n);
        let cases = [
            (231, Decision::Accepted),
            (219, Decision::Accepted),
            (218, Decision::Undecided(UndecidedCause::IndifferenceRegion)),
            (197, Decision::Undecided(UndecidedCause::IndifferenceRegion)),
            (196, Decision::Rejected),
            (184, Decision::Rejected),
        ];
        for (held, expected) in cases {
            assert_eq!(
                clopper_pearson_decision(&bound, held, 231, &alpha, &beta, &n)
                    .expect("binomial tails"),
                expected,
                "held count {held}"
            );
        }
    }

    /// ADR-024 ST-11: both true tails leave the result undecided.
    #[test]
    fn clopper_pearson_both_tails_true_is_undecided() {
        let run = Run::new();
        let n = run.numbers();
        let bound = claim_bound(Comparison::AtLeast, ratio(1, 2, &n), &n);
        let alpha = ratio(9, 10, &n);
        let beta = ratio(9, 10, &n);
        assert_eq!(
            clopper_pearson_decision(&bound, 3, 6, &alpha, &beta, &n).expect("binomial tails"),
            Decision::Undecided(UndecidedCause::IndifferenceRegion)
        );
    }

    /// FSpec FR-408-AC-8: a cancelled handle stops a tail as a
    /// cancellation, never as a verdict or a broken invariant.
    #[trace("FSpec-FR-408-AC-8")]
    #[test]
    fn clopper_pearson_tail_stops_on_cancellation() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let run = Run::cancelled_by(cancel);
        let n = run.numbers();
        let (alpha, beta, bound) = n.reporting(|quiet| {
            (
                ratio(1, 100, quiet),
                ratio(1, 100, quiet),
                claim_bound(Comparison::AtLeast, ratio(9, 10, quiet), quiet),
            )
        });
        match clopper_pearson_decision(&bound, 219, 231, &alpha, &beta, &n) {
            Err(TailStop::Cancelled(CancelCause::Deadline)) => {}
            other => panic!("expected a cancellation stop, got {other:?}"),
        }
        match clopper_pearson_interval(219, 231, &alpha, &beta, &n) {
            Err(TailStop::Cancelled(CancelCause::Deadline)) => {}
            other => panic!("expected a cancellation stop, got {other:?}"),
        }
    }

    /// FSpec FR-408-AC-8: a tail the run's value limit refuses is a kernel
    /// stop naming the limit, not a broken invariant.
    #[trace("FSpec-FR-408-AC-8")]
    #[test]
    fn clopper_pearson_tail_beyond_a_value_limit_is_a_kernel_stop() {
        use filament_exact::{Bounds, LimitKind, StorageBudget, StorageClass};
        let limits = filament_exact::ValueLimits {
            integer_bits: 8,
            ..crate::statistical::numbers::fixture::limits()
        };
        let bounds = Bounds::new(limits, Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
        let n = Numbers::under(&bounds, &storage);
        let threshold = Integer::from(9_i64);
        let Err(stop) = n
            .ratio(&threshold, &Integer::from(10_i64))
            .and_then(|_| n.ratio(&Integer::from(100_000_i64), &Integer::from(1_i64)))
        else {
            panic!("a value over the limit is refused");
        };
        match TailStop::from(stop) {
            TailStop::Kernel(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 8,
                ..
            }) => {}
            other => panic!("expected a value-limit stop, got {other:?}"),
        }
    }

    /// FR-189-AC-16: the outward 64-step interval brackets the published
    /// Clopper–Pearson endpoints at `k = 219`, `N = 231`.
    #[trace("TC-624", "FR-189-AC-16")]
    #[test]
    fn clopper_pearson_known_intervals() {
        let run = Run::new();
        let n = run.numbers();
        let alpha = ratio(1, 100, &n);
        let beta = ratio(1, 100, &n);
        let (lower, upper) =
            clopper_pearson_interval(219, 231, &alpha, &beta, &n).expect("interval");
        let published_lower = decimal("90351472792271070929", 20, &n);
        let published_upper = decimal("97621175445884490995", 20, &n);
        let printed_unit = decimal("1", 20, &n);
        let precision = n
            .over_power_of_two(&n.int(1).expect("1"), 64)
            .expect("2^-64");
        let slack = n.add(&precision, &printed_unit).expect("slack");

        assert!(n
            .le(
                &lower,
                &n.add(&published_lower, &printed_unit).expect("sum")
            )
            .expect("order"));
        assert!(
            n.lt(&n.sub(&published_lower, &lower).expect("gap"), &slack)
                .expect("order"),
            "lower endpoint is too far below the published value"
        );
        assert!(n.ge(&upper, &published_upper).expect("order"));
        assert!(
            n.lt(&n.sub(&upper, &published_upper).expect("gap"), &slack)
                .expect("order"),
            "upper endpoint is too far above the published value"
        );
    }

    /// `N` is 23,026 at `α' = β' = ι = 1/100`, 26,492 at `α' = 1/200` (two
    /// tests) and 9,210,341 at `ι = 1/2000` (ADR-024 §7.1's `NoFault`).
    #[trace("TC-624", "FR-189-AC-2")]
    #[test]
    fn okamoto_sample_counts_match_the_spec_vectors() {
        let run = Run::new();
        let num = run.numbers();
        let hundredth = ratio(1, 100, &num);
        let n = |alpha: &Rational, iota: &Rational| {
            okamoto_sample_count(alpha, alpha, iota, &num).expect("sample count")
        };
        assert_eq!(n(&hundredth, &hundredth), Integer::from(23_026_u64));
        assert_eq!(
            n(&ratio(1, 200, &num), &hundredth),
            Integer::from(26_492_u64)
        );
        assert_eq!(
            n(&hundredth, &ratio(1, 2000, &num)),
            Integer::from(9_210_341_u64)
        );
    }

    /// The thresholds bound `±ln 100` outward, each within `2^-64` of it.
    #[trace("TC-624", "FR-189-AC-2")]
    #[test]
    fn sprt_thresholds_bound_ln_100_outward_within_two_to_the_minus_64() {
        let run = Run::new();
        let n = run.numbers();
        let thresholds =
            sprt_thresholds(&ratio(1, 100, &n), &ratio(1, 100, &n), &n).expect("thresholds");
        // ln 100 = 4.605170185988091368035982909368728415202202977257…
        let ln_lower = decimal("4605170185988091368035982909368728415202", 39, &n);
        let ln_upper = n.add(&ln_lower, &decimal("1", 39, &n)).expect("sum");
        let precision = n
            .over_power_of_two(&n.int(1).expect("1"), 64)
            .expect("2^-64");
        assert!(n.ge(&thresholds.reject, &ln_upper).expect("order"));
        assert!(n
            .lt(
                &n.sub(&thresholds.reject, &ln_lower).expect("gap"),
                &precision
            )
            .expect("order"));
        let negative_lower = n.neg(&ln_lower).expect("neg");
        assert!(n.le(&thresholds.accept, &negative_lower).expect("order"));
        let negative_upper = n.neg(&ln_upper).expect("neg");
        assert!(n
            .lt(
                &n.sub(&negative_upper, &thresholds.accept).expect("gap"),
                &precision
            )
            .expect("order"));
    }

    #[test]
    fn the_interval_rule_follows_each_comparison() {
        let run = Run::new();
        let n = run.numbers();
        let tenth = ratio(1, 10, &n);
        let decide = |comparison, estimate: Rational| {
            let bound = claim_bound(comparison, ratio(1, 2, &n), &n);
            interval_decision(&bound, &estimate, &tenth, &n)
                .expect("a decision")
                .0
        };
        let undecided = Decision::Undecided(UndecidedCause::IndifferenceRegion);
        assert_eq!(
            decide(Comparison::AtLeast, ratio(6, 10, &n)),
            Decision::Accepted
        );
        assert_eq!(
            decide(Comparison::AtLeast, ratio(39, 100, &n)),
            Decision::Rejected
        );
        assert_eq!(decide(Comparison::AtLeast, ratio(55, 100, &n)), undecided);
        assert_eq!(
            decide(Comparison::AtMost, ratio(4, 10, &n)),
            Decision::Accepted
        );
        assert_eq!(
            decide(Comparison::AtMost, ratio(61, 100, &n)),
            Decision::Rejected
        );
        // The strict bound never accepts an interval touching θ.
        assert_eq!(decide(Comparison::Below, ratio(4, 10, &n)), undecided);
        assert_eq!(
            decide(Comparison::Below, ratio(39, 100, &n)),
            Decision::Accepted
        );
        assert_eq!(
            decide(Comparison::Below, ratio(61, 100, &n)),
            Decision::Rejected
        );
    }

    #[test]
    fn sprt_decides_by_the_two_sums() {
        let run = Run::new();
        let n = run.numbers();
        let bound = claim_bound(Comparison::AtLeast, ratio(95, 100, &n), &n);
        let hundredth = ratio(1, 100, &n);
        let mut test = Sprt::new(&bound, &hundredth, &hundredth, &hundredth, &n).expect("sprt");
        // ADR-024 §7.2: with no failing sample SPRT accepts after 219.
        for _ in 0..218 {
            test.count(true);
            assert_eq!(test.decision(&n).expect("a decision"), None);
        }
        test.count(true);
        assert_eq!(
            test.decision(&n).expect("a decision"),
            Some(Decision::Accepted)
        );
        let mut failing = Sprt::new(&bound, &hundredth, &hundredth, &hundredth, &n).expect("sprt");
        // A failing sample adds ln 1.5 ≈ 0.4055; ln 100 / ln 1.5 ≈ 11.36.
        for _ in 0..11 {
            failing.count(false);
            assert_eq!(failing.decision(&n).expect("a decision"), None);
        }
        failing.count(false);
        assert_eq!(
            failing.decision(&n).expect("a decision"),
            Some(Decision::Rejected)
        );
    }

    /// FSpec FR-408-AC-7: a sum within the rounding error of a threshold
    /// gives no decision. With `p0 = 2/5`, `p1 = 1/5` a holding sample adds
    /// exactly `ln(1/2)`, so four of them reach `ln(β') = ln(1/16)` exactly;
    /// the outward sums do not, and the test decides only at the fifth.
    #[test]
    fn a_sum_on_the_threshold_within_rounding_is_undecided() {
        let run = Run::new();
        let n = run.numbers();
        let bound = claim_bound(Comparison::AtLeast, ratio(3, 10, &n), &n);
        let sixteenth = ratio(1, 16, &n);
        let mut test =
            Sprt::new(&bound, &ratio(1, 10, &n), &sixteenth, &sixteenth, &n).expect("sprt");
        for _ in 0..4 {
            test.count(true);
        }
        assert_eq!(test.decision(&n).expect("a decision"), None);
        test.count(true);
        assert_eq!(
            test.decision(&n).expect("a decision"),
            Some(Decision::Accepted)
        );
    }
}
