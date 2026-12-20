// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-408 "Exact rational bounds": the one logarithm bound the sampler
//! and EN-4 compute with, and the exponential bound a delay law conditioned
//! on a window needs.

use filament_exact::{Bounds as ValueBounds, Integer, Rational, Stop, StorageBox, StorageBudget};
use filament_semantic_value::catalog::InternalFault;
use ix_trace_rs::implements;

use crate::temporal::Numbers;

/// The bit precision of every logarithm series tail bound: a series stops
/// once its tail is below `2^-70` (FSpec FR-408).
const TAIL_BITS: u64 = 70;
/// The absolute precision of an exponential bound, below the finest grid
/// value (`2^-256`) a draw takes.
const EXP_BITS: u64 = 512;

const DIVISOR: InternalFault = InternalFault::new("statistical-bounds", "nonzero-divisor");
const LOG_ARGUMENT: InternalFault =
    InternalFault::new("statistical-bounds", "positive-log-argument");
const EXP_ARGUMENT: InternalFault =
    InternalFault::new("statistical-bounds", "non-negative-exponent");

/// A lower and an upper bound on one real number.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Bounds {
    /// At most the true value.
    pub lower: StorageBox<Rational>,
    /// At least the true value.
    pub upper: StorageBox<Rational>,
}

/// Why no bound was computed.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum BoundsFailure {
    /// An argument outside the function's domain, a broken invariant of the
    /// caller.
    #[error("{0:?}")]
    Fault(InternalFault),
    /// The kernel stopped the exact arithmetic: no bound is decided.
    #[error("the bound stopped: {0:?}")]
    Stopped(Stop),
}

impl From<InternalFault> for BoundsFailure {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for BoundsFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// `lower` and `upper` held under the storage owner of `numbers`.
fn held(lower: Rational, upper: Rational, numbers: &Numbers<'_>) -> Result<Bounds, Stop> {
    Ok(Bounds {
        lower: StorageBox::admitted(lower, numbers.bounds(), numbers.storage())?,
        upper: StorageBox::admitted(upper, numbers.bounds(), numbers.storage())?,
    })
}

fn int(value: i64, numbers: &Numbers<'_>) -> Result<Rational, Stop> {
    numbers.rational(&Integer::from(value))
}

fn quotient(
    numerator: &Rational,
    denominator: &Rational,
    numbers: &Numbers<'_>,
) -> Result<Rational, BoundsFailure> {
    Ok(numbers.div(numerator, denominator)?.ok_or(DIVISOR)?)
}

/// `2^exponent`.
fn power_of_two(exponent: u64, numbers: &Numbers<'_>) -> Result<Integer, Stop> {
    Integer::from(2_i64).pow(
        &Integer::from(exponent),
        numbers.bounds(),
        numbers.storage(),
    )
}

/// `2^-bits`.
fn epsilon(bits: u64, numbers: &Numbers<'_>) -> Result<Rational, Stop> {
    numbers.ratio(&Integer::one(), &power_of_two(bits, numbers)?)
}

/// `value / 2^shift`.
fn over_power_of_two(
    value: &Rational,
    shift: u64,
    numbers: &Numbers<'_>,
) -> Result<Rational, Stop> {
    let factor = epsilon(shift, numbers)?;
    numbers.mul(value, &factor)
}

/// `value · 2^shift`.
fn times_power_of_two(
    value: &Rational,
    shift: u64,
    numbers: &Numbers<'_>,
) -> Result<Rational, Stop> {
    let factor = numbers.rational(&power_of_two(shift, numbers)?)?;
    numbers.mul(value, &factor)
}

/// `atanh(u) = Σ u^(2n+1) / (2n + 1)` for `0 <= u < 1`, summed until the
/// geometric tail bound `u^(2n+3) / ((2n + 3)(1 − u²))` is below
/// `2^-bits`: the partial sum is the lower bound and the partial sum plus
/// the tail bound the upper.
fn atanh(u: &Rational, bits: u64, numbers: &Numbers<'_>) -> Result<Bounds, BoundsFailure> {
    let square = numbers.mul(u, u)?;
    let complement = numbers.sub(&int(1, numbers)?, &square)?;
    let limit = epsilon(bits, numbers)?;
    let mut power = numbers.copy(u)?;
    let mut sum = int(0, numbers)?;
    let mut index: i64 = 0;
    loop {
        numbers.bounds().poll()?;
        let term = quotient(&power, &int(2 * index + 1, numbers)?, numbers)?;
        sum = numbers.add(&sum, &term)?;
        let next = numbers.mul(&power, &square)?;
        let scale = numbers.mul(&int(2 * index + 3, numbers)?, &complement)?;
        let tail = quotient(&next, &scale, numbers)?;
        if numbers.order(&tail, &limit)?.is_lt() {
            let upper = numbers.add(&sum, &tail)?;
            return Ok(held(sum, upper, numbers)?);
        }
        power = next;
        index += 1;
    }
}

/// `ln 2 = 2 · atanh(1/3)`, its tail below `2^-bits`.
fn ln_two(bits: u64, numbers: &Numbers<'_>) -> Result<Bounds, BoundsFailure> {
    let third = quotient(&int(1, numbers)?, &int(3, numbers)?, numbers)?;
    let half = atanh(&third, bits, numbers)?;
    let two = int(2, numbers)?;
    let lower = numbers.mul(&half.lower, &two)?;
    let upper = numbers.mul(&half.upper, &two)?;
    Ok(held(lower, upper, numbers)?)
}

/// Bounds on `ln x` for a rational `x > 0`: `x = 2^k · y` with
/// `1 <= y < 2`, and `ln x = k · ln 2 + 2 · atanh((y − 1) / (y + 1))`.
/// `ln 2`'s tail is taken below `2^-(71 + bits(|k|))`, so `k · ln 2` adds at
/// most `2^-70` to the width whatever `k` is, and the bound stays within
/// `2^-64`.
///
/// # Errors
///
/// [`BoundsFailure::Fault`] for `x <= 0`, [`BoundsFailure::Stopped`] for a
/// kernel stop under `bounds` and `storage`.
pub fn ln(
    x: &Rational,
    bounds: &ValueBounds,
    storage: &StorageBudget,
) -> Result<Bounds, BoundsFailure> {
    let numbers = Numbers::under(bounds, storage);
    if !numbers.order(x, &int(0, &numbers)?)?.is_gt() {
        return Err(LOG_ARGUMENT.into());
    }
    // `x / 2^k` for the signed `k`: a bit-length difference, so its
    // magnitude fits in `u64`.
    let scale = |exponent: i128| -> Result<Rational, BoundsFailure> {
        let shift = u64::try_from(exponent.unsigned_abs()).map_err(|_| LOG_ARGUMENT)?;
        Ok(if exponent >= 0 {
            over_power_of_two(x, shift, &numbers)?
        } else {
            times_power_of_two(x, shift, &numbers)?
        })
    };
    let numerator_bits = i128::from(x.numerator().magnitude_bits());
    let denominator_bits = i128::from(x.denominator().magnitude_bits());
    let mut exponent = numerator_bits - denominator_bits;
    let one = int(1, &numbers)?;
    let mut mantissa = scale(exponent)?;
    if numbers.order(&mantissa, &one)?.is_lt() {
        exponent -= 1;
        mantissa = scale(exponent)?;
    }
    let u = quotient(
        &numbers.sub(&mantissa, &one)?,
        &numbers.add(&mantissa, &one)?,
        &numbers,
    )?;
    let series = atanh(&u, TAIL_BITS, &numbers)?;
    let exponent_bits = u64::from(128 - exponent.unsigned_abs().leading_zeros());
    let two = ln_two(TAIL_BITS + 1 + exponent_bits, &numbers)?;
    let k = numbers.rational(&Integer::from(exponent))?;
    let (k_lower, k_upper) = if exponent >= 0 {
        (numbers.mul(&k, &two.lower)?, numbers.mul(&k, &two.upper)?)
    } else {
        (numbers.mul(&k, &two.upper)?, numbers.mul(&k, &two.lower)?)
    };
    let double = int(2, &numbers)?;
    let lower = numbers.add(&k_lower, &numbers.mul(&series.lower, &double)?)?;
    let upper = numbers.add(&k_upper, &numbers.mul(&series.upper, &double)?)?;
    Ok(held(lower, upper, &numbers)?)
}

/// `value` rounded down, or up, to a multiple of `2^-bits`.
fn dyadic(
    value: &Rational,
    bits: u64,
    up: bool,
    numbers: &Numbers<'_>,
) -> Result<Rational, BoundsFailure> {
    if value.denominator().is_zero() {
        return Err(DIVISOR.into());
    }
    let grid = power_of_two(bits, numbers)?;
    let scaled = numbers.integer_multiply(value.numerator(), &grid)?;
    let (mut floor, remainder) = numbers.floor_divide(&scaled, value.denominator())?;
    if up && !remainder.is_zero() {
        floor = numbers.integer_add(&floor, &Integer::one())?;
    }
    Ok(numbers.ratio(&floor, &grid)?)
}

/// A positive `value` rounded down to at least `bits` significant bits.
pub(crate) fn significant_floor(
    value: &Rational,
    bits: u64,
    bounds: &ValueBounds,
    storage: &StorageBudget,
) -> Result<Rational, BoundsFailure> {
    let numerator = value.numerator().magnitude_bits();
    let denominator = value.denominator().magnitude_bits();
    dyadic(
        value,
        bits.saturating_add(denominator.saturating_sub(numerator)),
        false,
        &Numbers::under(bounds, storage),
    )
}

/// Bounds on `e^-x` for a rational `x >= 0`, within `2^-480`: the
/// alternating series of `e^-y` at `y = x / 2^n <= 1/2`, squared `n` times
/// with each end rounded outward. At `x >= 512`, `e^-x < 2^-512`.
#[implements("FSpec-FR-420-AC-2", "FSpec-FR-408-AC-21")]
pub(crate) fn exp_neg(
    x: &Rational,
    bounds: &ValueBounds,
    storage: &StorageBudget,
) -> Result<Bounds, BoundsFailure> {
    let numbers = Numbers::under(bounds, storage);
    let zero = int(0, &numbers)?;
    if numbers.order(x, &zero)?.is_lt() {
        return Err(EXP_ARGUMENT.into());
    }
    if x.is_zero() {
        return Ok(held(int(1, &numbers)?, int(1, &numbers)?, &numbers)?);
    }
    if !numbers.order(x, &int(512, &numbers)?)?.is_lt() {
        return Ok(held(zero, epsilon(EXP_BITS, &numbers)?, &numbers)?);
    }
    let half = epsilon(1, &numbers)?;
    let mut y = numbers.copy(x)?;
    let mut halvings = 0_u32;
    while numbers.order(&y, &half)?.is_gt() {
        y = over_power_of_two(&y, 1, &numbers)?;
        halvings += 1;
    }
    // The terms alternate and fall, so the first omitted one bounds the
    // error of the partial sum.
    let limit = epsilon(EXP_BITS + 16, &numbers)?;
    let mut term = int(1, &numbers)?;
    let mut sum = int(1, &numbers)?;
    let mut index: i64 = 1;
    let error = loop {
        bounds.poll()?;
        let product = numbers.mul(&term, &y)?;
        term = quotient(&product, &int(index, &numbers)?, &numbers)?;
        if numbers.order(&term, &limit)?.is_lt() {
            break term;
        }
        sum = if index % 2 == 0 {
            numbers.add(&sum, &term)?
        } else {
            numbers.sub(&sum, &term)?
        };
        index += 1;
    };
    let precision = EXP_BITS + 16;
    let mut lower = dyadic(&numbers.sub(&sum, &error)?, precision, false, &numbers)?;
    let mut upper = dyadic(&numbers.add(&sum, &error)?, precision, true, &numbers)?;
    for _ in 0..halvings {
        lower = dyadic(&numbers.mul(&lower, &lower)?, precision, false, &numbers)?;
        upper = dyadic(&numbers.mul(&upper, &upper)?, precision, true, &numbers)?;
    }
    Ok(held(lower, upper, &numbers)?)
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, CancelCause, StorageClass, ValueLimits};

    use super::*;
    use ix_trace_rs::trace;

    fn test_context() -> (ValueBounds, StorageBudget) {
        let limits = ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 4096,
            scale_expansion: 4096,
            text_input_bytes: 4096,
            text_scalars: 4096,
            normalized_scalars: 4096,
            unit_edges: 64,
            value_occurrences: 4096,
        };
        (
            ValueBounds::new(limits, Cancel::new()),
            StorageBudget::new(StorageClass::Workspace, 1 << 28),
        )
    }

    /// `numerator / 10^digits` from a decimal digit string.
    fn decimal(digits: &str, scale: u64, numbers: &Numbers<'_>) -> Rational {
        let value = Integer::parse_canonical(digits, numbers.bounds(), numbers.storage())
            .expect("decimal digits");
        let power = Integer::from(10_i64)
            .pow(&Integer::from(scale), numbers.bounds(), numbers.storage())
            .expect("within the test limits");
        numbers
            .ratio(&value, &power)
            .expect("within the test limits")
    }

    fn number(value: i64, numbers: &Numbers<'_>) -> Rational {
        int(value, numbers).expect("within the test limits")
    }

    fn at_most(left: &Rational, right: &Rational, numbers: &Numbers<'_>) -> bool {
        !numbers
            .order(left, right)
            .expect("within the test limits")
            .is_gt()
    }

    fn width_below(bounds: &Bounds, bits: u64, numbers: &Numbers<'_>) -> bool {
        let width = numbers
            .sub(&bounds.upper, &bounds.lower)
            .expect("within the test limits");
        at_most(
            &width,
            &epsilon(bits, numbers).expect("within the test limits"),
            numbers,
        )
    }

    fn within(
        bounds: &Bounds,
        truth_lower: &Rational,
        truth_upper: &Rational,
        numbers: &Numbers<'_>,
    ) {
        assert!(
            at_most(&bounds.lower, truth_lower, numbers),
            "lower bound above the value"
        );
        assert!(
            at_most(truth_upper, &bounds.upper, numbers),
            "upper bound below the value"
        );
        assert!(width_below(bounds, 64, numbers), "bounds wider than 2^-64");
    }

    #[test]
    fn ln_100_brackets_its_true_value_within_two_to_the_minus_64() {
        let (limits, storage) = test_context();
        let numbers = Numbers::under(&limits, &storage);
        // ln 100 = 4.60517018598809136803598290936872841520220297725754…
        let lower = decimal("460517018598809136803598290936872841520", 38, &numbers);
        let upper = decimal("460517018598809136803598290936872841521", 38, &numbers);
        let computed = ln(&number(100, &numbers), &limits, &storage).expect("ln 100");
        within(&computed, &lower, &upper, &numbers);
    }

    #[test]
    fn ln_of_a_fraction_below_one_is_negative_and_bracketed() {
        let (limits, storage) = test_context();
        let numbers = Numbers::under(&limits, &storage);
        // ln(3/4) = -0.28768207245178092743921900599382743150350971089776…
        let x = numbers
            .ratio(&Integer::from(3_i64), &Integer::from(4_i64))
            .expect("3/4");
        let lower = decimal("-287682072451780927439219005993827431504", 39, &numbers);
        let upper = decimal("-287682072451780927439219005993827431503", 39, &numbers);
        within(
            &ln(&x, &limits, &storage).expect("ln 3/4"),
            &lower,
            &upper,
            &numbers,
        );
    }

    #[test]
    fn ln_of_zero_is_an_internal_fault() {
        let (limits, storage) = test_context();
        let numbers = Numbers::under(&limits, &storage);
        assert_eq!(
            ln(&number(0, &numbers), &limits, &storage),
            Err(BoundsFailure::Fault(LOG_ARGUMENT))
        );
    }

    #[test]
    fn a_cancelled_bound_is_a_stop() {
        let (limits, storage) = test_context();
        let numbers = Numbers::under(&limits, &storage);
        let x = number(100, &numbers);
        limits.cancel().cancel(CancelCause::Requested);
        assert!(matches!(
            ln(&x, &limits, &storage),
            Err(BoundsFailure::Stopped(_))
        ));
        assert!(matches!(
            exp_neg(&x, &limits, &storage),
            Err(BoundsFailure::Stopped(_))
        ));
    }

    /// `ln(2^-40) = −40 ln 2`, bracketed within `2^-64` although the binary
    /// exponent is large.
    #[test]
    fn ln_of_a_large_binary_exponent_stays_within_two_to_the_minus_64() {
        let (limits, storage) = test_context();
        let numbers = Numbers::under(&limits, &storage);
        // 40 ln 2 = 27.7258872223978123766892848583270627230200053744…
        let lower = decimal("-277258872223978123766892848583270627231", 37, &numbers);
        let upper = decimal("-277258872223978123766892848583270627230", 37, &numbers);
        let x = epsilon(40, &numbers).expect("2^-40");
        within(
            &ln(&x, &limits, &storage).expect("ln 2^-40"),
            &lower,
            &upper,
            &numbers,
        );
        let big = numbers
            .rational(&power_of_two(200, &numbers).expect("2^200"))
            .expect("2^200");
        let width = ln(&big, &limits, &storage).expect("ln 2^200");
        assert!(width_below(&width, 64, &numbers));
    }

    #[trace("FSpec-FR-420-AC-2", "FSpec-FR-408-AC-21")]
    #[test]
    fn exp_neg_brackets_its_true_value() {
        // Each computed bracket contains a 180-digit bracket of the true
        // value, is at most 2^-480 wide, and lies inside the 39-digit bracket
        // the criterion states. The 180-digit brackets were computed
        // independently (Python `decimal`, 220 digits) and checked with `bc`.
        let (limits, storage) = test_context();
        let numbers = Numbers::under(&limits, &storage);
        let bracket = |x: i64| exp_neg(&number(x, &numbers), &limits, &storage).expect("a bracket");
        let check = |x: i64, truth: (&str, &str, u64), stated: (&str, &str, u64)| {
            let bounds = bracket(x);
            let (truth_lower, truth_upper) = (
                decimal(truth.0, truth.2, &numbers),
                decimal(truth.1, truth.2, &numbers),
            );
            assert!(
                at_most(&bounds.lower, &truth_lower, &numbers),
                "e^-{x} lower bound above the value"
            );
            assert!(
                at_most(&truth_upper, &bounds.upper, &numbers),
                "e^-{x} upper bound below the value"
            );
            assert!(
                width_below(&bounds, 480, &numbers),
                "e^-{x} wider than 2^-480"
            );
            assert!(
                at_most(
                    &decimal(stated.0, stated.2, &numbers),
                    &bounds.lower,
                    &numbers
                ) && at_most(
                    &bounds.upper,
                    &decimal(stated.1, stated.2, &numbers),
                    &numbers
                ),
                "e^-{x} outside the stated bracket"
            );
        };
        let exact = |x: i64, lower: Rational, upper: Rational| {
            let bounds = bracket(x);
            assert_eq!((&*bounds.lower, &*bounds.upper), (&lower, &upper), "e^-{x}");
        };
        let tiny = || epsilon(512, &numbers).expect("2^-512");
        exact(0, number(1, &numbers), number(1, &numbers));
        exact(512, number(0, &numbers), tiny());
        exact(600, number(0, &numbers), tiny());
        // e^-1 = 0.36787944117144232159552377016146086744581113103176…
        check(
            1,
            (
                "367879441171442321595523770161460867445811131031767834507836801697461495744899803357147274345919643746627325276843995208246975792790129008626653589494098783092194367377338115048638",
                "367879441171442321595523770161460867445811131031767834507836801697461495744899803357147274345919643746627325276843995208246975792790129008626653589494098783092194367377338115048639",
                180,
            ),
            (
                "367879441171442321595523770161460867445",
                "367879441171442321595523770161460867446",
                39,
            ),
        );
        // e^-10 = 0.0000453999297624848515355915155605506102379180888…
        check(
            10,
            (
                "453999297624848515355915155605506102379180888665649692590713056509994216143022816525250045459477823217080550896860284929451991172445203888371833477094145675609909092170073639701810",
                "453999297624848515355915155605506102379180888665649692590713056509994216143022816525250045459477823217080550896860284929451991172445203888371833477094145675609909092170073639701811",
                184,
            ),
            (
                "453999297624848515355915155605506102379",
                "453999297624848515355915155605506102380",
                43,
            ),
        );
    }
}
