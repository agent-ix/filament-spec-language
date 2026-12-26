// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-408 "Exact rational bounds" (ADR-024 ST-9): a lower and an
//! upper rational bound on each logarithm, square root and standard normal
//! quantile EN-4 uses, computed in integer arithmetic by the method FSpec
//! states, so every rounded quantity can be rounded outward.

use filament_exact::{Rational, Stop};
use filament_semantic_value::catalog::InternalFault;
pub(crate) use fsl_eval::simulation::bounds::{ln, Bounds as StoredBounds, BoundsFailure};
use num_bigint::BigInt;
use num_integer::Integer as _;

use super::numbers::Numbers;

/// The bit precision of every series tail bound: a series stops once its
/// tail is below `2^-70` (FSpec FR-408).
const TAIL_BITS: u64 = 70;
/// The fixed-point scale of a square-root bound: `⌊√⌊x · 2^140⌋⌋ / 2^70`.
const SQRT_BITS: u64 = 70;
/// The width the normal-quantile bisection narrows its bracket below:
/// `2^-65`, half FSpec's `2^-64`, leaving the other half for the `Φ`
/// bounds' own width.
const QUANTILE_BITS: u64 = 65;
/// The largest upper end the normal-quantile search tries: `1 − Φ(16) <
/// 10^-57`, so a smaller `δ` is refused rather than searched.
const QUANTILE_CEILING: i64 = 16;

const DIVISOR: InternalFault = InternalFault::new("statistical-bounds", "nonzero-divisor");
const ROOT_ARGUMENT: InternalFault =
    InternalFault::new("statistical-bounds", "non-negative-root-argument");

/// Why the normal quantile has no bound EN-4 can use.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum QuantileFailure {
    /// `δ` is too small for the `Φ` bounds' precision to separate
    /// `1 − δ` from 1.
    BeyondPrecision,
    /// An arithmetic invariant broke.
    Fault(InternalFault),
    /// The kernel stopped the exact arithmetic: no bound is decided.
    Stopped(Stop),
}

impl From<InternalFault> for QuantileFailure {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for QuantileFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<BoundsFailure> for QuantileFailure {
    fn from(failure: BoundsFailure) -> Self {
        match failure {
            BoundsFailure::Fault(fault) => Self::Fault(fault),
            BoundsFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// A lower and an upper bound on one real number.
pub(crate) struct Interval {
    /// At most the true value.
    pub(crate) lower: Rational,
    /// At least the true value.
    pub(crate) upper: Rational,
}

/// `numerator / denominator`.
pub(crate) fn quotient(
    numerator: &Rational,
    denominator: &Rational,
    n: &Numbers<'_>,
) -> Result<Rational, BoundsFailure> {
    Ok(n.div(numerator, denominator)?.ok_or(DIVISOR)?)
}

/// `2^-bits`.
fn epsilon(bits: u64, n: &Numbers<'_>) -> Result<Rational, Stop> {
    n.over_power_of_two(&n.int(1)?, bits)
}

/// Bounds on `√x` for a rational `x >= 0`: the integer square root of
/// `⌊x · 2^140⌋` and its successor, each scaled by `2^-70`.
pub(crate) fn sqrt(x: &Rational, n: &Numbers<'_>) -> Result<Interval, BoundsFailure> {
    sqrt_at(x, SQRT_BITS, n)
}

/// `√x` bounded as [`sqrt`] at the fixed-point scale `2^-bits`.
fn sqrt_at(x: &Rational, bits: u64, n: &Numbers<'_>) -> Result<Interval, BoundsFailure> {
    if n.lt(x, &n.int(0)?)? {
        return Err(ROOT_ARGUMENT.into());
    }
    let scaled = n.big(x.numerator())? << (2 * bits);
    let floor = scaled.div_floor(&n.big(x.denominator())?);
    let root = floor.sqrt();
    Ok(Interval {
        lower: n.over_power_of_two(&n.rational_of(&root)?, bits)?,
        upper: n.over_power_of_two(&n.rational_of(&(root + 1))?, bits)?,
    })
}

/// Bounds on an alternating series whose terms decrease in magnitude past
/// `partial`: the partial sum and the partial sum plus the next, signed,
/// term.
fn alternating(partial: Rational, next_term: &Rational, n: &Numbers<'_>) -> Result<Interval, Stop> {
    let other = n.add(&partial, next_term)?;
    Ok(if n.lt(&other, &partial)? {
        Interval {
            lower: other,
            upper: partial,
        }
    } else {
        Interval {
            lower: partial,
            upper: other,
        }
    })
}

/// `atan(x) = Σ (−1)^n x^(2n+1) / (2n + 1)` for `0 < x < 1`, summed until
/// the next term is below `2^-bits`.
fn atan(x: &Rational, bits: u64, n: &Numbers<'_>) -> Result<Interval, BoundsFailure> {
    let square = n.mul(x, x)?;
    let limit = epsilon(bits, n)?;
    let mut power = n.copy(x)?;
    let mut sum = n.int(0)?;
    let mut index: i64 = 0;
    loop {
        n.poll()?;
        let term = quotient(&power, &n.int(2 * index + 1)?, n)?;
        sum = if index % 2 == 0 {
            n.add(&sum, &term)?
        } else {
            n.sub(&sum, &term)?
        };
        power = n.mul(&power, &square)?;
        let next = quotient(&power, &n.int(2 * index + 3)?, n)?;
        if n.lt(&next, &limit)? {
            let signed = if index % 2 == 0 { n.neg(&next)? } else { next };
            return Ok(alternating(sum, &signed, n)?);
        }
        index += 1;
    }
}

/// `π = 16 · atan(1/5) − 4 · atan(1/239)` (Machin), each tail below
/// `2^-bits`.
fn pi(bits: u64, n: &Numbers<'_>) -> Result<Interval, BoundsFailure> {
    let fifth = atan(&quotient(&n.int(1)?, &n.int(5)?, n)?, bits, n)?;
    let small = atan(&quotient(&n.int(1)?, &n.int(239)?, n)?, bits, n)?;
    let (sixteen, four) = (n.int(16)?, n.int(4)?);
    Ok(Interval {
        lower: n.sub(
            &n.mul(&fifth.lower, &sixteen)?,
            &n.mul(&small.upper, &four)?,
        )?,
        upper: n.sub(
            &n.mul(&fifth.upper, &sixteen)?,
            &n.mul(&small.lower, &four)?,
        )?,
    })
}

/// Bounds on `1/√(2π)` at precision `2^-bits`.
fn inverse_root_two_pi(bits: u64, n: &Numbers<'_>) -> Result<Interval, BoundsFailure> {
    let pi = pi(bits, n)?;
    let two = n.int(2)?;
    let lower_root = sqrt_at(&n.mul(&pi.lower, &two)?, bits, n)?.lower;
    let upper_root = sqrt_at(&n.mul(&pi.upper, &two)?, bits, n)?.upper;
    let one = n.int(1)?;
    Ok(Interval {
        lower: quotient(&one, &upper_root, n)?,
        upper: quotient(&one, &lower_root, n)?,
    })
}

/// Bounds on `Φ(z) = 1/2 + c · Σ (−1)^n z^(2n+1) / (2^n n! (2n + 1))` for
/// `z >= 0`, `c` bounded by [`inverse_root_two_pi`]. The series stops at the
/// first term past `z²` whose successor is below `2^-bits`; from there its
/// terms decrease in magnitude, so the partial sum and the next term bound
/// it.
fn phi(z: &Rational, c: &Interval, bits: u64, n: &Numbers<'_>) -> Result<Interval, BoundsFailure> {
    let series = phi_series(z, bits, n)?;
    let zero = n.int(0)?;
    let product_lower = if n.ge(&series.lower, &zero)? {
        n.mul(&c.lower, &series.lower)?
    } else {
        n.mul(&c.upper, &series.lower)?
    };
    let product_upper = if n.ge(&series.upper, &zero)? {
        n.mul(&c.upper, &series.upper)?
    } else {
        n.mul(&c.lower, &series.upper)?
    };
    let half = quotient(&n.int(1)?, &n.int(2)?, n)?;
    Ok(Interval {
        lower: n.add(&half, &product_lower)?,
        upper: n.add(&half, &product_upper)?,
    })
}

/// `Σ (−1)^n z^(2n+1) / (2^n n! (2n + 1))` bounded as [`phi`] states, summed
/// in integers over one running common denominator, so no partial sum is
/// reduced: with `z = p/q`, term `n` is `p^(2n+1) / (q^(2n+1) 2^n n! (2n+1))`,
/// and the denominator `q^(2n+1) 2^n n! · lcm(1, 3, …, 2n + 1)` grows by an
/// integer factor at each step.
fn phi_series(z: &Rational, bits: u64, n: &Numbers<'_>) -> Result<Interval, BoundsFailure> {
    use num_traits::One;
    let p = n.big(z.numerator())?;
    let q = n.big(z.denominator())?;
    let (p_square, q_square) = (&p * &p, &q * &q);
    // `z²` rounded up, for the monotone-tail condition `n + 1 >= z²`.
    let square_ceiling = p_square.div_ceil(&q_square);
    // `base = q^(2n+1) 2^n n!`, `odd = lcm(1, 3, …, 2n + 1)`, the running
    // sum is `sum / (base · odd)`, and `power = p^(2n+1)`.
    let mut base = q;
    let mut odd = BigInt::one();
    let mut power = p;
    let mut sum = power.clone();
    let mut index: u64 = 0;
    loop {
        n.poll()?;
        let step = BigInt::from(2 * (index + 1));
        let next_odd = BigInt::from(2 * index + 3);
        let next_base = &base * &q_square * &step;
        let next_power = &power * &p_square;
        // The next term `next_power / (next_base (2n + 3))` against `2^-bits`.
        let small = (&next_power << bits) < &next_base * &next_odd;
        if small && BigInt::from(index + 1) >= square_ceiling {
            let denominator = &base * &odd;
            let partial = n.ratio_of(&sum, &denominator)?;
            let next = n.ratio_of(&next_power, &(next_base * next_odd))?;
            let signed = if index.is_multiple_of(2) {
                n.neg(&next)?
            } else {
                next
            };
            return Ok(alternating(partial, &signed, n)?);
        }
        let gcd = odd.gcd(&next_odd);
        let widened = &next_odd / &gcd;
        let next_lcm = &odd * &widened;
        // Rescale the sum to the new denominator `next_base · next_lcm`.
        sum = sum * &q_square * &step * &widened;
        let term = &next_power * (&next_lcm / &next_odd);
        if index.is_multiple_of(2) {
            sum -= term;
        } else {
            sum += term;
        }
        base = next_base;
        odd = next_lcm;
        power = next_power;
        index += 1;
    }
}

/// The `Φ` precision that keeps the quantile within `2^-65` of `z_{1−δ}`
/// for any `z_{1−δ} <= upper`.
///
/// A `Φ` bound of width `W` places the bisection's lower end within
/// `W / φ(z)` of the quantile, and `φ` falls as `z` grows:
/// `log2(1/φ(z)) < 3z²/4 + 2`. FSpec FR-408's `2^-70` tails give `W` near
/// `2^-68`, which meets `2^-64` only while `φ(z)` is large (`δ` near 1/100);
/// at `δ = 10^-10` it misses by a factor of about `4·10^6`. So the tails
/// deepen by `3·upper²/4` bits, plus 2 for the factor `W` carries from `c`
/// and the series, making `W / φ(z) <= 2^-65`.
fn quantile_bits(upper: &Rational, n: &Numbers<'_>) -> Result<u64, Stop> {
    let scaled = n.mul(&n.mul(upper, upper)?, &n.int(3)?)?;
    let ceiling = n.ceiling(&n.over_power_of_two(&scaled, 2)?)?;
    Ok(TAIL_BITS + ceiling.to_u64().map_or(256, |extra| extra.min(256)) + 2)
}

/// An upper bound on the standard normal quantile `z_{1−δ}` for
/// `0 < δ < 1`, within `2^-64` of it: bisection over rationals on `Φ`,
/// keeping as the upper end a point whose lower `Φ` bound reaches `1 − δ`,
/// until the bracket is narrower than `2^-65`, with `Φ` bounded at
/// [`quantile_bits`]. The upper end is never below 0, so it bounds a
/// negative quantile too.
pub(crate) fn normal_quantile_upper(
    delta: &Rational,
    n: &Numbers<'_>,
) -> Result<Rational, QuantileFailure> {
    let target = n.sub(&n.int(1)?, delta)?;
    let mut lower = n.int(0)?;
    let mut upper = n.int(1)?;
    let ceiling = n.int(QUANTILE_CEILING)?;
    let two = n.int(2)?;
    loop {
        n.poll()?;
        let bits = quantile_bits(&upper, n)?;
        let c = inverse_root_two_pi(bits, n)?;
        if n.ge(&phi(&upper, &c, bits, n)?.lower, &target)? {
            break;
        }
        if n.ge(&upper, &ceiling)? {
            return Err(QuantileFailure::BeyondPrecision);
        }
        let doubled = n.mul(&upper, &two)?;
        lower = std::mem::replace(&mut upper, doubled);
    }
    // `φ` is least at the bracket's upper end, so its precision covers the
    // whole bracket.
    let bits = quantile_bits(&upper, n)?;
    let c = inverse_root_two_pi(bits, n)?;
    let width = epsilon(QUANTILE_BITS, n)?;
    while n.ge(&n.sub(&upper, &lower)?, &width)? {
        n.poll()?;
        let middle = n.over_power_of_two(&n.add(&lower, &upper)?, 1)?;
        if n.ge(&phi(&middle, &c, bits, n)?.lower, &target)? {
            upper = middle;
        } else {
            lower = middle;
        }
    }
    Ok(upper)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::statistical::numbers::fixture::Run;

    /// `numerator / 10^digits` from a decimal digit string.
    fn decimal(digits: &str, scale: u64, n: &Numbers<'_>) -> Rational {
        let value = n
            .integer(&BigInt::parse_bytes(digits.as_bytes(), 10).expect("decimal digits"))
            .expect("an integer");
        n.rational(&value)
            .and_then(|whole| whole.divided_by_power_of_ten(scale, n.bounds(), n.storage()))
            .expect("a decimal")
    }

    fn within(bounds: &Interval, truth_lower: &Rational, truth_upper: &Rational, n: &Numbers<'_>) {
        assert!(
            n.le(&bounds.lower, truth_lower).expect("order"),
            "lower bound above the value"
        );
        assert!(
            n.ge(&bounds.upper, truth_upper).expect("order"),
            "upper bound below the value"
        );
        let width = n.sub(&bounds.upper, &bounds.lower).expect("width");
        assert!(
            n.lt(&width, &epsilon(64, n).expect("epsilon"))
                .expect("order"),
            "bounds wider than 2^-64"
        );
    }

    #[test]
    fn sqrt_bounds_bracket_an_irrational_root() {
        let run = Run::new();
        let n = run.numbers();
        // √2 = 1.41421356237309504880168872420969807856967187537694…
        let lower = decimal("141421356237309504880168872420969807856", 38, &n);
        let upper = decimal("141421356237309504880168872420969807857", 38, &n);
        within(
            &sqrt(&n.int(2).expect("2"), &n).expect("√2"),
            &lower,
            &upper,
            &n,
        );
        let exact = sqrt(&n.int(9).expect("9"), &n).expect("√9");
        assert_eq!(exact.lower, n.int(3).expect("3"));
        assert!(n.gt(&exact.upper, &n.int(3).expect("3")).expect("order"));
    }

    #[test]
    fn pi_is_bracketed() {
        let run = Run::new();
        let n = run.numbers();
        // π = 3.14159265358979323846264338327950288419716939937510…
        let lower = decimal("314159265358979323846264338327950288419", 38, &n);
        let upper = decimal("314159265358979323846264338327950288420", 38, &n);
        within(&pi(TAIL_BITS, &n).expect("π"), &lower, &upper, &n);
    }

    /// The quantile's upper end lies at or above `z_{1−δ}` and within
    /// `2^-64` of it, at `δ = 1/100` (FSpec FR-408-AC-12's
    /// `z_0.99 ≈ 2.3263478740`) and at `δ = 10^-10`, where `φ(z)` is small.
    #[test]
    fn the_upper_normal_quantile_is_within_two_to_the_minus_64() {
        let run = Run::new();
        let n = run.numbers();
        let tenth = |power: u64| {
            n.int(1)
                .and_then(|one| one.divided_by_power_of_ten(power, n.bounds(), n.storage()))
                .expect("10^-power")
        };
        for (delta, digits) in [
            (
                quotient(&n.int(1).expect("1"), &n.int(100).expect("100"), &n).expect("1/100"),
                "2326347874040841100885606163346911723351817",
            ),
            (tenth(10), "6361340902404056204695375828265221679203937"),
        ] {
            let z = normal_quantile_upper(&delta, &n).expect("a quantile");
            let lower = decimal(digits, 42, &n);
            let upper = n.add(&lower, &tenth(42)).expect("sum");
            assert!(
                n.ge(&z, &upper).expect("order"),
                "the upper end is below the quantile"
            );
            let gap = n.sub(&z, &lower).expect("gap");
            assert!(
                n.lt(&gap, &epsilon(64, &n).expect("epsilon"))
                    .expect("order"),
                "the upper end is not within 2^-64"
            );
        }
    }

    /// `1 − Φ(16) ≈ 2^-190`: a `δ` below it is refused, not searched.
    #[test]
    fn a_delta_beyond_the_search_ceiling_is_refused() {
        let run = Run::new();
        let n = run.numbers();
        let delta = epsilon(200, &n).expect("2^-200");
        assert_eq!(
            normal_quantile_upper(&delta, &n),
            Err(QuantileFailure::BeyondPrecision)
        );
    }
}
