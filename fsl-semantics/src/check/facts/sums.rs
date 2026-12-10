// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prefix-sum interval helpers for the definedness walk (FR-046).

use super::*;

#[implements("FR-046-AC-5")]
pub(super) fn rational_sum_prefixes(
    summand: &RationalDomain,
    result: &RationalDomain,
    size: &Interval,
) -> Option<Interval> {
    let maximum = match &size.upper {
        End::Finite(maximum) => maximum,
        End::PositiveInfinity | End::NegativeInfinity => return None,
    };
    let minimum = match &size.lower {
        End::Finite(minimum) => minimum,
        End::PositiveInfinity | End::NegativeInfinity => return None,
    };
    if maximum.is_zero() {
        let zero = Rational::from_integer(Integer::zero());
        return result
            .contains(&zero)
            .then(|| Interval::point(&Integer::zero()));
    }
    if maximum == &Integer::one() {
        let empty_prefix_is_admitted =
            minimum > &Integer::zero() || result.contains(&Rational::from_integer(Integer::zero()));
        return (empty_prefix_is_admitted && result.contains_domain(summand))
            .then(|| Interval::of_domain(summand.numerator()));
    }
    // A prefix of k fractions whose denominators are at most D has an
    // unreduced common denominator at most D^k. Its numerator over that
    // denominator is at most k * A * D^(k-1), where A bounds the absolute
    // summand numerator. Reducing the rational can only shrink both bounds.
    let denominator = summand.denominator().upper();
    if denominator < &Integer::one() || result.denominator().lower() > &Integer::one() {
        return None;
    }
    let empty_prefix_is_admitted =
        minimum > &Integer::zero() || result.contains(&Rational::from_integer(Integer::zero()));
    let numerator_magnitude = summand
        .numerator()
        .lower()
        .abs()
        .max(summand.numerator().upper().abs());
    let numerator_factor = numerator_magnitude.mul(maximum);
    let numerator_power = if numerator_factor.is_zero() {
        Some(Integer::one())
    } else {
        let allowed_magnitude = if summand.numerator().lower() >= &Integer::zero() {
            result.numerator().upper().clone()
        } else if summand.numerator().upper() <= &Integer::zero() {
            result.numerator().lower().abs()
        } else {
            result
                .numerator()
                .lower()
                .abs()
                .min(result.numerator().upper().abs())
        };
        let denominator_power_limit = allowed_magnitude
            .div_rem_truncating(NonZeroInteger::try_from(&numerator_factor).ok()?)
            .0;
        bounded_power(
            denominator,
            &maximum.sub(&Integer::one()),
            &denominator_power_limit,
        )
    };
    let product_bound = bounded_power(denominator, maximum, result.denominator().upper())
        .zip(numerator_power)
        .map(|(denominator_power, numerator_power)| {
            (denominator_power, numerator_factor.mul(&numerator_power))
        });
    // The product bound is only sufficient. When it fails, fall back to the
    // least common multiple of the denominator range: every admitted
    // denominator divides it, so it is also a common denominator, and every
    // summand numerator over it is at most A * lcm / smallest denominator.
    // That multiple can be smaller or larger than the product bound.
    let (denominator_power, maximum_numerator) = match product_bound {
        Some(bound) => bound,
        None => {
            let common = range_lcm(
                summand.denominator().lower(),
                denominator,
                result.denominator().upper(),
            )?;
            let scaled = common
                .div_rem_truncating(NonZeroInteger::try_from(summand.denominator().lower()).ok()?)
                .0;
            (common, numerator_factor.mul(&scaled))
        }
    };
    let possible = if summand.numerator().lower() >= &Integer::zero() {
        Interval {
            lower: End::Finite(Integer::zero()),
            upper: End::Finite(maximum_numerator),
        }
    } else if summand.numerator().upper() <= &Integer::zero() {
        Interval {
            lower: End::Finite(maximum_numerator.neg()),
            upper: End::Finite(Integer::zero()),
        }
    } else {
        Interval {
            lower: End::Finite(maximum_numerator.neg()),
            upper: End::Finite(maximum_numerator),
        }
    };
    let required_numerator = Interval::of_domain(result.numerator());
    (empty_prefix_is_admitted
        && denominator_power >= Integer::one()
        && possible.within(&required_numerator))
    .then_some(possible)
}

#[implements("FR-046-AC-5")]
/// The least common multiple of every integer in `[lower, upper]`, or `None`
/// once it exceeds `limit`.
fn range_lcm(lower: &Integer, upper: &Integer, limit: &Integer) -> Option<Integer> {
    let mut common = Integer::one();
    let mut next = lower.clone();
    while &next <= upper {
        let divisor = gcd(&common, &next)?;
        common = common
            .div_rem_truncating(NonZeroInteger::try_from(&divisor).ok()?)
            .0
            .mul(&next);
        if &common > limit {
            return None;
        }
        next = next.add(&Integer::one());
    }
    Some(common)
}

fn gcd(left: &Integer, right: &Integer) -> Option<Integer> {
    let mut left = left.clone();
    let mut right = right.clone();
    while !right.is_zero() {
        let remainder = left
            .div_rem_truncating(NonZeroInteger::try_from(&right).ok()?)
            .1;
        left = right;
        right = remainder;
    }
    Some(left)
}

/// Compute `base^exponent` only while it stays within `limit`. Exponentiation
/// by squaring keeps large authored cardinalities from turning into linear
/// work during a proof.
fn bounded_power(base: &Integer, exponent: &Integer, limit: &Integer) -> Option<Integer> {
    let two = Integer::from(2_u64);
    let divisor = NonZeroInteger::try_from(&two).ok()?;
    let mut exponent = exponent.clone();
    let mut base = base.clone();
    let mut result = Integer::one();
    if &result > limit || &base > limit {
        return None;
    }
    while !exponent.is_zero() {
        let (half, remainder) = exponent.div_rem_truncating(divisor);
        if !remainder.is_zero() {
            result = result.mul(&base);
            if &result > limit {
                return None;
            }
        }
        exponent = half;
        if !exponent.is_zero() {
            base = base.mul(&base);
            if &base > limit {
                return None;
            }
        }
    }
    Some(result)
}

#[implements("FR-046-AC-5")]
pub(super) fn decimal_sum_prefixes(
    summand: &DecimalType,
    result: &DecimalType,
    size: &Interval,
) -> Option<Interval> {
    let maximum = match &size.upper {
        End::Finite(maximum) => maximum,
        End::PositiveInfinity | End::NegativeInfinity => return None,
    };
    let minimum = match &size.lower {
        End::Finite(minimum) => minimum,
        End::PositiveInfinity | End::NegativeInfinity => return None,
    };
    if maximum.is_zero() {
        let zero = filament_exact::Decimal::new(Integer::zero(), result.min_scale());
        return result
            .contains(&zero)
            .then(|| Interval::point(&Integer::zero()));
    }
    if maximum == &Integer::one() && same_decimal_type(summand, result) {
        let zero = filament_exact::Decimal::new(Integer::zero(), result.min_scale());
        let empty_prefix_is_admitted = minimum > &Integer::zero() || result.contains(&zero);
        return empty_prefix_is_admitted.then(|| Interval {
            lower: End::Finite(summand.lower().clone()),
            upper: End::Finite(summand.upper().clone()),
        });
    }
    let scale = summand.max_scale().max(result.min_scale());
    if scale > result.max_scale() {
        return None;
    }
    // Put each possible summand representation on one exact decimal grid.
    // The selected grid is at least the summand's maximum scale, so every
    // lift is integral and addition stays exact.
    let mut coefficient_lower: Option<Integer> = None;
    let mut coefficient_upper: Option<Integer> = None;
    let coefficient_limit = result.lower().abs().max(result.upper().abs());
    for coefficient in [summand.lower(), summand.upper()] {
        for source_scale in [summand.min_scale(), summand.max_scale()] {
            let lifted = bounded_decimal_scale(
                coefficient,
                u64::from(scale - source_scale),
                &coefficient_limit,
            )?;
            coefficient_lower = Some(
                coefficient_lower
                    .map_or_else(|| lifted.clone(), |current| current.min(lifted.clone())),
            );
            coefficient_upper = Some(
                coefficient_upper
                    .map_or_else(|| lifted.clone(), |current| current.max(lifted.clone())),
            );
        }
    }
    let coefficients = Interval {
        lower: End::Finite(coefficient_lower?),
        upper: End::Finite(coefficient_upper?),
    };
    let possible = prefix_sums(&coefficients, size);
    // Normalization may remove trailing zeroes before the target's minimum
    // scale is applied. Every normalized coefficient is still between one
    // (or negative one) and the original grid coefficient's magnitude.
    let required = Interval {
        lower: End::Finite(match &possible.lower {
            End::Finite(value) if value < &Integer::zero() => {
                let normalized = fixed_decimal_coefficient_magnitude(summand, maximum)
                    .map_or_else(Integer::one, |value| value.neg());
                value.min(&normalized).clone()
            }
            End::Finite(value) if value.is_zero() => Integer::zero(),
            End::Finite(value) => {
                let normalized = fixed_decimal_coefficient_magnitude(summand, maximum)
                    .unwrap_or_else(Integer::one);
                value.min(&normalized).clone()
            }
            _ => return None,
        }),
        upper: End::Finite(match &possible.upper {
            End::Finite(value) if value > &Integer::zero() => {
                let normalized = fixed_decimal_coefficient_magnitude(summand, maximum)
                    .unwrap_or_else(Integer::one);
                value.max(&normalized).clone()
            }
            End::Finite(value) if value.is_zero() => Integer::zero(),
            End::Finite(value) => {
                let normalized = fixed_decimal_coefficient_magnitude(summand, maximum)
                    .map_or_else(|| Integer::from(-1_i64), |value| value.neg());
                value.max(&normalized).clone()
            }
            _ => return None,
        }),
    };
    let target_coefficients = Interval {
        lower: End::Finite(result.lower().clone()),
        upper: End::Finite(result.upper().clone()),
    };
    let zero_value = filament_exact::Decimal::new(Integer::zero(), scale);
    let empty_prefix_is_admitted = minimum > &Integer::zero() || result.contains(&zero_value);
    (empty_prefix_is_admitted && required.within(&target_coefficients)).then_some(possible)
}

/// Align one coefficient without materializing a power larger than the
/// result type's largest admitted coefficient. Zero needs no power at all.
fn bounded_decimal_scale(
    coefficient: &Integer,
    shift: u64,
    result_magnitude: &Integer,
) -> Option<Integer> {
    if coefficient.is_zero() {
        return Some(Integer::zero());
    }
    let magnitude = coefficient.abs();
    if compare_shifted(&magnitude, shift, result_magnitude).is_gt() {
        return None;
    }
    let scaled = magnitude.mul(&Integer::power_of_ten(shift));
    Some(if coefficient.is_negative() {
        scaled.neg()
    } else {
        scaled
    })
}

/// For a singleton coefficient and fewer than five summands, every exact
/// normalized prefix retains at least the coefficient with its trailing tens
/// removed, unless its residual is divisible by five. In that case the
/// conservative unit lower bound remains necessary.
fn fixed_decimal_coefficient_magnitude(
    summand: &DecimalType,
    maximum: &Integer,
) -> Option<Integer> {
    if summand.lower() != summand.upper()
        || summand.lower().is_zero()
        || maximum >= &Integer::from(5_u64)
    {
        return None;
    }
    let ten = Integer::from(10_u64);
    let five = Integer::from(5_u64);
    let ten = NonZeroInteger::try_from(&ten).ok()?;
    let five = NonZeroInteger::try_from(&five).ok()?;
    let mut magnitude = summand.lower().abs();
    loop {
        let (quotient, remainder) = magnitude.div_rem_truncating(ten);
        if !remainder.is_zero() {
            break;
        }
        magnitude = quotient;
    }
    let (_, remainder) = magnitude.div_rem_truncating(five);
    (!remainder.is_zero()).then_some(magnitude)
}
