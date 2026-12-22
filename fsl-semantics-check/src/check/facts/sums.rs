// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prefix-sum interval helpers for the definedness walk (FR-046).

use super::*;
use filament_exact::{Decimal, DivisionProfile};

#[implements("FR-046-AC-5")]
pub(super) fn rational_sum_prefixes(
    summand: &RationalDomain,
    result: &RationalDomain,
    size: &Interval,
    exact: Exact<'_>,
) -> Result<Option<Interval>, Stop> {
    let maximum = match &size.upper {
        End::Finite(maximum) => maximum,
        End::PositiveInfinity | End::NegativeInfinity => return Ok(None),
    };
    let minimum = match &size.lower {
        End::Finite(minimum) => minimum,
        End::PositiveInfinity | End::NegativeInfinity => return Ok(None),
    };
    let zero_admitted = || exact.contains_rational(result, &exact.of_integer(&Integer::zero())?);
    if maximum.is_zero() {
        return if zero_admitted()? {
            Interval::point(&Integer::zero(), &exact).map(Some)
        } else {
            Ok(None)
        };
    }
    if *maximum == Integer::one() {
        let empty_prefix_is_admitted = *minimum > Integer::zero() || zero_admitted()?;
        return if empty_prefix_is_admitted
            && result.contains_domain(summand, exact.bounds(), exact.storage())?
        {
            Interval::of_domain(summand.numerator(), exact).map(Some)
        } else {
            Ok(None)
        };
    }
    // A prefix of k fractions whose denominators are at most D has an
    // unreduced common denominator at most D^k. Its numerator over that
    // denominator is at most k * A * D^(k-1), where A bounds the absolute
    // summand numerator. Reducing the rational can only shrink both bounds.
    let denominator = summand.denominator().upper();
    if *denominator < Integer::one() || *result.denominator().lower() > Integer::one() {
        return Ok(None);
    }
    let empty_prefix_is_admitted = *minimum > Integer::zero() || zero_admitted()?;
    let (lowest, highest) = (
        exact.abs(summand.numerator().lower())?,
        exact.abs(summand.numerator().upper())?,
    );
    let numerator_factor = exact.mul(exact.max(&lowest, &highest)?, maximum)?;
    let numerator_power = if numerator_factor.is_zero() {
        Some(Integer::one())
    } else {
        let allowed_magnitude = if *summand.numerator().lower() >= Integer::zero() {
            exact.copy(result.numerator().upper())?
        } else if *summand.numerator().upper() <= Integer::zero() {
            exact.abs(result.numerator().lower())?
        } else {
            exact.min_copy(
                &exact.abs(result.numerator().lower())?,
                &exact.abs(result.numerator().upper())?,
            )?
        };
        let denominator_power_limit = exact.quotient(
            DivisionProfile::Truncating,
            &allowed_magnitude,
            &numerator_factor,
        )?;
        bounded_power(
            denominator,
            &exact.sub(maximum, &Integer::one())?,
            &denominator_power_limit,
            exact,
        )?
    };
    let product_bound = match (
        bounded_power(denominator, maximum, result.denominator().upper(), exact)?,
        numerator_power,
    ) {
        (Some(denominator_power), Some(numerator_power)) => Some((
            denominator_power,
            exact.mul(&numerator_factor, &numerator_power)?,
        )),
        _ => None,
    };
    // The product bound is only sufficient. When it fails, fall back to the
    // least common multiple of the denominator range: every admitted
    // denominator divides it, so it is also a common denominator, and every
    // summand numerator over it is at most A * lcm / smallest denominator.
    // That multiple can be smaller or larger than the product bound.
    let (denominator_power, maximum_numerator) = match product_bound {
        Some(bound) => bound,
        None => {
            let smallest = summand.denominator().lower();
            let Some(common) =
                range_lcm(smallest, denominator, result.denominator().upper(), exact)?
            else {
                return Ok(None);
            };
            if smallest.is_zero() {
                return Ok(None);
            }
            let scaled = exact.quotient(DivisionProfile::Truncating, &common, smallest)?;
            let maximum_numerator = exact.mul(&numerator_factor, &scaled)?;
            (common, maximum_numerator)
        }
    };
    let possible = if *summand.numerator().lower() >= Integer::zero() {
        Interval {
            lower: End::Finite(Integer::zero()),
            upper: End::Finite(maximum_numerator),
        }
    } else if *summand.numerator().upper() <= Integer::zero() {
        Interval {
            lower: End::Finite(exact.neg(&maximum_numerator)?),
            upper: End::Finite(Integer::zero()),
        }
    } else {
        Interval {
            lower: End::Finite(exact.neg(&maximum_numerator)?),
            upper: End::Finite(maximum_numerator),
        }
    };
    let required_numerator = Interval::of_domain(result.numerator(), exact)?;
    Ok((empty_prefix_is_admitted
        && denominator_power >= Integer::one()
        && possible.within(&required_numerator))
    .then_some(possible))
}

#[implements("FR-046-AC-5")]
/// The least common multiple of every integer in `[lower, upper]`, or `None`
/// once it exceeds `limit`.
fn range_lcm(
    lower: &Integer,
    upper: &Integer,
    limit: &Integer,
    exact: Exact<'_>,
) -> Result<Option<Integer>, Stop> {
    let mut common = Integer::one();
    let mut next = exact.copy(lower)?;
    while next <= *upper {
        let divisor = gcd(&common, &next, exact)?;
        if divisor.is_zero() {
            return Ok(None);
        }
        common = exact.mul(
            &exact.quotient(DivisionProfile::Truncating, &common, &divisor)?,
            &next,
        )?;
        if common > *limit {
            return Ok(None);
        }
        next = exact.add(&next, &Integer::one())?;
    }
    Ok(Some(common))
}

fn gcd(left: &Integer, right: &Integer, exact: Exact<'_>) -> Result<Integer, Stop> {
    let mut left = exact.copy(left)?;
    let mut right = exact.copy(right)?;
    while !right.is_zero() {
        let remainder = exact.remainder(DivisionProfile::Truncating, &left, &right)?;
        left = right;
        right = remainder;
    }
    Ok(left)
}

/// Compute `base^exponent` only while it stays within `limit`. Exponentiation
/// by squaring keeps large authored cardinalities from turning into linear
/// work during a proof.
fn bounded_power(
    base: &Integer,
    exponent: &Integer,
    limit: &Integer,
    exact: Exact<'_>,
) -> Result<Option<Integer>, Stop> {
    let two = Integer::from(2_u64);
    let mut exponent = exact.copy(exponent)?;
    let mut base = exact.copy(base)?;
    let mut result = Integer::one();
    if result > *limit || base > *limit {
        return Ok(None);
    }
    while !exponent.is_zero() {
        if !exponent.is_even() {
            result = exact.mul(&result, &base)?;
            if result > *limit {
                return Ok(None);
            }
        }
        exponent = exact.quotient(DivisionProfile::Truncating, &exponent, &two)?;
        if !exponent.is_zero() {
            base = exact.mul(&base, &base)?;
            if base > *limit {
                return Ok(None);
            }
        }
    }
    Ok(Some(result))
}

#[implements("FR-046-AC-5")]
pub(super) fn decimal_sum_prefixes(
    summand: &DecimalType,
    result: &DecimalType,
    size: &Interval,
    exact: Exact<'_>,
) -> Result<Option<Interval>, Stop> {
    let maximum = match &size.upper {
        End::Finite(maximum) => maximum,
        End::PositiveInfinity | End::NegativeInfinity => return Ok(None),
    };
    let minimum = match &size.lower {
        End::Finite(minimum) => minimum,
        End::PositiveInfinity | End::NegativeInfinity => return Ok(None),
    };
    let zero_admitted = |scale: u32| {
        let zero =
            Decimal::from_coefficient(Integer::zero(), scale, exact.bounds(), exact.storage())?;
        result.try_contains(&zero, exact.bounds(), exact.storage())
    };
    if maximum.is_zero() {
        return if zero_admitted(result.min_scale())? {
            Interval::point(&Integer::zero(), &exact).map(Some)
        } else {
            Ok(None)
        };
    }
    if *maximum == Integer::one() && same_decimal_type(summand, result) {
        let empty_prefix_is_admitted =
            *minimum > Integer::zero() || zero_admitted(result.min_scale())?;
        return if empty_prefix_is_admitted {
            Ok(Some(Interval {
                lower: End::Finite(exact.copy(summand.lower())?),
                upper: End::Finite(exact.copy(summand.upper())?),
            }))
        } else {
            Ok(None)
        };
    }
    let scale = summand.max_scale().max(result.min_scale());
    if scale > result.max_scale() {
        return Ok(None);
    }
    // Put each possible summand representation on one exact decimal grid.
    // The selected grid is at least the summand's maximum scale, so every
    // lift is integral and addition stays exact.
    let mut coefficient_lower: Option<Integer> = None;
    let mut coefficient_upper: Option<Integer> = None;
    let (lowest, highest) = (exact.abs(result.lower())?, exact.abs(result.upper())?);
    let coefficient_limit = exact.max(&lowest, &highest)?;
    for coefficient in [summand.lower(), summand.upper()] {
        for source_scale in [summand.min_scale(), summand.max_scale()] {
            let Some(lifted) = bounded_decimal_scale(
                coefficient,
                u64::from(scale - source_scale),
                coefficient_limit,
                exact,
            )?
            else {
                return Ok(None);
            };
            coefficient_lower = Some(match coefficient_lower.take() {
                Some(current) if current <= lifted => current,
                _ => exact.copy(&lifted)?,
            });
            coefficient_upper = Some(match coefficient_upper.take() {
                Some(current) if current >= lifted => current,
                _ => lifted,
            });
        }
    }
    let (Some(coefficient_lower), Some(coefficient_upper)) = (coefficient_lower, coefficient_upper)
    else {
        return Ok(None);
    };
    let coefficients = Interval {
        lower: End::Finite(coefficient_lower),
        upper: End::Finite(coefficient_upper),
    };
    let possible = prefix_sums(&coefficients, size, exact)?;
    // Normalization may remove trailing zeroes before the target's minimum
    // scale is applied. Every normalized coefficient is still between one
    // (or negative one) and the original grid coefficient's magnitude.
    let normalized = fixed_decimal_coefficient_magnitude(summand, maximum, exact)?;
    let one = Integer::one();
    let required = Interval {
        lower: End::Finite(match &possible.lower {
            End::Finite(value) if *value < Integer::zero() => {
                let normalized = match &normalized {
                    Some(magnitude) => exact.neg(magnitude)?,
                    None => Integer::one(),
                };
                exact.min_copy(value, &normalized)?
            }
            End::Finite(value) if value.is_zero() => Integer::zero(),
            End::Finite(value) => exact.min_copy(value, normalized.as_ref().unwrap_or(&one))?,
            _ => return Ok(None),
        }),
        upper: End::Finite(match &possible.upper {
            End::Finite(value) if *value > Integer::zero() => {
                exact.max_copy(value, normalized.as_ref().unwrap_or(&one))?
            }
            End::Finite(value) if value.is_zero() => Integer::zero(),
            End::Finite(value) => {
                let normalized = match &normalized {
                    Some(magnitude) => exact.neg(magnitude)?,
                    None => Integer::from(-1_i64),
                };
                exact.max_copy(value, &normalized)?
            }
            _ => return Ok(None),
        }),
    };
    let target_coefficients = Interval {
        lower: End::Finite(exact.copy(result.lower())?),
        upper: End::Finite(exact.copy(result.upper())?),
    };
    let empty_prefix_is_admitted = *minimum > Integer::zero() || zero_admitted(scale)?;
    Ok((empty_prefix_is_admitted && required.within(&target_coefficients)).then_some(possible))
}

/// Align one coefficient without materializing a power larger than the
/// result type's largest admitted coefficient. Zero needs no power at all.
fn bounded_decimal_scale(
    coefficient: &Integer,
    shift: u64,
    result_magnitude: &Integer,
    exact: Exact<'_>,
) -> Result<Option<Integer>, Stop> {
    if coefficient.is_zero() {
        return Ok(Some(Integer::zero()));
    }
    let magnitude = exact.abs(coefficient)?;
    if compare_shifted(
        &magnitude,
        shift,
        result_magnitude,
        exact.bounds(),
        exact.storage(),
    )?
    .is_gt()
    {
        return Ok(None);
    }
    let power = Integer::power_of_ten(shift, exact.bounds(), exact.storage())?;
    let scaled = exact.mul(&magnitude, &power)?;
    Ok(Some(if coefficient.is_negative() {
        exact.neg(&scaled)?
    } else {
        scaled
    }))
}

/// For a singleton coefficient and fewer than five summands, every exact
/// normalized prefix retains at least the coefficient with its trailing tens
/// removed, unless its residual is divisible by five. In that case the
/// conservative unit lower bound remains necessary.
fn fixed_decimal_coefficient_magnitude(
    summand: &DecimalType,
    maximum: &Integer,
    exact: Exact<'_>,
) -> Result<Option<Integer>, Stop> {
    if summand.lower() != summand.upper()
        || summand.lower().is_zero()
        || *maximum >= Integer::from(5_u64)
    {
        return Ok(None);
    }
    let ten = Integer::from(10_u64);
    let five = Integer::from(5_u64);
    let mut magnitude = exact.abs(summand.lower())?;
    while exact
        .remainder(DivisionProfile::Truncating, &magnitude, &ten)?
        .is_zero()
    {
        magnitude = exact.quotient(DivisionProfile::Truncating, &magnitude, &ten)?;
    }
    let remainder = exact.remainder(DivisionProfile::Truncating, &magnitude, &five)?;
    Ok((!remainder.is_zero()).then_some(magnitude))
}
