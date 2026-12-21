// SPDX-License-Identifier: AGPL-3.0-or-later
//! Outward rounding of enclosure bounds to multiples of `2^-bits` (FR-1019
//! "Arithmetic") and the exact grid arithmetic the refutation search uses.

use crate::{
    model_kernel::{Resources, Stop},
    numeric::Numbers,
};
use filament_exact::{Integer, Rational};
use fsl_replay::{HybridBox, HybridInterval};

fn power(bits: u32, numbers: Numbers<'_>) -> Result<Integer, filament_exact::Stop> {
    numbers.power_of_two(u64::from(bits))
}

/// The greatest multiple of `2^-bits` not above `value`.
pub(crate) fn floor_to(
    value: &Rational,
    bits: u32,
    numbers: Numbers<'_>,
) -> Result<Rational, filament_exact::Stop> {
    let scale = power(bits, numbers)?;
    let scaled = numbers.mul(value, &numbers.from_integer(&scale)?)?;
    let (floor, _) = numbers.floor_divide(scaled.numerator(), scaled.denominator())?;
    numbers.ratio(&floor, &scale)
}

/// The least multiple of `2^-bits` not below `value`.
pub(crate) fn ceil_to(
    value: &Rational,
    bits: u32,
    numbers: Numbers<'_>,
) -> Result<Rational, filament_exact::Stop> {
    let scale = power(bits, numbers)?;
    let scaled = numbers.mul(value, &numbers.from_integer(&scale)?)?;
    let (floor, rest) = numbers.floor_divide(scaled.numerator(), scaled.denominator())?;
    let up = if rest.is_zero() {
        floor
    } else {
        numbers.integer(filament_exact::IntegerArithmetic::Add(
            &floor,
            &Integer::one(),
        ))?
    };
    numbers.ratio(&up, &scale)
}

/// `interval` with each bounded end rounded outward.
pub(crate) fn round_interval(
    interval: &HybridInterval,
    bits: u32,
    resources: &Resources<'_>,
) -> Result<HybridInterval, Stop> {
    let numbers = resources.numbers();
    Ok(HybridInterval {
        lower: interval
            .lower
            .as_ref()
            .map(|q| floor_to(q, bits, numbers))
            .transpose()?,
        upper: interval
            .upper
            .as_ref()
            .map(|q| ceil_to(q, bits, numbers))
            .transpose()?,
    })
}

/// `bx` rounded outward.
pub(crate) fn box_round(
    bx: &HybridBox,
    bits: u32,
    resources: &Resources<'_>,
) -> Result<HybridBox, Stop> {
    bx.iter()
        .map(|x| round_interval(x, bits, resources))
        .collect()
}

fn eighth(width: &Rational, numbers: Numbers<'_>) -> Result<Rational, filament_exact::Stop> {
    numbers.mul(
        width,
        &numbers.ratio(&Integer::one(), &Integer::from(8_i64))?,
    )
}

/// `bx` widened by one eighth of each width plus `2^-bits`, rounded outward
/// (FR-1019 "Dwells").
pub(crate) fn widen(
    bx: &HybridBox,
    bits: u32,
    resources: &Resources<'_>,
) -> Result<HybridBox, Stop> {
    let numbers = resources.numbers();
    let epsilon = numbers.ratio(&Integer::one(), &power(bits, numbers)?)?;
    bx.iter()
        .map(|x| -> Result<HybridInterval, Stop> {
            Ok(match (&x.lower, &x.upper) {
                (Some(lower), Some(upper)) => {
                    let width = numbers.sub(upper, lower)?;
                    let margin = numbers.add(&eighth(&width, numbers)?, &epsilon)?;
                    HybridInterval {
                        lower: Some(floor_to(&numbers.sub(lower, &margin)?, bits, numbers)?),
                        upper: Some(ceil_to(&numbers.add(upper, &margin)?, bits, numbers)?),
                    }
                }
                _ => HybridInterval {
                    lower: x
                        .lower
                        .as_ref()
                        .map(|value| numbers.copy(value))
                        .transpose()?,
                    upper: x
                        .upper
                        .as_ref()
                        .map(|value| numbers.copy(value))
                        .transpose()?,
                },
            })
        })
        .collect()
}

/// Whether every end of `bx` is bounded.
pub(crate) fn bounded(bx: &HybridBox, resources: &Resources<'_>) -> Result<bool, Stop> {
    for interval in bx {
        resources.poll()?;
        if interval.lower.is_none() || interval.upper.is_none() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The midpoint of a bounded box, per variable.
pub(crate) fn midpoint(
    bx: &HybridBox,
    resources: &Resources<'_>,
) -> Result<Option<Vec<Rational>>, Stop> {
    let numbers = resources.numbers();
    let half = numbers.ratio(&Integer::one(), &Integer::from(2_i64))?;
    let mut result = Vec::with_capacity(bx.len());
    for interval in bx {
        resources.poll()?;
        let (Some(lower), Some(upper)) = (&interval.lower, &interval.upper) else {
            return Ok(None);
        };
        let sum = numbers.add(lower, upper)?;
        result.push(numbers.mul(&sum, &half)?);
    }
    Ok(Some(result))
}

/// A bounded box's lower or upper corner.
pub(crate) fn corner(
    bx: &HybridBox,
    upper: bool,
    resources: &Resources<'_>,
) -> Result<Option<Vec<Rational>>, Stop> {
    let numbers = resources.numbers();
    let mut result = Vec::with_capacity(bx.len());
    for interval in bx {
        resources.poll()?;
        let value = if upper {
            &interval.upper
        } else {
            &interval.lower
        };
        let Some(value) = value.as_ref() else {
            return Ok(None);
        };
        result.push(numbers.copy(value)?);
    }
    Ok(Some(result))
}

/// The least integer `n` with `n * 2^-bits >= value`, as a non-negative
/// integer (0 for a negative value).
pub(crate) fn grid_count(
    value: &Rational,
    bits: u32,
    numbers: Numbers<'_>,
) -> Result<Integer, filament_exact::Stop> {
    let up = numbers.mul(
        &ceil_to(value, bits, numbers)?,
        &numbers.from_integer(&power(bits, numbers)?)?,
    )?;
    if up.numerator().is_negative() {
        Ok(Integer::zero())
    } else {
        numbers.copy_integer(up.numerator())
    }
}

/// `n * 2^-bits`.
pub(crate) fn grid_point(
    n: &Integer,
    bits: u32,
    numbers: Numbers<'_>,
) -> Result<Rational, filament_exact::Stop> {
    numbers.ratio(n, &power(bits, numbers)?)
}

/// `floor((a + b) / 2)`.
pub(crate) fn mid(
    a: &Integer,
    b: &Integer,
    numbers: Numbers<'_>,
) -> Result<Integer, filament_exact::Stop> {
    let sum = numbers.integer(filament_exact::IntegerArithmetic::Add(a, b))?;
    Ok(numbers.floor_divide(&sum, &Integer::from(2_i64))?.0)
}
