// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact type intervals for Euclidean integer modulus (FR-495).

use crate::check::exact_ops::Exact;
use filament_exact::{DivisionProfile, Integer, OrderingOperator, Stop, ValueType};

/// An impossible arithmetic or interval invariant failed while deriving a
/// type. The caller turns this into a located checker fault.
pub(crate) struct ModuloRangeInvariant;

/// The exact result type of `left mod right`, charging once for each closed
/// form or quotient run examined by `charge`.
pub(crate) fn result_type(
    left: &ValueType,
    right: &ValueType,
    left_range: Option<&(Integer, Integer)>,
    right_range: Option<&(Integer, Integer)>,
    ops: Exact<'_>,
    mut charge: impl FnMut() -> Result<(), crate::check::SemanticCheckRefusal>,
) -> Result<ValueType, ModuloRangeError> {
    let left_bounds = bounded(left, left_range);
    let right_bounds = bounded(right, right_range);

    match (left_bounds, right_bounds) {
        (None, None) => {
            charge().map_err(ModuloRangeError::Refused)?;
            Ok(ValueType::Integer)
        }
        (None, Some((divisor_lower, divisor_upper))) => {
            let maximum = max_abs(ops, divisor_lower, divisor_upper)?;
            if maximum.is_zero() {
                charge().map_err(ModuloRangeError::Refused)?;
                return Ok(ValueType::Integer);
            }
            charge().map_err(ModuloRangeError::Refused)?;
            interval_type(ops, Integer::zero(), ops.sub(&maximum, &Integer::one())?)
        }
        (Some((left_lower, left_upper)), Some((right_lower, right_upper))) => {
            let (minimum, maximum) = nonzero_magnitudes(ops, right_lower, right_upper)?;
            if maximum.is_zero() {
                charge().map_err(ModuloRangeError::Refused)?;
                return Ok(ValueType::Integer);
            }
            let (lower, upper) =
                exact_interval(ops, left_lower, left_upper, &minimum, &maximum, &mut charge)?;
            interval_type(ops, lower, upper)
        }
        (Some((left_lower, left_upper)), None) => {
            if left_lower.is_negative() {
                charge().map_err(ModuloRangeError::Refused)?;
                return Ok(ValueType::Integer);
            }
            if left_upper.is_zero() {
                charge().map_err(ModuloRangeError::Refused)?;
                return interval_type(ops, Integer::zero(), Integer::zero());
            }
            let (walk_lower, walk_upper) = exact_interval(
                ops,
                left_lower,
                left_upper,
                &Integer::one(),
                left_upper,
                &mut charge,
            )?;
            let lower = ops.min_copy(left_lower, &walk_lower)?;
            let upper = ops.max_copy(left_upper, &walk_upper)?;
            interval_type(ops, lower, upper)
        }
    }
}

/// Failure while finding a mathematically valid interval.
pub(crate) enum ModuloRangeError {
    /// The checker work ceiling denied a closed form or quotient run.
    Refused(crate::check::SemanticCheckRefusal),
    /// The kernel stopped an operation on the endpoints.
    Stopped(Stop),
    /// An impossible arithmetic or interval invariant failed.
    Invariant(ModuloRangeInvariant),
}

impl From<Stop> for ModuloRangeError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

fn bounded<'a>(
    value_type: &'a ValueType,
    static_range: Option<&'a (Integer, Integer)>,
) -> Option<(&'a Integer, &'a Integer)> {
    if let Some((lower, upper)) = static_range {
        return Some((lower, upper));
    }
    match value_type {
        ValueType::Int(interval) => Some((interval.lower(), interval.upper())),
        _ => None,
    }
}

fn interval_type(
    ops: Exact<'_>,
    lower: Integer,
    upper: Integer,
) -> Result<ValueType, ModuloRangeError> {
    if !ops.holds(&lower, OrderingOperator::LessOrEqual, &upper)? {
        return Err(ModuloRangeError::Invariant(ModuloRangeInvariant));
    }
    Ok(ValueType::Int(ops.interval(lower, upper)?))
}

fn max_abs(ops: Exact<'_>, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
    ops.max_copy(&ops.abs(left)?, &ops.abs(right)?)
}

/// Magnitudes of every nonzero member of one integer interval.
fn nonzero_magnitudes(
    ops: Exact<'_>,
    lower: &Integer,
    upper: &Integer,
) -> Result<(Integer, Integer), Stop> {
    let minimum = if (lower.is_negative() || lower.is_zero()) && !upper.is_negative() {
        Integer::one()
    } else {
        ops.min_copy(&ops.abs(lower)?, &ops.abs(upper)?)?
    };
    Ok((minimum, max_abs(ops, lower, upper)?))
}

/// The exact Euclidean remainder interval for a finite dividend range and a
/// finite positive divisor-magnitude range.
pub(super) fn exact_interval<F>(
    ops: Exact<'_>,
    lower: &Integer,
    upper: &Integer,
    divisor_lower: &Integer,
    divisor_upper: &Integer,
    charge: &mut F,
) -> Result<(Integer, Integer), ModuloRangeError>
where
    F: FnMut() -> Result<(), crate::check::SemanticCheckRefusal> + ?Sized,
{
    let one = Integer::one();
    let width = ops.add(&ops.sub(upper, lower)?, &one)?;
    if ops.holds(&width, OrderingOperator::GreaterOrEqual, divisor_upper)? {
        charge().map_err(ModuloRangeError::Refused)?;
        return Ok((Integer::zero(), ops.sub(divisor_upper, &one)?));
    }
    if !lower.is_negative() && ops.holds(upper, OrderingOperator::Less, divisor_lower)? {
        charge().map_err(ModuloRangeError::Refused)?;
        return Ok((ops.copy(lower)?, ops.copy(upper)?));
    }

    let full_upper = ops.sub(divisor_upper, &one)?;
    let mut current = ops.copy(divisor_upper)?;
    let mut result_lower: Option<Integer> = None;
    let mut result_upper: Option<Integer> = None;
    loop {
        charge().map_err(ModuloRangeError::Refused)?;
        let lower_quotient = floor_quotient(ops, lower, &current)?;
        let upper_quotient = floor_quotient(ops, upper, &current)?;
        let lower_run = quotient_run_lower(ops, lower, &lower_quotient)?;
        let upper_run = quotient_run_lower(ops, upper, &upper_quotient)?;
        let run_lower = ops.max_copy(divisor_lower, &ops.max_copy(&lower_run, &upper_run)?)?;

        let (run_result_lower, run_result_upper) = if lower_quotient == upper_quotient {
            let lower_at_start = ops.sub(lower, &ops.mul(&lower_quotient, &run_lower)?)?;
            let lower_at_end = ops.sub(lower, &ops.mul(&lower_quotient, &current)?)?;
            let upper_at_start = ops.sub(upper, &ops.mul(&upper_quotient, &run_lower)?)?;
            let upper_at_end = ops.sub(upper, &ops.mul(&upper_quotient, &current)?)?;
            (
                ops.min_copy(&lower_at_start, &lower_at_end)?,
                ops.max_copy(&upper_at_start, &upper_at_end)?,
            )
        } else {
            (Integer::zero(), ops.sub(&current, &one)?)
        };
        include(
            ops,
            &mut result_lower,
            run_result_lower,
            OrderingOperator::Less,
        )?;
        include(
            ops,
            &mut result_upper,
            run_result_upper,
            OrderingOperator::Greater,
        )?;

        if result_lower.as_ref().is_some_and(Integer::is_zero)
            && result_upper.as_ref() == Some(&full_upper)
        {
            break;
        }
        if run_lower == *divisor_lower {
            break;
        }
        current = ops.sub(&run_lower, &one)?;
    }

    match (result_lower, result_upper) {
        (Some(lower), Some(upper)) => Ok((lower, upper)),
        _ => Err(ModuloRangeError::Invariant(ModuloRangeInvariant)),
    }
}

fn floor_quotient(
    ops: Exact<'_>,
    value: &Integer,
    positive_divisor: &Integer,
) -> Result<Integer, ModuloRangeError> {
    if positive_divisor.is_zero() {
        return Err(ModuloRangeError::Invariant(ModuloRangeInvariant));
    }
    Ok(ops.quotient(DivisionProfile::Floor, value, positive_divisor)?)
}

/// Smallest positive divisor magnitude for which `floor(value / d)` remains
/// equal to `quotient` as `d` descends from the current run's upper endpoint.
fn quotient_run_lower(
    ops: Exact<'_>,
    value: &Integer,
    quotient: &Integer,
) -> Result<Integer, ModuloRangeError> {
    let one = Integer::one();
    if quotient.is_zero() {
        return Ok(ops.add(value, &one)?);
    }
    if quotient.is_negative() {
        let truncated = ops.quotient(DivisionProfile::Truncating, value, quotient)?;
        let remainder = ops.remainder(DivisionProfile::Truncating, value, quotient)?;
        return Ok(if remainder.is_zero() {
            truncated
        } else {
            ops.add(&truncated, &one)?
        });
    }
    let next_quotient = ops.add(quotient, &one)?;
    let quotient_at_boundary = ops.quotient(DivisionProfile::Floor, value, &next_quotient)?;
    Ok(ops.add(&quotient_at_boundary, &one)?)
}

/// Widen `bound` to `value` when `value` lies past it by `beyond`.
fn include(
    ops: Exact<'_>,
    bound: &mut Option<Integer>,
    value: Integer,
    beyond: OrderingOperator,
) -> Result<(), Stop> {
    match bound {
        Some(current) if ops.holds(&value, beyond, current)? => *current = value,
        Some(_) => {}
        None => *bound = Some(value),
    }
    Ok(())
}
