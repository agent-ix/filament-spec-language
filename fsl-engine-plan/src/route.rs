// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact scalar operations of the plan search, each admitted against the
//! route's value bounds and builder storage. None creates a context.

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds,
    DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain, Needed,
    OrderedOperands, OrderingOperator, Outcome, PhysicalStop, Rational, RationalArithmetic,
    SemanticStop, Stop, StorageBudget,
};
use fsl_eval::context::EvalContext;
use num_bigint::BigInt;
use std::str::FromStr;

/// The route's value bounds and the builder storage exact results are
/// reserved against, kept when the evaluation context itself is lent to the
/// native region relation while the zone owner is borrowed.
pub(crate) struct RouteParts<'b> {
    bounds: &'b Bounds,
    storage: StorageBudget,
}

impl<'b> RouteParts<'b> {
    /// The parts of `ctx`: the same bounds and a handle on the same builder
    /// budget, not a second budget.
    pub(crate) fn of(ctx: &EvalContext<'b>) -> Self {
        Self {
            bounds: ctx.bounds(),
            storage: ctx.builder().clone(),
        }
    }

    /// The route's value bounds and cancellation.
    pub(crate) fn bounds(&self) -> &'b Bounds {
        self.bounds
    }

    /// The route's builder storage.
    pub(crate) fn storage(&self) -> &StorageBudget {
        &self.storage
    }
}

/// The completed value of a kernel operation, or its stop unchanged.
pub(crate) fn complete<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// One exact integer operation under the route's bounds.
pub(crate) fn integer(
    operation: IntegerArithmetic<'_>,
    route: &RouteParts<'_>,
) -> Result<Integer, Stop> {
    complete(evaluate_integer_arithmetic(
        operation,
        None,
        route.bounds(),
        route.storage(),
    ))
}

/// The floor quotient of `dividend / divisor`.
pub(crate) fn floor_quotient(
    dividend: &Integer,
    divisor: &Integer,
    route: &RouteParts<'_>,
) -> Result<Integer, Stop> {
    complete(divide(
        DivisionProfile::Floor,
        DivisionMember::Quotient,
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        route.bounds(),
        route.storage(),
    ))
}

/// The floor remainder of `dividend / divisor`.
pub(crate) fn floor_remainder(
    dividend: &Integer,
    divisor: &Integer,
    route: &RouteParts<'_>,
) -> Result<Integer, Stop> {
    complete(divide(
        DivisionProfile::Floor,
        DivisionMember::Remainder,
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        route.bounds(),
        route.storage(),
    ))
}

/// The exact order of two integers, admitted against the route.
pub(crate) fn order(
    left: &Integer,
    right: &Integer,
    route: &RouteParts<'_>,
) -> Result<core::cmp::Ordering, Stop> {
    route.bounds().poll()?;
    if left == right {
        return Ok(core::cmp::Ordering::Equal);
    }
    let less = complete(order_numbers(
        OrderingOperator::Less,
        OrderedOperands::Integers(left, right),
        route.bounds(),
        route.storage(),
    ))?;
    Ok(if less {
        core::cmp::Ordering::Less
    } else {
        core::cmp::Ordering::Greater
    })
}

/// The exact order of two rationals, admitted against the route.
pub(crate) fn compare(
    left: &Rational,
    right: &Rational,
    route: &RouteParts<'_>,
) -> Result<core::cmp::Ordering, Stop> {
    route.bounds().poll()?;
    if left == right {
        return Ok(core::cmp::Ordering::Equal);
    }
    let less = complete(order_numbers(
        OrderingOperator::Less,
        OrderedOperands::Rationals(left, right),
        route.bounds(),
        route.storage(),
    ))?;
    Ok(if less {
        core::cmp::Ordering::Less
    } else {
        core::cmp::Ordering::Greater
    })
}

/// The exact rational `numerator / denominator`, reduced.
pub(crate) fn ratio(
    numerator: &Integer,
    denominator: &Integer,
    route: &RouteParts<'_>,
) -> Result<Rational, Stop> {
    Rational::from_parts(numerator, denominator, route.bounds(), route.storage())
}

/// The integral coordinate of `bound` in the clock `scale`: its numerator
/// times `scale / denominator`, or `None` when the denominator does not
/// divide the scale (a comparison outside the admitted scale).
pub(crate) fn scaled_clock(
    scale: &Integer,
    bound: &Rational,
    route: &RouteParts<'_>,
) -> Result<Option<Integer>, Stop> {
    route.bounds().poll()?;
    if bound.denominator().is_zero() {
        return Ok(None);
    }
    if !floor_remainder(scale, bound.denominator(), route)?.is_zero() {
        return Ok(None);
    }
    let factor = floor_quotient(scale, bound.denominator(), route)?;
    integer(
        IntegerArithmetic::Multiply(bound.numerator(), &factor),
        route,
    )
    .map(Some)
}

/// Admit `extra` more entries of `values` against the route's builder
/// storage before the vector grows.
pub(crate) fn growth<T>(
    values: &mut Vec<T>,
    extra: usize,
    route: &RouteParts<'_>,
) -> Result<(), Stop> {
    route.bounds().poll()?;
    let needed = values
        .len()
        .checked_add(extra)
        .ok_or_else(|| capacity(usize::MAX))?;
    let available = values.capacity();
    if needed > available {
        let target = needed.max(available.saturating_mul(2));
        let bytes = (target - available)
            .checked_mul(size_of::<T>())
            .ok_or_else(|| capacity(usize::MAX))?;
        let bytes = u64::try_from(bytes).map_err(|_| capacity(bytes))?;
        let _lease = route.storage().reserve(bytes)?;
        values
            .try_reserve_exact(target - values.len())
            .map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: target.saturating_mul(size_of::<T>()),
                })
            })?;
    }
    Ok(())
}

/// A size that cannot be represented.
pub(crate) fn capacity(requested: usize) -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Exact(u64::try_from(requested).unwrap_or(u64::MAX)),
    })
}

/// The matrix coordinate of `value`, read through its bounded decimal
/// spelling.
pub(crate) fn to_big(value: &Integer, route: &RouteParts<'_>) -> Result<BigInt, Stop> {
    let text = value.to_decimal_text(route.bounds(), route.storage())?;
    BigInt::from_str(text.as_str()).map_err(|_| Stop::Semantic(SemanticStop::IntegerSpelling))
}

/// The exact integer of a matrix coordinate, built under the route's bounds.
pub(crate) fn from_big(value: &BigInt, route: &RouteParts<'_>) -> Result<Integer, Stop> {
    route.bounds().poll()?;
    Integer::parse_canonical(&value.to_string(), route.bounds(), route.storage())
}

/// One exact rational operation under the route's bounds.
pub(crate) fn rational(
    operation: RationalArithmetic<'_>,
    route: &RouteParts<'_>,
) -> Result<Rational, Stop> {
    complete(evaluate_rational_arithmetic(
        operation,
        None,
        route.bounds(),
        route.storage(),
    ))
}

/// The rational one, built under the route.
pub(crate) fn one(route: &RouteParts<'_>) -> Result<Rational, Stop> {
    Rational::from_parts(
        &Integer::one(),
        &Integer::one(),
        route.bounds(),
        route.storage(),
    )
}

/// The canonical `numerator/denominator` spelling of `value`, bounded by the
/// route's text limits.
pub(crate) fn rational_text(value: &Rational, route: &RouteParts<'_>) -> Result<String, Stop> {
    let numerator = value
        .numerator()
        .to_decimal_text(route.bounds(), route.storage())?;
    let denominator = value
        .denominator()
        .to_decimal_text(route.bounds(), route.storage())?;
    Ok(format!("{}/{}", numerator.as_str(), denominator.as_str()))
}

/// Finite bounds and a builder owner for the unit tests of this crate, and
/// the route parts over them.
#[cfg(test)]
pub(crate) mod fixture {
    use filament_exact::{
        Bounds, Cancel, Integer, Rational, StorageBudget, StorageClass, ValueLimits,
    };

    use super::RouteParts;

    /// Generous value limits and a one-mebibyte builder owner, never cancelled.
    pub(crate) fn context() -> (Bounds, StorageBudget) {
        (
            Bounds::new(
                ValueLimits {
                    integer_bits: 65_536,
                    decimal_digits: 65_536,
                    scale_expansion: 65_536,
                    text_input_bytes: 1_048_576,
                    text_scalars: 1_048_576,
                    normalized_scalars: 18_874_368,
                    unit_edges: 65_536,
                    value_occurrences: 1_000_000,
                },
                Cancel::new(),
            ),
            StorageBudget::new(StorageClass::Builder, 1 << 20),
        )
    }

    /// The route parts over `bounds` and `storage`.
    pub(crate) fn route<'b>(bounds: &'b Bounds, storage: &StorageBudget) -> RouteParts<'b> {
        RouteParts {
            bounds,
            storage: storage.clone(),
        }
    }

    /// The exact fraction `numerator / denominator`.
    pub(crate) fn fraction(numerator: i64, denominator: i64, route: &RouteParts<'_>) -> Rational {
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            route.bounds(),
            route.storage(),
        )
        .expect("the fixture fraction is within the fixture bounds")
    }
}
