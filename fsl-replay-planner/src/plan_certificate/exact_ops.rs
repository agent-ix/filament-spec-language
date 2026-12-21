// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact scalar operations of the plan reader, each admitted against the
//! route's value bounds and builder storage. None creates a context.

use filament_exact::{
    evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds, Integer,
    IntegerArithmetic, OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic,
    Stop, StorageBudget,
};
use fsl_eval::context::EvalContext;

/// The route's value bounds and the builder storage exact results are
/// reserved against.
pub(crate) trait Route {
    /// The route's value bounds and cancellation.
    fn bounds(&self) -> &Bounds;
    /// The route's builder storage.
    fn storage(&self) -> &StorageBudget;
}

impl Route for EvalContext<'_> {
    fn bounds(&self) -> &Bounds {
        EvalContext::bounds(self)
    }

    fn storage(&self) -> &StorageBudget {
        self.builder()
    }
}

/// The completed value of a kernel operation, or its stop unchanged.
pub(crate) fn complete<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// One exact rational operation under the route's bounds.
pub(crate) fn rational(
    operation: RationalArithmetic<'_>,
    route: &(impl Route + ?Sized),
) -> Result<Rational, Stop> {
    complete(evaluate_rational_arithmetic(
        operation,
        None,
        route.bounds(),
        route.storage(),
    ))
}

/// One exact integer operation under the route's bounds.
pub(crate) fn integer(
    operation: IntegerArithmetic<'_>,
    route: &(impl Route + ?Sized),
) -> Result<Integer, Stop> {
    complete(evaluate_integer_arithmetic(
        operation,
        None,
        route.bounds(),
        route.storage(),
    ))
}

/// The exact order of `left` and `right`, admitted against the route.
pub(crate) fn order(
    left: &Rational,
    right: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<core::cmp::Ordering, Stop> {
    if left == right {
        route.bounds().poll()?;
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
    route: &(impl Route + ?Sized),
) -> Result<Rational, Stop> {
    Rational::from_parts(numerator, denominator, route.bounds(), route.storage())
}

/// The whole rational `value`.
pub(crate) fn whole(value: &Integer, route: &(impl Route + ?Sized)) -> Result<Rational, Stop> {
    ratio(value, &Integer::one(), route)
}

/// A copy of `value` admitted against the route's bounds and storage.
pub(crate) fn copy_rational(
    value: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<Rational, Stop> {
    value.checked_copy(route.bounds(), route.storage())
}

/// A copy of `value` admitted against the route's bounds and storage.
pub(crate) fn copy_integer(
    value: &Integer,
    route: &(impl Route + ?Sized),
) -> Result<Integer, Stop> {
    value.checked_copy(route.bounds(), route.storage())
}

/// Admit `extra` more entries of `values` against the route's builder
/// storage before the vector grows.
pub(crate) fn growth<T>(
    values: &mut Vec<T>,
    extra: usize,
    route: &(impl Route + ?Sized),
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
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: target.saturating_mul(size_of::<T>()),
                })
            })?;
    }
    Ok(())
}

/// A size that cannot be represented.
pub(crate) fn capacity(requested: usize) -> Stop {
    Stop::Physical(filament_exact::PhysicalStop::Capacity {
        requested: filament_exact::Needed::Exact(u64::try_from(requested).unwrap_or(u64::MAX)),
    })
}

/// `value` in one shared allocation admitted against the route.
pub(crate) fn boxed<T>(
    value: T,
    route: &(impl Route + ?Sized),
) -> Result<filament_exact::StorageBox<T>, Stop> {
    filament_exact::StorageBox::admitted(value, route.bounds(), route.storage())
}
