// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact scalar operations of the certificate checkers, each admitted against
//! the route's value bounds and builder storage. None creates a context.

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds,
    DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain, OrderedOperands,
    OrderingOperator, Outcome, Rational, RationalArithmetic, Stop, StorageBudget,
};
use fsl_eval::context::EvalContext;
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::{NotAStop, StopRecord};
use std::cell::RefCell;

/// The route's value bounds and the builder storage exact results are
/// reserved against: an [`EvalContext`], or the parts a checker that cannot
/// hold the context borrowed from it.
pub trait Route {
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

impl Route for Exec<'_> {
    fn bounds(&self) -> &Bounds {
        Exec::bounds(self)
    }

    fn storage(&self) -> &StorageBudget {
        Exec::storage(self).budget()
    }
}

impl Route for filament_eval::Exec<'_> {
    fn bounds(&self) -> &Bounds {
        filament_eval::Exec::bounds(self)
    }

    fn storage(&self) -> &StorageBudget {
        filament_eval::Exec::builder(self)
    }
}

/// The route parts a checker keeps when the evaluation context itself is
/// lent elsewhere: the same bounds and a handle on the same builder budget.
pub(crate) struct RouteParts<'b> {
    /// The route's value bounds.
    pub(crate) bounds: &'b Bounds,
    /// A handle on the route's builder budget (shared, not a second budget).
    pub(crate) storage: StorageBudget,
}

impl<'b> RouteParts<'b> {
    /// The parts of `ctx`.
    pub(crate) fn of(ctx: &EvalContext<'b>) -> Self {
        Self {
            bounds: ctx.bounds(),
            storage: ctx.builder().clone(),
        }
    }
}

impl Route for RouteParts<'_> {
    fn bounds(&self) -> &Bounds {
        self.bounds
    }

    fn storage(&self) -> &StorageBudget {
        &self.storage
    }
}

/// A route that also settles stops: the stop record of a kernel stop and a
/// cancellation poll, read from the route's own [`EvalContext`].
pub(crate) trait Settle: Route {
    /// The route's record of `stop`, or the stop back when it has no record.
    fn record(&self, stop: Stop) -> Result<Box<StopRecord>, NotAStop>;
    /// The route's cancellation or deadline, as its stop record.
    fn poll_route(&self) -> Result<(), Box<StopRecord>>;
}

impl Settle for EvalContext<'_> {
    fn record(&self, stop: Stop) -> Result<Box<StopRecord>, NotAStop> {
        self.route().stop_record(stop)
    }

    fn poll_route(&self) -> Result<(), Box<StopRecord>> {
        self.poll()
    }
}

/// The caller's context lent to a checker whose methods read it through
/// `&self`: kernel arithmetic reads the route's parts, model evaluation
/// borrows the context itself for the length of one call.
pub(crate) struct LentRoute<'m, 'b> {
    parts: RouteParts<'b>,
    ctx: RefCell<&'m mut EvalContext<'b>>,
}

impl<'m, 'b> LentRoute<'m, 'b> {
    /// Lend `ctx` for the life of a checker.
    pub(crate) fn new(ctx: &'m mut EvalContext<'b>) -> Self {
        Self {
            parts: RouteParts::of(ctx),
            ctx: RefCell::new(ctx),
        }
    }

    /// Run one model evaluation `body` over the context.
    ///
    /// # Panics
    /// When `body` reaches this route again: every evaluation is one leaf
    /// call into the evaluator, which never holds the checker.
    pub(crate) fn eval<R>(&self, body: impl FnOnce(&mut EvalContext<'b>) -> R) -> R {
        body(&mut self.ctx.borrow_mut())
    }

    /// Run `body` over the context read shared.
    ///
    /// # Panics
    /// When called from inside [`Self::eval`].
    pub(crate) fn read<R>(&self, body: impl FnOnce(&EvalContext<'b>) -> R) -> R {
        body(&self.ctx.borrow())
    }

    /// Record a stop from an independent storage owner with that owner's
    /// setting and the original route position.
    pub(crate) fn storage_stop(
        &self,
        stop: Stop,
        setting: &'static str,
    ) -> Result<Box<StopRecord>, NotAStop> {
        self.read(|ctx| ctx.route().stop_record_with_storage_setting(stop, setting))
    }
}

impl Route for LentRoute<'_, '_> {
    fn bounds(&self) -> &Bounds {
        self.parts.bounds
    }

    fn storage(&self) -> &StorageBudget {
        &self.parts.storage
    }
}

impl Settle for LentRoute<'_, '_> {
    fn record(&self, stop: Stop) -> Result<Box<StopRecord>, NotAStop> {
        self.read(|ctx| ctx.route().stop_record(stop))
    }

    fn poll_route(&self) -> Result<(), Box<StopRecord>> {
        self.read(EvalContext::poll)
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

/// The floor quotient and remainder of `dividend / divisor`.
pub(crate) fn floor_div_mod(
    dividend: &Integer,
    divisor: &Integer,
    route: &(impl Route + ?Sized),
) -> Result<(Integer, Integer), Stop> {
    let member = |member| {
        complete(divide(
            DivisionProfile::Floor,
            member,
            dividend,
            divisor,
            &IntegerDomain::Mathematical,
            route.bounds(),
            route.storage(),
        ))
    };
    Ok((
        member(DivisionMember::Quotient)?,
        member(DivisionMember::Remainder)?,
    ))
}

/// The integral coordinate of `bound` in the clock `scale`: its numerator
/// times `scale / denominator`, or `None` when the denominator does not
/// divide the scale (a comparison outside the admitted scale).
pub(crate) fn scaled_clock(
    scale: &Integer,
    bound: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<Option<Integer>, Stop> {
    route.bounds().poll()?;
    if bound.denominator().is_zero() {
        return Ok(None);
    }
    let (factor, remainder) = floor_div_mod(scale, bound.denominator(), route)?;
    if !remainder.is_zero() {
        return Ok(None);
    }
    integer(
        IntegerArithmetic::Multiply(bound.numerator(), &factor),
        route,
    )
    .map(Some)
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

/// The incomplete cause of a route stop: the record itself.
pub(crate) fn stopped_cause(
    record: Box<StopRecord>,
) -> fsl_replay_base::result::terminal_data::IncompleteCause {
    fsl_replay_base::result::terminal_data::IncompleteCause::Stopped { stop: record }
}

/// A copy of each of `constraints`, each bound admitted against the route.
pub(crate) fn copy_place_constraints(
    constraints: &[fsl_eval::simulation::model::PlaceConstraint],
    route: &(impl Route + ?Sized),
) -> Result<Vec<fsl_eval::simulation::model::PlaceConstraint>, Stop> {
    let mut copied = Vec::new();
    growth(&mut copied, constraints.len(), route)?;
    for constraint in constraints {
        copied.push(fsl_eval::simulation::model::PlaceConstraint::new(
            constraint.place(),
            constraint.op(),
            copy_rational(constraint.bound(), route)?,
        ));
    }
    Ok(copied)
}

/// Whether `left` and `right` list the same constraints in the same order:
/// equal places, comparisons and exact bounds.
pub(crate) fn same_place_constraints(
    left: &[fsl_eval::simulation::model::PlaceConstraint],
    right: &[fsl_eval::simulation::model::PlaceConstraint],
) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(left, right)| {
            left.place() == right.place()
                && left.op() == right.op()
                && left.bound() == right.bound()
        })
}

/// A copy of each of `bounds`, each admitted against the route.
pub(crate) fn copy_bounds(
    bounds: &[Option<Integer>],
    route: &(impl Route + ?Sized),
) -> Result<Vec<Option<Integer>>, Stop> {
    let mut copied = Vec::new();
    growth(&mut copied, bounds.len(), route)?;
    for bound in bounds {
        copied.push(
            bound
                .as_ref()
                .map(|bound| copy_integer(bound, route))
                .transpose()?,
        );
    }
    Ok(copied)
}

/// A copy of `bounds`, each constant admitted against the route.
pub(crate) fn copy_lu_bounds(
    bounds: &super::zone::LuBounds,
    route: &(impl Route + ?Sized),
) -> Result<super::zone::LuBounds, Stop> {
    Ok(super::zone::LuBounds {
        lower: copy_bounds(&bounds.lower, route)?,
        upper: copy_bounds(&bounds.upper, route)?,
    })
}

/// A copy of `history`, each value admitted against the route.
pub(crate) fn copy_history(
    history: &crate::refinement::HistoryValues,
    route: &(impl Route + ?Sized),
) -> Result<crate::refinement::HistoryValues, Stop> {
    let mut entries = std::collections::BTreeMap::new();
    for ((object, field), value) in &history.entries {
        route.bounds().poll()?;
        let value = value.checked_copy(route.bounds(), route.storage())?;
        entries.insert((object.clone(), field.clone()), value);
    }
    Ok(crate::refinement::HistoryValues { entries })
}

/// Whether `value` is above zero.
pub(crate) fn is_positive(value: &Rational) -> bool {
    !value.is_zero() && !value.numerator().is_negative()
}

/// `constraints` in place, comparison and exact bound order, each bound
/// compared and copied against the route, and each place shifted by
/// `offset`.
pub(crate) fn sorted_place_constraints(
    constraints: &[fsl_eval::simulation::model::PlaceConstraint],
    offset: usize,
    route: &(impl Route + ?Sized),
) -> Result<Vec<fsl_eval::simulation::model::PlaceConstraint>, Stop> {
    let mut sorted: Vec<fsl_eval::simulation::model::PlaceConstraint> = Vec::new();
    growth(&mut sorted, constraints.len(), route)?;
    for constraint in constraints {
        let key = (constraint.place() + offset, constraint.op());
        let mut at = sorted.len();
        for (index, held) in sorted.iter().enumerate() {
            let order = (held.place(), held.op()).cmp(&key);
            let order = if order.is_eq() {
                self::order(held.bound(), constraint.bound(), route)?
            } else {
                order
            };
            if order.is_gt() {
                at = index;
                break;
            }
        }
        sorted.insert(
            at,
            fsl_eval::simulation::model::PlaceConstraint::new(
                key.0,
                key.1,
                copy_rational(constraint.bound(), route)?,
            ),
        );
    }
    Ok(sorted)
}

/// A copy of each of `constraints` with its place shifted by `offset`, each
/// bound admitted against the route.
pub(crate) fn shifted_place_constraints(
    constraints: &[fsl_eval::simulation::model::PlaceConstraint],
    offset: usize,
    route: &(impl Route + ?Sized),
) -> Result<Vec<fsl_eval::simulation::model::PlaceConstraint>, Stop> {
    let mut shifted = Vec::new();
    growth(&mut shifted, constraints.len(), route)?;
    for constraint in constraints {
        shifted.push(fsl_eval::simulation::model::PlaceConstraint::new(
            offset + constraint.place(),
            constraint.op(),
            copy_rational(constraint.bound(), route)?,
        ));
    }
    Ok(shifted)
}

/// `value` in one shared allocation admitted against the route.
pub(crate) fn boxed<T>(
    value: T,
    route: &(impl Route + ?Sized),
) -> Result<filament_exact::StorageBox<T>, Stop> {
    filament_exact::StorageBox::admitted(value, route.bounds(), route.storage())
}

/// A shared copy of `value` admitted against the route.
pub(crate) fn boxed_copy(
    value: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<filament_exact::StorageBox<Rational>, Stop> {
    boxed(copy_rational(value, route)?, route)
}

/// The larger of `left` and `right` in exact order, shared.
pub(crate) fn larger<'v>(
    left: &'v Rational,
    right: &'v Rational,
    route: &(impl Route + ?Sized),
) -> Result<&'v Rational, Stop> {
    Ok(if order(left, right, route)?.is_lt() {
        right
    } else {
        left
    })
}
