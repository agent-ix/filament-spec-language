// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-142 "Carried quantity sum": the left fold of
//! `filament.op.collection.sum.carried_quantity`.
//!
//! Both operands are members of the carrier `C`, so they lie on its grid and
//! the grid is closed under addition: the sum is one exact rational addition
//! of the magnitudes, never rounded under any mode, whose result is then
//! decided against `C`. A total outside `C` is the located undefined outcome
//! of FR-145, never the carrier's membership refusal.

use super::{Scope, ValueCollectionHalt};
use crate::value_stop::{into_stop, membership_stop, undefined};
use filament_exact::{
    evaluate_decimal, evaluate_quantity_arithmetic, CarriedQuantityType, Decimal, DecimalOperation,
    DecimalResult, DecimalType, Integer, Quantity, QuantityArithmetic, QuantityCarrier, Rational,
    Refusal, SemanticStop, Stop, Undefined,
};
use filament_exact::{Bounds, StorageBudget};

/// `magnitude` placed on the grid of `target`: the exact quotient of its
/// parts, rounded under the target's mode.
fn place(
    magnitude: &Rational,
    target: &DecimalType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<DecimalResult, Stop> {
    let part = |integer: &Integer| -> Result<Decimal, Stop> {
        Decimal::from_coefficient(integer.checked_copy(bounds, storage)?, 0, bounds, storage)
    };
    let numerator = part(magnitude.numerator())?;
    let denominator = part(magnitude.denominator())?;
    into_stop(evaluate_decimal(
        DecimalOperation::Divide(&numerator, &denominator),
        target,
        bounds,
        storage,
    ))
}

/// Whether `magnitude` is a member of the carrier of `carried` (FR-142
/// "Carried quantity").
///
/// # Errors
///
/// The cancellation or size stop that prevented the decision.
pub(super) fn carrier_admits(
    carried: &CarriedQuantityType,
    magnitude: &Rational,
    ctx: &impl Scope,
) -> Result<bool, Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let ceiling = bounds.limits().integer_bits;
    match carried.carrier() {
        QuantityCarrier::Integer { domain, .. } => {
            if !magnitude.is_integer() {
                return Ok(false);
            }
            domain
                .try_contains_bounded(magnitude.numerator(), ceiling, bounds.cancel())
                .map_err(membership_stop)
        }
        QuantityCarrier::Decimal(decimal) => match place(magnitude, decimal, bounds, storage) {
            Ok(placed) => Ok(placed.loss().is_none()),
            Err(Stop::Semantic(SemanticStop::Refused(_))) => Ok(false),
            Err(stop) => Err(stop),
        },
        QuantityCarrier::Rational(domain) => domain
            .try_contains_bounded(magnitude, ceiling, bounds.cancel())
            .map_err(membership_stop),
    }
}

/// The undefined outcome of a total outside its carrier.
fn out_of_domain() -> ValueCollectionHalt {
    undefined(Undefined::SumOutOfDomain).into()
}

/// One addition of the fold: the exact sum of the magnitudes, decided against
/// the carrier's bounds.
pub(super) fn add(
    carried: &CarriedQuantityType,
    total: &Quantity,
    summand: &Quantity,
    ctx: &impl Scope,
) -> Result<Quantity, ValueCollectionHalt> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let ceiling = bounds.limits().integer_bits;
    let exact =
        evaluate_quantity_arithmetic(QuantityArithmetic::Add(total, summand), bounds, storage)
            .map_err(|_| ValueCollectionHalt::Fault("carried-sum-summand-unit-differs"))?;
    let exact = into_stop(exact)?;
    match carried.carrier() {
        QuantityCarrier::Integer { domain, .. } => {
            let magnitude = exact.magnitude();
            if !magnitude.is_integer()
                || !domain
                    .try_contains_bounded(magnitude.numerator(), ceiling, bounds.cancel())
                    .map_err(membership_stop)?
            {
                return Err(out_of_domain());
            }
            Ok(exact)
        }
        QuantityCarrier::Decimal(decimal) => {
            match place(exact.magnitude(), decimal, bounds, storage) {
                Ok(placed) => {
                    let magnitude = placed
                        .value()
                        .representation()
                        .to_rational(bounds, storage)?;
                    Ok(Quantity::new(magnitude, carried.unit().clone()))
                }
                Err(Stop::Semantic(SemanticStop::Refused(Refusal::DecimalOutOfDomain {
                    ..
                }))) => Err(out_of_domain()),
                Err(stop) => Err(stop.into()),
            }
        }
        QuantityCarrier::Rational(domain) => {
            if !domain
                .try_contains_bounded(exact.magnitude(), ceiling, bounds.cancel())
                .map_err(membership_stop)?
            {
                return Err(out_of_domain());
            }
            Ok(exact)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        Cancel, IntegerInterval, NodeKey, PathSegment, RationalDomain, RoundingMode, StorageClass,
        UnitId, ValueLimits,
    };
    use ix_trace_rs::trace;

    fn context() -> (Bounds, StorageBudget) {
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

    /// Run `check` under a route context with the shared fixture limits.
    fn with_context<T>(check: impl FnOnce(&(&Bounds, &StorageBudget)) -> T) -> T {
        let (bounds, storage) = context();
        check(&(&bounds, &storage))
    }

    fn unit() -> UnitId {
        let (bounds, storage) = context();
        UnitId::Declared(
            NodeKey::construct(
                "fixture".to_owned(),
                vec![PathSegment::Text("metre".to_owned())],
                0,
                &bounds,
                &storage,
            )
            .expect("an original unit identity"),
        )
    }

    fn interval(lower: i64, upper: i64) -> IntegerInterval {
        let (bounds, storage) = context();
        IntegerInterval::construct(
            Integer::from(lower),
            Integer::from(upper),
            &bounds,
            &storage,
        )
        .expect("ordered")
    }

    fn metres(numerator: i64, denominator: i64) -> Quantity {
        let (bounds, storage) = context();
        let value = Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            &bounds,
            &storage,
        )
        .expect("nonzero denominator");
        Quantity::new(value, unit())
    }

    fn integer_carrier() -> CarriedQuantityType {
        CarriedQuantityType::new(
            unit(),
            QuantityCarrier::Integer {
                domain: interval(-5, 5),
                rounding: RoundingMode::Exact,
            },
        )
    }

    fn decimal_carrier(rounding: RoundingMode) -> CarriedQuantityType {
        let (bounds, storage) = context();
        let decimal = DecimalType::from_bounds(
            Integer::from(-500_i64),
            Integer::from(500_i64),
            2,
            2,
            rounding,
            &bounds,
            &storage,
        )
        .expect("admitted")
        .expect("well-formed");
        CarriedQuantityType::new(unit(), QuantityCarrier::Decimal(decimal))
    }

    fn rational_carrier() -> CarriedQuantityType {
        let (bounds, storage) = crate::test_support::context();
        let domain = RationalDomain::construct(interval(-3, 7), interval(1, 12), &bounds, &storage)
            .expect("positive");
        CarriedQuantityType::new(unit(), QuantityCarrier::Rational(domain))
    }

    fn undefined(result: Result<Quantity, ValueCollectionHalt>) -> bool {
        matches!(
            result,
            Err(ValueCollectionHalt::Stop(Stop::Semantic(
                SemanticStop::Undefined(Undefined::SumOutOfDomain)
            )))
        )
    }

    /// FR-142-AC-34: the addition of `2 m, -1 m` is the exact sum.
    #[trace("FSpec-TC-187", "FSpec-FR-142-AC-34")]
    #[test]
    fn an_addition_is_the_exact_sum() {
        with_context(|ctx| {
            let sum = add(&integer_carrier(), &metres(2, 1), &metres(-1, 1), ctx);
            assert_eq!(sum.ok().expect("1 m"), metres(1, 1));
        });
    }

    /// FR-142-AC-35: the bound is decided on the new total, as the located
    /// undefined outcome.
    #[trace("FSpec-TC-187", "FSpec-FR-142-AC-35")]
    #[test]
    fn a_total_outside_the_carrier_is_undefined() {
        with_context(|ctx| {
            assert!(undefined(add(
                &integer_carrier(),
                &metres(3, 1),
                &metres(3, 1),
                ctx
            )));
            let bounds =
                |left, right| add(&integer_carrier(), &metres(left, 1), &metres(right, 1), ctx);
            assert_eq!(bounds(5, 0).ok().expect("5 m"), metres(5, 1));
            assert_eq!(bounds(-3, -2).ok().expect("-5 m"), metres(-5, 1));
        });
    }

    /// FR-142-AC-36: zero is a member of `Int[-5, 5]` and not of `Int[1, 5]`.
    #[trace("FSpec-TC-187", "FSpec-FR-142-AC-36")]
    #[test]
    fn zero_is_a_member_only_of_a_carrier_that_holds_it() {
        with_context(|ctx| {
            let (bounds, storage) = context();
            let zero = Rational::from_parts(&Integer::zero(), &Integer::one(), &bounds, &storage)
                .expect("zero");
            assert!(carrier_admits(&integer_carrier(), &zero, ctx).expect("decided"));
            let positive = CarriedQuantityType::new(
                unit(),
                QuantityCarrier::Integer {
                    domain: interval(1, 5),
                    rounding: RoundingMode::Exact,
                },
            );
            assert!(!carrier_admits(&positive, &zero, ctx).expect("decided"));
        });
    }

    /// FR-142-AC-37: a decimal carrier's sum never rounds under any mode and
    /// is undefined, never `decimal_out_of_domain`, above the carrier.
    #[trace("FSpec-TC-187", "FSpec-FR-142-AC-37")]
    #[test]
    fn a_decimal_sum_never_rounds_under_any_mode() {
        with_context(|ctx| {
            for rounding in [RoundingMode::NearestEven, RoundingMode::Exact] {
                let carrier = decimal_carrier(rounding);
                let sum = add(&carrier, &metres(5, 4), &metres(5, 2), ctx);
                assert_eq!(sum.ok().expect("3.75 m"), metres(15, 4), "{rounding:?}");
                assert!(undefined(add(&carrier, &metres(4, 1), &metres(2, 1), ctx)));
            }
        });
    }

    /// FR-142-AC-38: a rational carrier keeps reduced exact magnitudes and is
    /// undefined, never `rational_out_of_domain`, outside its bounds.
    #[trace("FSpec-TC-187", "FSpec-FR-142-AC-38")]
    #[test]
    fn a_rational_sum_is_reduced_and_never_rounded() {
        with_context(|ctx| {
            let carrier = rational_carrier();
            let sum = |left: Quantity, right: Quantity| add(&carrier, &left, &right, ctx);
            assert_eq!(
                sum(metres(1, 4), metres(1, 3)).ok().expect("7/12 m"),
                metres(7, 12)
            );
            assert_eq!(
                sum(metres(1, 2), metres(1, 2)).ok().expect("1 m"),
                metres(1, 1)
            );
            assert!(undefined(sum(metres(1, 4), metres(1, 5))));
            assert!(undefined(sum(metres(6, 1), metres(2, 1))));
        });
    }
}
