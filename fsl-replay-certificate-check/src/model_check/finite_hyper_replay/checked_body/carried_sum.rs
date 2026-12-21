// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned carried quantity sum: the left fold of
//! `filament.op.collection.sum.carried_quantity`.
//!
//! Both operands are members of the carrier `C`, so they lie on its grid and
//! the grid is closed under addition: the sum is one exact rational addition
//! of the magnitudes, never rounded under any mode, whose result is then
//! decided against `C`. A total outside `C` is the located undefined outcome
//! of FR-145, never the carrier's membership refusal.

use super::stop::{fault as invariant, membership_stop, Halt};
use filament_eval::Exec;
use filament_exact::{
    evaluate_decimal, evaluate_quantity_arithmetic, CarriedQuantityType, Decimal, DecimalOperation,
    DecimalResult, DecimalType, Integer, Quantity, QuantityArithmetic, QuantityCarrier, Rational,
    Refusal, SemanticStop, Stop, Undefined,
};
use filament_exact::{Bounds, StorageBudget};
use fsl_eval::value::stop::{into_stop, undefined};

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
    exec: &Exec<'_>,
) -> Result<bool, Stop> {
    let (bounds, storage) = (exec.bounds(), exec.builder());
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
fn out_of_domain() -> Halt {
    Halt::from(undefined(Undefined::SumOutOfDomain))
}

/// One addition of the fold: the exact sum of the magnitudes, decided against
/// the carrier's bounds.
pub(super) fn add(
    carried: &CarriedQuantityType,
    total: &Quantity,
    summand: &Quantity,
    exec: &Exec<'_>,
) -> Result<Quantity, Halt> {
    let (bounds, storage) = (exec.bounds(), exec.builder());
    let ceiling = bounds.limits().integer_bits;
    let exact =
        evaluate_quantity_arithmetic(QuantityArithmetic::Add(total, summand), bounds, storage)
            .map_err(|_| invariant("carried-sum-summand-unit-differs"))?;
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
