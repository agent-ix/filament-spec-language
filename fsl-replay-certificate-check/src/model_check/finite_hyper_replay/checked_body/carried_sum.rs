// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned carried quantity sum: the left fold of
//! `filament.op.collection.sum.carried_quantity`.
//!
//! Both operands are members of the carrier `C`, so they lie on its grid and
//! the grid is closed under addition: the sum is one exact rational addition
//! of the magnitudes, never rounded under any mode, whose result is then
//! decided against `C`. A total outside `C` is the located
//! undefined outcome of FR-145, never the carrier's membership refusal.

use filament_exact::{
    evaluate_rational_arithmetic, CarriedQuantityType, Quantity, QuantityCarrier, Rational,
    RationalArithmetic, Refusal, Undefined,
};
use filament_semantic_value::stop::{outcome_into_stop, Stop};
use fsl_foundation::exec::Exec;

use super::stop::poll;

/// Whether `magnitude` is a member of the carrier of `carried` (FR-142
/// "Carried quantity").
pub(super) fn carrier_admits(carried: &CarriedQuantityType, magnitude: &Rational) -> bool {
    match carried.carrier() {
        QuantityCarrier::Integer { domain, .. } => {
            magnitude.is_integer() && domain.contains(magnitude.numerator())
        }
        QuantityCarrier::Decimal(decimal) => decimal
            .placement(magnitude)
            .and_then(|placement| placement.materialize())
            .and_then(|placed| placed.admit())
            .is_ok_and(|admitted| admitted.retain().loss().is_none()),
        QuantityCarrier::Rational(domain) => domain.contains(magnitude),
    }
}

/// One addition of the fold: the exact rational sum of the magnitudes under
/// the route's bounds, decided against the carrier's bounds.
pub(super) fn add(
    carried: &CarriedQuantityType,
    total: &Quantity,
    summand: &Quantity,
    exec: &Exec<'_>,
) -> Result<Quantity, Stop> {
    poll(exec)?;
    let (left, right) = (total.magnitude(), summand.magnitude());
    let exact = outcome_into_stop(evaluate_rational_arithmetic(
        RationalArithmetic::Add(left, right),
        None,
        exec.bounds(),
        exec.storage().budget(),
    ))?;
    let out_of_domain = || Stop::Undefined(Undefined::SumOutOfDomain);
    let magnitude = match carried.carrier() {
        QuantityCarrier::Integer { domain, .. } => {
            if !exact.is_integer() || !domain.contains(exact.numerator()) {
                return Err(out_of_domain());
            }
            exact
        }
        QuantityCarrier::Decimal(decimal) => {
            let placement = decimal.placement(&exact).map_err(|_| out_of_domain())?;
            match placement.materialize().and_then(|placed| placed.admit()) {
                Ok(admitted) => admitted.retain().value().normalized().to_rational(),
                Err(Refusal::DecimalOutOfDomain { .. }) => return Err(out_of_domain()),
                Err(refusal) => return Err(Stop::Refused(refusal)),
            }
        }
        QuantityCarrier::Rational(domain) => {
            if !domain.contains(&exact) {
                return Err(out_of_domain());
            }
            exact
        }
    };
    Ok(Quantity::new(magnitude, carried.unit().clone()))
}
