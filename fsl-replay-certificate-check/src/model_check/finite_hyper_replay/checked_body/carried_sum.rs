// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned carried quantity sum: the left fold of
//! `filament.op.collection.sum.carried_quantity`.
//!
//! Both operands are members of the carrier `C`, so they lie on its grid and
//! the grid is closed under addition: the sum is one exact rational addition
//! of the magnitudes, never rounded under any mode, whose result is then
//! decided against `C` without a charge. A total outside `C` is the located
//! undefined outcome of FR-145, never the carrier's membership refusal.

use filament_exact::{
    rational_arithmetic_bits, sbits, sdigits, CarriedQuantityType, Charge, ChargePoint, LimitKind,
    Meter, Quantity, QuantityCarrier, Rational, RationalArithmetic, Refusal, Undefined,
};
use filament_semantic_value::stop::Stop;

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

/// One addition of the fold: charges the unit addition schedule with the
/// carrier as its target, and decides the carrier's bounds on the new total.
pub(super) fn add(
    carried: &CarriedQuantityType,
    total: &Quantity,
    summand: &Quantity,
    meter: &mut Meter,
) -> Result<Quantity, Stop> {
    let (left, right) = (total.magnitude(), summand.magnitude());
    let mut bits = 0;
    for (read, operand) in (1_u64..).zip([left, right]) {
        bits = operand.max_part_bits().max(bits);
        meter.charge(
            Charge::new(ChargePoint::UnitIdentityRead)
                .size(LimitKind::ValueOccurrences, read)
                .size(LimitKind::IntegerBits, bits),
        )?;
    }
    meter.charge(Charge::new(ChargePoint::UnitRationalArithmetic).exact_size(
        LimitKind::IntegerBits,
        rational_arithmetic_bits(RationalArithmetic::Add(left, right)),
    ))?;
    let exact = left.add(right);
    let target_domain = Charge::new(ChargePoint::UnitTargetDomain);
    let out_of_domain = || Stop::Undefined(Undefined::SumOutOfDomain);
    let magnitude = match carried.carrier() {
        QuantityCarrier::Integer { domain, .. } => {
            meter.charge(
                target_domain.size(LimitKind::IntegerBits, exact.numerator().magnitude_bits()),
            )?;
            if !exact.is_integer() || !domain.contains(exact.numerator()) {
                return Err(out_of_domain());
            }
            exact
        }
        QuantityCarrier::Decimal(decimal) => {
            let placement = decimal.placement(&exact).map_err(|_| out_of_domain())?;
            let scale = u64::from(decimal.max_scale());
            let numerator = exact.numerator();
            meter.charge(
                target_domain
                    .exact_size(LimitKind::IntegerBits, sbits(numerator, scale))
                    .exact_size(LimitKind::DecimalDigits, sdigits(numerator, scale)),
            )?;
            match placement.materialize().and_then(|placed| placed.admit()) {
                Ok(admitted) => admitted.retain().value().normalized().to_rational(),
                Err(Refusal::DecimalOutOfDomain { .. }) => return Err(out_of_domain()),
                Err(refusal) => return Err(Stop::Refused(refusal)),
            }
        }
        QuantityCarrier::Rational(domain) => {
            meter.charge(
                target_domain.exact_size(LimitKind::IntegerBits, exact.max_part_bits().into()),
            )?;
            if !domain.contains(&exact) {
                return Err(out_of_domain());
            }
            exact
        }
    };
    meter.charge(
        Charge::new(ChargePoint::UnitResultRetain)
            .size(LimitKind::ValueOccurrences, 1)
            .work(filament_exact::Integer::from(1_u64))
            .results(1),
    )?;
    Ok(Quantity::new(magnitude, carried.unit().clone()))
}
