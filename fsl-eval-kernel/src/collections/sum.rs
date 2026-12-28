// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scalar additions and empty totals for the checked collection iterator.

use filament_exact::{
    evaluate_ieee, FloatType, IeeeFlags, IeeeOperation, IeeeValue, IeeeWidth, Integer, Quantity,
    Rational, Value, ValueType,
};
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::{evaluate_quantity_unit, QuantityOperation, UnitScope};
use filament_semantic_value::semantic_node::IDENTITY_LIMITS;

use crate::value_stop::into_stop;

use super::{exact_zero, is_exact_sum, sum_exact, Scope, ValueCollectionHalt};

mod carried;

/// Whether this kernel settles the sum, including its empty result.
#[must_use]
pub fn is_scalar_sum(value_type: &ValueType) -> bool {
    is_exact_sum(value_type)
        || matches!(
            value_type,
            ValueType::Float(_) | ValueType::Quantity(_) | ValueType::CarriedQuantity(_)
        )
}

/// Advance a checked sum using the original total type and required authorities.
///
/// # Errors
/// The original addition, domain or storage stop, or a checked invariant failure.
pub fn sum_step(
    value_type: &ValueType,
    total: Option<Value>,
    summand: Value,
    has_ieee_profile: bool,
    units: Option<&mut UnitScope<'_>>,
    ctx: &impl Scope,
) -> Result<(Value, Option<ValueLoss>), ValueCollectionHalt> {
    if is_exact_sum(value_type) {
        let (value, loss) = sum_exact(value_type, total, summand, ctx)
            .ok_or(ValueCollectionHalt::Fault("sum-family-invalid"))??;
        return Ok((value, loss.map(ValueLoss::Decimal)));
    }
    let Some(total) = total else {
        return if admits(value_type, &summand, ctx)? {
            Ok((summand, None))
        } else {
            Err(ValueCollectionHalt::SumSeedOutOfDomain)
        };
    };
    match (value_type, total, summand) {
        (ValueType::Float(float), Value::Float(total), Value::Float(summand)) => {
            ieee_add(*float, total, summand, has_ieee_profile, ctx)
        }
        (ValueType::Quantity(_), Value::Quantity(total), Value::Quantity(summand)) => {
            let units = units.ok_or_else(unresolved_unit)?;
            let (Some(left), Some(right)) = (units.resolve(&total), units.resolve(&summand)) else {
                return Err(unresolved_unit());
            };
            let (bounds, storage) = (ctx.bounds(), ctx.builder());
            let (quantity, unit) = into_stop(
                evaluate_quantity_unit(
                    QuantityOperation::Add(left, right),
                    IDENTITY_LIMITS,
                    bounds,
                    storage,
                )
                .map_err(|_| ValueCollectionHalt::Fault("quantity-operation-rejected"))?,
            )?;
            units.form(unit, bounds, storage)?;
            Ok((Value::Quantity(quantity), None))
        }
        (ValueType::CarriedQuantity(carrier), Value::Quantity(total), Value::Quantity(summand)) => {
            Ok((
                Value::Quantity(carried::add(carrier, &total, &summand, ctx)?),
                None,
            ))
        }
        _ => Err(ValueCollectionHalt::Fault("sum-accumulator-value-invalid")),
    }
}

fn unresolved_unit() -> ValueCollectionHalt {
    ValueCollectionHalt::Fault("quantity-unit-unresolved-past-admission")
}

fn ieee_add(
    float: FloatType,
    total: IeeeValue,
    summand: IeeeValue,
    has_ieee_profile: bool,
    ctx: &impl Scope,
) -> Result<(Value, Option<ValueLoss>), ValueCollectionHalt> {
    if !has_ieee_profile {
        return Err(ValueCollectionHalt::Fault("ieee-profile-unresolved"));
    }
    let result = into_stop(
        evaluate_ieee(
            IeeeOperation::Add(total, summand),
            float.rounding(),
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|_| ValueCollectionHalt::Fault("ieee-operation-rejected"))?,
    )?;
    Ok((
        Value::Float(result.value()),
        (result.flags() != IeeeFlags::EMPTY).then_some(ValueLoss::IeeeFlags(result.flags())),
    ))
}

pub(super) fn zero(value_type: &ValueType, ctx: &impl Scope) -> Result<Value, ValueCollectionHalt> {
    let unit = match value_type {
        ValueType::Float(float) => {
            return Ok(Value::Float(match float.width() {
                IeeeWidth::Binary32 => IeeeValue::binary32(0),
                IeeeWidth::Binary64 => IeeeValue::binary64(0),
            }))
        }
        ValueType::Quantity(unit) => unit,
        ValueType::CarriedQuantity(carried) => carried.unit(),
        _ => {
            return exact_zero(value_type, ctx)?
                .ok_or(ValueCollectionHalt::Fault("sum-family-invalid"))
        }
    };
    let magnitude = Rational::from_parts(
        &Integer::zero(),
        &Integer::one(),
        ctx.bounds(),
        ctx.builder(),
    )?;
    Ok(Value::Quantity(Quantity::new(magnitude, unit.clone())))
}

pub(super) fn admits(
    value_type: &ValueType,
    value: &Value,
    ctx: &impl Scope,
) -> Result<bool, filament_exact::Stop> {
    match (value_type, value) {
        (ValueType::CarriedQuantity(carried), Value::Quantity(quantity)) => Ok(quantity.unit()
            == carried.unit()
            && carried::carrier_admits(carried, quantity.magnitude(), ctx)?),
        _ => value_type.admits(value, ctx.bounds(), ctx.builder()),
    }
}
