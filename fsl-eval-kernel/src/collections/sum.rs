// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scalar additions and empty totals for the checked collection iterator.

use filament_exact::{
    evaluate_ieee, IeeeFlags, IeeeOperation, IeeeValue, IeeeWidth, Value, ValueType,
};
use filament_semantic_value::loss::ValueLoss;

use crate::value_stop::into_stop;

use super::{exact_zero, is_exact_sum, sum_exact, Scope, ValueCollectionHalt};

/// Whether this kernel settles the sum, including its empty result.
#[must_use]
pub fn is_scalar_sum(value_type: &ValueType) -> bool {
    is_exact_sum(value_type) || matches!(value_type, ValueType::Float(_))
}

/// Advance a checked sum using the original total type and IEEE authority.
///
/// # Errors
/// The original addition, domain or storage stop, or a checked invariant failure.
pub fn sum_step(
    value_type: &ValueType,
    total: Option<Value>,
    summand: Value,
    has_ieee_profile: bool,
    ctx: &impl Scope,
) -> Result<(Value, Option<ValueLoss>), ValueCollectionHalt> {
    let ValueType::Float(float) = value_type else {
        let (value, loss) = sum_exact(value_type, total, summand, ctx)
            .ok_or(ValueCollectionHalt::Fault("sum-family-invalid"))??;
        return Ok((value, loss.map(ValueLoss::Decimal)));
    };
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let Some(total) = total else {
        return if value_type.admits(&summand, bounds, storage)? {
            Ok((summand, None))
        } else {
            Err(ValueCollectionHalt::SumSeedOutOfDomain)
        };
    };
    let (Value::Float(total), Value::Float(summand)) = (total, summand) else {
        return Err(ValueCollectionHalt::Fault("sum-accumulator-value-invalid"));
    };
    if !has_ieee_profile {
        return Err(ValueCollectionHalt::Fault("ieee-profile-unresolved"));
    }
    let result = into_stop(
        evaluate_ieee(
            IeeeOperation::Add(total, summand),
            float.rounding(),
            bounds,
            storage,
        )
        .map_err(|_| ValueCollectionHalt::Fault("ieee-operation-rejected"))?,
    )?;
    Ok((
        Value::Float(result.value()),
        (result.flags() != IeeeFlags::EMPTY).then_some(ValueLoss::IeeeFlags(result.flags())),
    ))
}

pub(super) fn scalar_sum_zero(
    value_type: &ValueType,
    ctx: &impl Scope,
) -> Result<Value, ValueCollectionHalt> {
    if let ValueType::Float(float) = value_type {
        let zero = match float.width() {
            IeeeWidth::Binary32 => IeeeValue::binary32(0),
            IeeeWidth::Binary64 => IeeeValue::binary64(0),
        };
        return Ok(Value::Float(zero));
    }
    exact_zero(value_type, ctx)?.ok_or(ValueCollectionHalt::Fault("sum-family-invalid"))
}
