// SPDX-License-Identifier: AGPL-3.0-or-later
//! Placement of checked quantities in a target unit and optional carrier.

use filament_exact::{
    Bounds, DecimalLoss, IllTyped, Integer, Quantity, QuantityCarrier, Rational, Stop,
    StorageBudget, UnitId, Value, ValueType,
};
use filament_semantic_value::quantity::{
    convert_quantity, Conversion, ConvertedValue, QuantityTarget, UnitScope,
};
use ix_trace_rs::implements;

use crate::value_stop::into_stop;

/// A failure to place an already checked quantity conversion.
#[derive(Debug)]
pub enum QuantityConversionError {
    /// The original typed Exact stop.
    Kernel(Stop),
    /// The evaluated source is not a quantity.
    SourceValue,
    /// The checked source type is not a quantity type.
    SourceType,
    /// The checked target type is not a quantity type.
    TargetType,
    /// A source or target unit is missing from the supplied original scope.
    UnresolvedUnit,
    /// The underlying conversion rejected the supply of checked units.
    IllTyped(IllTyped),
}

impl From<Stop> for QuantityConversionError {
    fn from(stop: Stop) -> Self {
        Self::Kernel(stop)
    }
}

/// A completed placement before the caller records any loss and obtains the
/// carried magnitude. Both operations use the original execution owners.
#[derive(Debug)]
pub struct QuantityConversion<'a> {
    placement: Conversion,
    unit: UnitId,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl QuantityConversion<'_> {
    /// Copy the placement's original loss under the conversion's owners.
    /// The caller locates it before materializing the result quantity.
    ///
    /// # Errors
    /// A typed Exact stop while copying the loss.
    pub fn copy_loss(&self) -> Result<Option<DecimalLoss>, Stop> {
        self.placement
            .value()
            .loss()
            .map(|loss| loss.checked_copy(self.bounds, self.storage))
            .transpose()
    }

    /// Form the quantity with the placed magnitude and original target unit.
    ///
    /// # Errors
    /// A typed Exact stop while forming the magnitude.
    pub fn into_quantity(self) -> Result<Quantity, Stop> {
        let (bounds, storage) = (self.bounds, self.storage);
        let magnitude = match self.placement.value() {
            ConvertedValue::Exact(exact) => exact.checked_copy(bounds, storage)?,
            ConvertedValue::Decimal(result) => result
                .value()
                .representation()
                .to_rational(bounds, storage)?,
            ConvertedValue::Integer { value, .. } => {
                Rational::from_parts(value, &Integer::one(), bounds, storage)?
            }
        };
        Ok(Quantity::new(magnitude, self.unit))
    }
}

/// Place an evaluated quantity in the target unit and its optional carrier.
/// Native callers use this for explicit conversions involving a carrier.
///
/// # Errors
/// The original Exact stop or the precise failed checked precondition.
#[implements("FSpec-FR-144-AC-35")]
pub fn convert<'a>(
    source_type: &ValueType,
    target_type: &ValueType,
    value: &Value,
    units: &UnitScope<'_>,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
) -> Result<QuantityConversion<'a>, QuantityConversionError> {
    use QuantityConversionError as Error;

    let Value::Quantity(quantity) = value else {
        return Err(Error::SourceValue);
    };
    let source = units.resolve(quantity).ok_or(Error::UnresolvedUnit)?;
    let (unit, target) = match target_type {
        ValueType::Quantity(unit) => (unit.clone(), QuantityTarget::Exact),
        ValueType::CarriedQuantity(target) => (
            target.unit().clone(),
            QuantityTarget::Carried(carrier_copy(target.carrier(), bounds, storage)?),
        ),
        _ => return Err(Error::TargetType),
    };
    if !matches!(
        source_type,
        ValueType::Quantity(_) | ValueType::CarriedQuantity(_)
    ) {
        return Err(Error::SourceType);
    }
    let target_unit = units.get(unit.clone()).ok_or(Error::UnresolvedUnit)?;
    let outcome =
        convert_quantity(source, target_unit, &target, bounds, storage).map_err(Error::IllTyped)?;
    Ok(QuantityConversion {
        placement: into_stop(outcome)?,
        unit,
        bounds,
        storage,
    })
}

fn carrier_copy(
    carrier: &QuantityCarrier,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<QuantityCarrier, Stop> {
    Ok(match carrier {
        QuantityCarrier::Decimal(decimal) => {
            QuantityCarrier::Decimal(decimal.checked_copy(bounds, storage)?)
        }
        QuantityCarrier::Integer { domain, rounding } => QuantityCarrier::Integer {
            domain: domain.checked_copy(bounds, storage)?,
            rounding: *rounding,
        },
        QuantityCarrier::Rational(domain) => {
            QuantityCarrier::Rational(domain.checked_copy(bounds, storage)?)
        }
    })
}
