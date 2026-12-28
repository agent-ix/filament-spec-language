// SPDX-License-Identifier: AGPL-3.0-or-later
//! Quantity conversions over the original checked unit definitions.

use filament_contract_model::OperationModeKind;
use filament_exact::{
    Bounds, QuantityCarrier, RoundingMode, Stop, StorageBudget, Value, ValueType,
};
use filament_semantic_value::{
    declaration::{operand_value, EqualityOperand, OperandValue, TypeEnvironment},
    quantity::UnitScope,
};
use fsl_eval_kernel::quantity_conversion::{convert, QuantityConversionError};

use super::{CatalogLaw, ScalarEvaluation};

#[derive(Clone, Copy, Debug)]
pub(super) struct QuantitySource<'a> {
    pub(super) units: &'a fsl_package_base::unit_world::AdmittedUnitWorld<'a>,
    pub(super) domain: &'a ValueType,
}

#[derive(Clone, Copy)]
pub(crate) struct QuantityApplication<'a> {
    mode: RoundingMode,
    source: Option<QuantitySource<'a>>,
}

impl<'a> QuantityApplication<'a> {
    pub(super) fn from_checked(law: &CatalogLaw<'a>) -> Option<Self> {
        let mode = law.checked().read().ok()?.mode?;
        if mode.kind != OperationModeKind::Rounding {
            return None;
        }
        Some(Self {
            mode: RoundingMode::from_code(mode.value)?,
            source: law.quantity,
        })
    }

    pub(super) fn admits(self, source: &ValueType, target: &ValueType) -> bool {
        let rounding = match target {
            ValueType::Quantity(_) => RoundingMode::Exact,
            ValueType::CarriedQuantity(target) => match target.carrier() {
                QuantityCarrier::Integer { rounding, .. } => *rounding,
                QuantityCarrier::Decimal(target) => target.rounding(),
                QuantityCarrier::Rational(_) => RoundingMode::Exact,
            },
            _ => return false,
        };
        rounding == self.mode
            && match source {
                ValueType::Quantity(_) | ValueType::CarriedQuantity(_) => true,
                ValueType::BoundedQuantity(_) => !matches!(target, ValueType::CarriedQuantity(_)),
                _ => false,
            }
    }

    pub(super) fn evaluate(
        self,
        value: &Value,
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ScalarEvaluation>, Stop> {
        let Some(source) = self.source else {
            return Ok(None);
        };
        let units = UnitScope::new(source.units.table());
        if matches!(source.domain, ValueType::CarriedQuantity(_))
            || matches!(target, ValueType::CarriedQuantity(_))
        {
            return match convert(source.domain, target, value, &units, bounds, storage) {
                Ok(conversion) => Ok(Some(ScalarEvaluation::Quantity(conversion))),
                Err(QuantityConversionError::Kernel(stop)) => Err(stop),
                Err(_) => Ok(None),
            };
        }
        let operand = EqualityOperand::converted(
            source.domain.checked_copy(bounds, storage)?,
            target.checked_copy(bounds, storage)?,
        );
        // The semantic-value operand reader checks the Quantity leaf with
        // Exact membership. Its original UnitScope supplies the conversion.
        let value = match operand_value(
            &TypeEnvironment::default(),
            &operand,
            value,
            &units,
            bounds,
            storage,
        )? {
            OperandValue::Borrowed(value) => value.checked_copy(bounds, storage)?,
            OperandValue::Owned(value) => value,
        };
        Ok(Some(ScalarEvaluation::Value(value, None)))
    }
}
