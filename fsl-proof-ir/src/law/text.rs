// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked conversion through the native Text and String scanner.

use filament_exact::{Bounds, IeeeWidth, RoundingMode, Stop, StorageBudget, Value, ValueType};
use filament_semantic_value::{loss::ValueLoss, quantity::UnitScope};

use super::{CatalogLaw, OperationId, QuantitySource, ScalarEvaluation, ScalarObservation};

#[derive(Clone, Copy)]
enum Source {
    Text,
    String,
}

#[derive(Clone, Copy)]
enum Target {
    Integer,
    Decimal(RoundingMode),
    Rational,
    Float(IeeeWidth, RoundingMode),
    Quantity,
}

#[derive(Clone, Copy)]
pub(crate) struct TextApplication<'a> {
    source: Source,
    target: Target,
    units: Option<QuantitySource<'a>>,
}

impl<'a> TextApplication<'a> {
    pub(super) fn from_checked(law: &CatalogLaw<'a>) -> Option<Self> {
        use OperationId::{
            StringToDecimal, StringToFloat32, StringToFloat64, StringToInteger, StringToQuantity,
            StringToRational, TextToDecimal, TextToFloat32, TextToFloat64, TextToInteger,
            TextToQuantity, TextToRational,
        };
        let (source, target) = match law.operation() {
            TextToInteger => (Source::Text, Target::Integer),
            StringToInteger => (Source::String, Target::Integer),
            TextToDecimal => (Source::Text, Target::Decimal(law.rounding_mode()?)),
            StringToDecimal => (Source::String, Target::Decimal(law.rounding_mode()?)),
            TextToRational => (Source::Text, Target::Rational),
            StringToRational => (Source::String, Target::Rational),
            TextToFloat32 => (
                Source::Text,
                Target::Float(IeeeWidth::Binary32, law.rounding_mode()?),
            ),
            StringToFloat32 => (
                Source::String,
                Target::Float(IeeeWidth::Binary32, law.rounding_mode()?),
            ),
            TextToFloat64 => (
                Source::Text,
                Target::Float(IeeeWidth::Binary64, law.rounding_mode()?),
            ),
            StringToFloat64 => (
                Source::String,
                Target::Float(IeeeWidth::Binary64, law.rounding_mode()?),
            ),
            TextToQuantity if law.rounding_mode() == Some(RoundingMode::Exact) => {
                (Source::Text, Target::Quantity)
            }
            StringToQuantity if law.rounding_mode() == Some(RoundingMode::Exact) => {
                (Source::String, Target::Quantity)
            }
            _ => return None,
        };
        Some(Self {
            source,
            target,
            units: law.quantity,
        })
    }

    pub(super) fn admits(self, source: &ValueType, target: &ValueType) -> bool {
        matches!(
            (self.source, source),
            (Source::Text, ValueType::Text(_)) | (Source::String, ValueType::String)
        ) && match (self.target, target) {
            (Target::Integer, ValueType::Integer | ValueType::Int(_))
            | (Target::Rational, ValueType::Rational(_))
            | (Target::Quantity, ValueType::Quantity(_)) => true,
            (Target::Decimal(mode), ValueType::Decimal(target)) => target.rounding() == mode,
            (Target::Float(width, mode), ValueType::Float(target)) => {
                target.width() == width && target.rounding() == mode
            }
            _ => false,
        }
    }

    pub(crate) fn needs_unit_scope(self) -> bool {
        matches!(self.target, Target::Quantity)
    }

    pub(super) fn evaluate(
        self,
        source: &Value,
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ScalarEvaluation>, Stop> {
        let scope;
        let units = if self.needs_unit_scope() {
            let Some(source) = self.units else {
                return Ok(None);
            };
            let table = source.units.table();
            scope = UnitScope::new(table);
            Some((table, &scope))
        } else {
            None
        };
        let (value, loss) =
            fsl_eval_kernel::text_conversion::convert(units, target, source, bounds, storage)?;
        let observation = loss.map(|loss| match loss {
            ValueLoss::Decimal(loss) => ScalarObservation::DecimalLoss(loss),
            ValueLoss::IeeeExact(loss) => ScalarObservation::IeeeExactLoss(loss),
            ValueLoss::IeeeFlags(flags) => ScalarObservation::IeeeFlags(flags),
        });
        Ok(Some(ScalarEvaluation::Value(value, observation)))
    }
}
