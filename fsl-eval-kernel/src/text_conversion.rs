// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original unit and loss loans for Exact's numeric text conversion.

use crate::value_stop::refused;
use filament_exact::{
    convert_numeric_text, Bounds, CheckedInvariantCause, NumericTextLoss, Refusal, Stop,
    StorageBudget, UnitId, Value, ValueType,
};
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::{UnitScope, UnitTable};

/// Convert one admitted `Text` or `String` value to its checked numeric target.
///
/// A quantity target uses the original package unit table and active unit scope.
///
/// # Errors
/// The existing typed parse, target admission, rounding or resource stop.
pub fn convert(
    units: Option<(&UnitTable, &UnitScope<'_>)>,
    target: &ValueType,
    source: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(Value, Option<ValueLoss>), Stop> {
    let unit_name = match target {
        ValueType::Quantity(unit) => {
            let (table, scope) = units.ok_or_else(unresolved_unit)?;
            let name = declared_unit_name(table, unit).ok_or_else(unresolved_unit)?;
            scope.get(unit.clone()).ok_or_else(unresolved_unit)?;
            Some(name)
        }
        _ => None,
    };
    let (value, loss) = convert_numeric_text(source, target, unit_name, bounds, storage)?;
    Ok((
        value,
        loss.map(|loss| match loss {
            NumericTextLoss::Decimal(loss) => ValueLoss::Decimal(loss),
            NumericTextLoss::IeeeFlags(flags) => ValueLoss::IeeeFlags(flags),
        }),
    ))
}

fn declared_unit_name<'a>(table: &'a UnitTable, unit: &UnitId) -> Option<&'a str> {
    let key = unit.declared_key()?;
    table
        .nominal_node(key)?
        .declaration
        .qualified_declaration
        .last()
        .map(String::as_str)
}

fn unresolved_unit() -> Stop {
    refused(Refusal::CheckedInvariant {
        cause: CheckedInvariantCause::ValueKindMismatch,
    })
}
