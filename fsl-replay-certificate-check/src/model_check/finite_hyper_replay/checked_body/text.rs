// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker lends its original unit binding and execution limits to Exact.

use crate::certificate::exact_ops::Route;
use filament_exact::{convert_numeric_text, NumericTextLoss, Stop, Value, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::UnitScope;
use ix_trace_rs::implements;

/// Check an admitted text conversion under the checker's original route.
#[implements(
    "FSpec-FR-478-AC-1",
    "FSpec-FR-478-AC-5",
    "FSpec-FR-478-AC-11",
    "FSpec-FR-478-AC-13"
)]
pub(super) fn convert(
    types: &TypeEnvironment,
    units: &UnitScope<'_>,
    target: &ValueType,
    source: &Value,
    exec: &(impl Route + ?Sized),
) -> Result<(Value, Option<ValueLoss>), Stop> {
    let unit_name = match target {
        ValueType::Quantity(unit) if units.get(unit.clone()).is_some() => unit
            .declared_key()
            .and_then(|key| types.units().nominal_node(key))
            .and_then(|node| node.declaration.qualified_declaration.last())
            .map(String::as_str),
        _ => None,
    };
    let (value, loss) =
        convert_numeric_text(source, target, unit_name, exec.bounds(), exec.storage())?;
    let loss = loss.map(|loss| match loss {
        NumericTextLoss::Decimal(loss) => ValueLoss::Decimal(loss),
        NumericTextLoss::IeeeFlags(flags) => ValueLoss::IeeeFlags(flags),
    });
    Ok((value, loss))
}
