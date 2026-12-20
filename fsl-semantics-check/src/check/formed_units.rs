// SPDX-License-Identifier: AGPL-3.0-or-later
//! Identifying the compound units a checked stage formed (FR-142, FR-400).

use filament_checked::model::function::FormedUnits;
use filament_exact::Stop;
use filament_semantic_value::quantity::{IdentifiedUnit, UnitTable};
use filament_semantic_value::semantic_node::IdentityRefusal;

use super::exact_ops::Exact;

/// Identify every unit of `table` once, as the units a checked stage formed,
/// each copied and identified under `exact`. Evaluation and later clause
/// checking seed their unit scope from the result with [`FormedUnits::seed`]
/// without re-identifying or copying a table.
///
/// # Errors
///
/// The [`Stop`] of a copy or an identification; the inner refusal as
/// [`IdentifiedUnit::new`].
pub(crate) fn identify_formed_units(
    table: &UnitTable,
    exact: Exact<'_>,
) -> Result<Result<FormedUnits, IdentityRefusal>, Stop> {
    let mut units = Vec::new();
    for unit in table.ids().filter_map(|id| table.get(id)) {
        let unit = unit.checked_copy(exact.bounds(), exact.storage())?;
        match IdentifiedUnit::new(
            unit,
            exact.canonical_limits(),
            exact.bounds(),
            exact.storage(),
        )? {
            Ok(identified) => units.push(identified),
            Err(refusal) => return Ok(Err(refusal)),
        }
    }
    Ok(Ok(filament_checked::construct::formed_units(units)))
}
