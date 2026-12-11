// SPDX-License-Identifier: AGPL-3.0-or-later
//! Identifying the compound units a checked stage formed (FR-142, FR-400).

use filament_checked::model::function::FormedUnits;
use filament_semantic_value::quantity::{IdentifiedUnit, UnitTable};

/// Identify every unit of `table` once, as the units a checked stage formed.
/// Evaluation and later clause checking seed their unit scope from the result
/// with [`FormedUnits::seed`] without re-identifying or copying a table.
///
/// # Errors
///
/// As [`IdentifiedUnit::new`].
pub(crate) fn identify_formed_units(
    table: &UnitTable,
) -> Result<FormedUnits, filament_semantic_value::semantic_node::IdentityRefusal> {
    table
        .ids()
        .filter_map(|id| table.get(id))
        .map(|unit| IdentifiedUnit::new(unit.clone()))
        .collect::<Result<Vec<_>, _>>()
        .map(filament_checked::construct::formed_units)
}
