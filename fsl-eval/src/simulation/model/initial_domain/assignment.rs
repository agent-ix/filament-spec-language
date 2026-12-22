// SPDX-License-Identifier: AGPL-3.0-or-later
//! The materialization and write order of one initial field assignment.

use super::super::clock_domain::construction_stop;
use super::super::domain::values::Values;
use super::{Field, ModelSimState};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use filament_exact::{StorageBox, Value};
use ix_trace_rs::implements;

/// A copy of the initial base `original`, admitted under the bounds of `ctx`.
#[implements("FR-226-AC-13")]
pub(super) fn copy(
    original: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<ModelSimState, ExpansionFailure> {
    original
        .clone_initial_with_values(&mut Values::new(ctx))
        .map_err(construction_stop)
}

/// Write `value` to `field` of `state`. `Ok(None)` when the object is
/// absent or an optional field's value is not an option.
#[implements("FR-226-AC-13", "FR-226-AC-9")]
pub(super) fn assign(
    state: &mut ModelSimState,
    field: &Field,
    value: Value,
    ctx: &EvalContext<'_>,
) -> Result<Option<()>, ExpansionFailure> {
    state
        .reset_key_memo_with_values(&mut Values::new(ctx))
        .map_err(construction_stop)?;
    if !state
        .state()
        .populations
        .get(&field.population)
        .is_some_and(|objects| objects.contains_key(field.object.as_str()))
    {
        return Ok(None);
    }
    let value = if field.optional {
        let Value::Option(option) = value else {
            return Ok(None);
        };
        let Some(payload) = option.payload() else {
            return Ok(Some(()));
        };
        payload
            .checked_copy(ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from_stop)?
    } else {
        value
    };
    let value = StorageBox::admitted(value, ctx.bounds(), ctx.builder())
        .map_err(ExpansionFailure::from_stop)?;
    Ok(state.write_field(&field.population, &field.object, &field.field, Some(value)))
}
