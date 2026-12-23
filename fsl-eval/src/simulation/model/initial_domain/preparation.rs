// SPDX-License-Identifier: AGPL-3.0-or-later
//! Field-domain preparation of the complete initial domain.

use super::super::clock_domain::construction_stop;
use super::super::domain::values::Values;
use super::{assignment, required, Field, ModelSimState, ModelSystem};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use filament_exact::ValueType;
use ix_trace_rs::implements;

/// The first base's skeletal state and the domain of each field its objects
/// declare, in population, object and declaration order; `Ok(None)` when
/// there is no base or a field has no finite domain.
#[implements("FR-120-AC-37", "FR-752-AC-12", "FR-226-AC-13")]
pub(super) fn prepared(
    system: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Option<(ModelSimState, Vec<Field>)>, ExpansionFailure> {
    let Some(base) = system.initial_base.first() else {
        return Ok(None);
    };
    let mut admission = Values::new(ctx);
    let mut references = Vec::new();
    for objects in base.state().populations.values() {
        for (key, object) in objects.iter() {
            let reference = admission.object_reference(&system.model, &object.type_identity, key);
            if let Some(error) = admission.stopped.take() {
                return Err(construction_stop(error));
            }
            if let Some(reference) = reference {
                let pushed = admission.push(&mut references, reference);
                required(&mut admission, pushed)?;
            }
        }
    }
    let mut fields = Vec::new();
    for (population, objects) in &base.state().populations {
        for (object, row) in objects.iter() {
            let polled = admission.poll();
            required(&mut admission, polled)?;
            let Some(declared) = system.fields.get(&row.type_identity) else {
                continue;
            };
            for field in declared.iter() {
                let polled = admission.poll();
                required(&mut admission, polled)?;
                let optional;
                let value_type = if field.optional {
                    let payload = field
                        .value_type
                        .checked_copy(ctx.bounds(), ctx.builder())
                        .map_err(ExpansionFailure::from_stop)?;
                    optional = ValueType::option(payload, ctx.bounds(), ctx.builder())
                        .map_err(ExpansionFailure::from_stop)?;
                    &optional
                } else {
                    &*field.value_type
                };
                let Some(values) = system.value_domain(value_type, &references, ctx)? else {
                    return Ok(None);
                };
                for text in [
                    &population.package[..],
                    &population.node[..],
                    &object[..],
                    &field.key.package[..],
                    &field.key.node[..],
                ] {
                    let room = admission.text_room(text);
                    required(&mut admission, room)?;
                }
                let ready = Field {
                    population: population.clone(),
                    object: object.to_string(),
                    field: field.key.clone(),
                    optional: field.optional,
                    values,
                };
                let pushed = admission.push(&mut fields, ready);
                required(&mut admission, pushed)?;
            }
        }
    }
    Ok(Some((assignment::copy(base, ctx)?, fields)))
}
