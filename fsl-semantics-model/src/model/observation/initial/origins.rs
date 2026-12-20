// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact native write shadows over the original admitted origin roots.

use ix_trace_rs::implements;

use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, NodeKey, StorageBudget};
use filament_semantic_value::declaration::FieldRef;

use crate::model::object_environment::{
    ReferenceOriginIndices, ReferenceOriginWrites, ReferenceOrigins,
};
use crate::model::observation::{fault, Observation, ObservationPreparationError};
use crate::model::state::{ModelState, StateField, StateModel};

type Row = (NodeKey, String, FieldRef, ReferenceOrigins);

#[allow(clippy::too_many_arguments)]
#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn field_row(
    model: &StateModel,
    indices: &ReferenceOriginIndices,
    population: &DeclarationKey,
    object: &str,
    field: &StateField,
    origins: ReferenceOrigins,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Row>, ObservationPreparationError> {
    let Some(holder) = indices.population_node_with_work(population, &mut |_| bounds.poll())?
    else {
        return Ok(None);
    };
    let holder = holder.clone();
    let field = model
        .field_identity_for_origins_with_budget(field, bounds, storage)?
        .ok_or_else(|| fault("state-origin-field-owner-unresolved"))?;
    Ok(Some((holder, object.to_owned(), field, origins)))
}

/// The origin rows of `fields`, prepared under the caller's bounds and
/// storage.
#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(crate) fn field_origin_rows<'a>(
    model: &StateModel,
    indices: &ReferenceOriginIndices,
    fields: impl IntoIterator<
        Item = (
            &'a DeclarationKey,
            &'a str,
            &'a StateField,
            &'a ReferenceOrigins,
        ),
    >,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Row>, ObservationPreparationError> {
    let mut rows = Vec::new();
    for (population, key, field, origins) in fields {
        bounds.poll()?;
        if let Some(row) = field_row(
            model,
            indices,
            population,
            key,
            field,
            origins.clone(),
            bounds,
            storage,
        )? {
            rows.push(row);
        }
    }
    Ok(rows)
}

/// The shadow rows of `writes` for the caller's delta constructor, prepared
/// under the caller's bounds and storage.
#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(crate) fn origin_shadow_rows(
    model: &StateModel,
    state: &ModelState,
    indices: &ReferenceOriginIndices,
    writes: Option<&ReferenceOriginWrites>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Row>, ObservationPreparationError> {
    let mut rows = Vec::new();
    let Some(writes) = writes else {
        return Ok(rows);
    };
    for (population, object, key) in writes.iter() {
        bounds.poll()?;
        let Some(object_state) = state
            .populations
            .get(population)
            .and_then(|objects| objects.get(object.as_str()))
        else {
            continue;
        };
        let fields = model
            .prepared_fields_with_budget(&object_state.type_identity, bounds)?
            .ok_or_else(|| fault("state-origin-fields-not-prepared"))?;
        if let Some(field) = fields.iter().find(|field| &field.key == key) {
            if let Some(row) = field_row(
                model,
                indices,
                population,
                object,
                field,
                ReferenceOrigins::default(),
                bounds,
                storage,
            )? {
                rows.push(row);
            }
        }
    }
    Ok(rows)
}

/// `observation` with the origin indices of `indices` and the shadows of
/// `writes` installed, prepared under the caller's bounds and storage.
#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(crate) fn install_origins(
    model: &StateModel,
    state: &ModelState,
    mut observation: Observation,
    indices: &ReferenceOriginIndices,
    writes: Option<&ReferenceOriginWrites>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Observation, ObservationPreparationError> {
    let rows = origin_shadow_rows(model, state, indices, writes, bounds, storage)?;
    observation.environment = if rows.is_empty() {
        observation
            .environment
            .with_reference_origin_indices(indices.clone())
    } else {
        observation
            .environment
            .with_reference_origin_indices_delta_with_budget(indices, rows, bounds, storage)?
    };
    Ok(observation)
}
