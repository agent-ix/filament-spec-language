// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact native write shadows over the original admitted origin roots.

use ix_trace_rs::implements;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::NodeKey;
use filament_semantic_value::declaration::FieldRef;
use fsl_foundation::budget::DiagnosticPreparationBudget;

use super::provision::{Caller, Legacy, Provision};
use crate::model::object_environment::{
    ReferenceOriginIndices, ReferenceOriginWrites, ReferenceOrigins,
};
use crate::model::observation::{
    fault, AdmissionFailure, Observation, ObservationPreparationError,
};
use crate::model::state::{ModelState, StateField, StateModel};
use crate::source::footprint::FootprintBudget;

type Row = (NodeKey, String, FieldRef, ReferenceOrigins);

// Policies extend the SAME original observer's preparation operations. They
// create no alternate state walk, value relation or origin index.
trait Custody: Provision {
    fn origins(&mut self, origins: &ReferenceOrigins) -> Result<ReferenceOrigins, Self::Error>;
    fn fields(
        &mut self,
        model: &StateModel,
        key: &DeclarationKey,
    ) -> Result<Option<Arc<Vec<StateField>>>, Self::Error>;
    fn field_identity(
        &mut self,
        model: &StateModel,
        field: &StateField,
    ) -> Result<Option<FieldRef>, Self::Error>;
    fn population(
        &mut self,
        indices: &ReferenceOriginIndices,
        population: &DeclarationKey,
    ) -> Result<Option<NodeKey>, Self::Error>;
}

impl Custody for Legacy {
    #[implements("FR-226-AC-9")]
    fn origins(&mut self, origins: &ReferenceOrigins) -> Result<ReferenceOrigins, Self::Error> {
        Ok(origins.clone())
    }
    #[implements("FR-226-AC-9")]
    fn fields(
        &mut self,
        model: &StateModel,
        key: &DeclarationKey,
    ) -> Result<Option<Arc<Vec<StateField>>>, Self::Error> {
        model.fields_shared(key)
    }
    #[implements("FR-226-AC-9")]
    fn field_identity(
        &mut self,
        model: &StateModel,
        field: &StateField,
    ) -> Result<Option<FieldRef>, Self::Error> {
        Ok(model.field_identity(field))
    }
    #[implements("FR-226-AC-9")]
    fn population(
        &mut self,
        indices: &ReferenceOriginIndices,
        population: &DeclarationKey,
    ) -> Result<Option<NodeKey>, Self::Error> {
        indices
            .population_node_with_work(population, &mut |_| Ok::<_, AdmissionFailure>(()))
            .map(|node| node.cloned())
    }
}

impl<B: DiagnosticPreparationBudget + FootprintBudget + ?Sized> Custody for Caller<'_, B> {
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn origins(&mut self, origins: &ReferenceOrigins) -> Result<ReferenceOrigins, Self::Error> {
        origins
            .try_clone_with_budget(self.budget)
            .map_err(|_| ObservationPreparationError::Denied)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn fields(
        &mut self,
        model: &StateModel,
        key: &DeclarationKey,
    ) -> Result<Option<Arc<Vec<StateField>>>, Self::Error> {
        model.prepared_fields_with_budget(key, self.budget)
    }
    #[implements("FR-226-AC-9")]
    fn field_identity(
        &mut self,
        model: &StateModel,
        field: &StateField,
    ) -> Result<Option<FieldRef>, Self::Error> {
        model.field_identity_for_origins_with_budget(field, self.budget)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn population(
        &mut self,
        indices: &ReferenceOriginIndices,
        population: &DeclarationKey,
    ) -> Result<Option<NodeKey>, Self::Error> {
        let node = indices.population_node_with_work(population, &mut |units| {
            self.budget
                .work(units)
                .map_err(|_| ObservationPreparationError::Denied)
        })?;
        let Some(node) = node else {
            return Ok(None);
        };
        self.budget
            .retain_node_input(node)
            .map_err(|_| ObservationPreparationError::Denied)?;
        self.budget
            .work(1)
            .map_err(|_| ObservationPreparationError::Denied)?;
        self.budget
            .reserve(8)
            .map_err(|_| ObservationPreparationError::Denied)?;
        Ok(Some(node.clone()))
    }
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn field_row<P: Custody>(
    model: &StateModel,
    indices: &ReferenceOriginIndices,
    population: &DeclarationKey,
    object: &str,
    field: &StateField,
    origins: ReferenceOrigins,
    provision: &mut P,
) -> Result<Option<Row>, P::Error> {
    let Some(holder) = provision.population(indices, population)? else {
        return Ok(None);
    };
    let owner = provision.text(object)?;
    let field = provision
        .field_identity(model, field)?
        .ok_or_else(|| P::Error::from(fault("state-origin-field-owner-unresolved")))?;
    Ok(Some((holder, owner, field, origins)))
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn field_rows<'a, P: Custody>(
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
    provision: &mut P,
) -> Result<Vec<Row>, P::Error> {
    let mut rows = provision.list(0)?;
    let mut fields = fields.into_iter();
    loop {
        provision.step()?;
        let Some((population, key, field, origins)) = fields.next() else {
            break;
        };
        let origins = provision.origins(origins)?;
        if let Some(row) = field_row(model, indices, population, key, field, origins, provision)? {
            provision.slot(&mut rows)?;
            rows.push(row);
        }
    }
    Ok(rows)
}

#[implements("FR-226-AC-9")]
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
) -> Result<Vec<Row>, AdmissionFailure> {
    field_rows(model, indices, fields, &mut Legacy)
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(crate) fn field_origin_rows_with_budget<'a, B>(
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
    budget: &mut B,
) -> Result<Vec<Row>, ObservationPreparationError>
where
    B: DiagnosticPreparationBudget + FootprintBudget + ?Sized,
{
    field_rows(model, indices, fields, &mut Caller { budget })
}

/// Copy original preparation text through the SAME observer String operation.
/// This grants no owner and preserves initialized LEN versus physical permission.
///
/// # Errors
/// The caller's first denial, exact allocation request or size overflow.
#[implements("FR-226-AC-13")]
pub fn copy_preparation_text<B>(
    text: &str,
    budget: &mut B,
) -> Result<String, ObservationPreparationError>
where
    B: DiagnosticPreparationBudget + FootprintBudget + ?Sized,
{
    Caller { budget }.text(text)
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn shadow_rows<P: Custody>(
    model: &StateModel,
    state: &ModelState,
    indices: &ReferenceOriginIndices,
    writes: Option<&ReferenceOriginWrites>,
    provision: &mut P,
) -> Result<Vec<Row>, P::Error> {
    let mut rows = provision.list(0)?;
    let Some(writes) = writes else {
        return Ok(rows);
    };
    let mut writes = writes.iter();
    loop {
        provision.step()?;
        let Some((population, object, key)) = writes.next() else {
            break;
        };
        provision.key_map(&state.populations, population)?;
        let Some(objects) = state.populations.get(population) else {
            continue;
        };
        // The object keys are original Arc<str> rather than another String map.
        provision.step()?;
        let mut held = objects.keys();
        loop {
            provision.step()?;
            let Some(held) = held.next() else {
                break;
            };
            provision.text_match(held, object)?;
        }
        let Some(object_state) = objects.get(object.as_str()) else {
            continue;
        };
        let fields = provision
            .fields(model, &object_state.type_identity)?
            .ok_or_else(|| P::Error::from(fault("state-origin-fields-not-prepared")))?;
        let mut fields = fields.iter();
        loop {
            provision.step()?;
            let Some(field) = fields.next() else {
                break;
            };
            provision.key_match(&field.key, key)?;
            if &field.key != key {
                continue;
            }
            if let Some(row) = field_row(
                model,
                indices,
                population,
                object,
                field,
                ReferenceOrigins::default(),
                provision,
            )? {
                provision.slot(&mut rows)?;
                rows.push(row);
            }
            break;
        }
    }
    Ok(rows)
}

#[implements("FR-226-AC-9")]
pub(crate) fn install_origins(
    model: &StateModel,
    state: &ModelState,
    mut observation: Observation,
    indices: &ReferenceOriginIndices,
    writes: Option<&ReferenceOriginWrites>,
) -> Result<Observation, AdmissionFailure> {
    let rows = shadow_rows(model, state, indices, writes, &mut Legacy)?;
    observation.environment = if rows.is_empty() {
        observation
            .environment
            .with_reference_origin_indices(indices.clone())
    } else {
        observation
            .environment
            .with_reference_origin_indices_delta(indices, rows)
    };
    Ok(observation)
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(crate) fn install_origins_with_budget<B>(
    model: &StateModel,
    state: &ModelState,
    mut observation: Observation,
    indices: &ReferenceOriginIndices,
    writes: Option<&ReferenceOriginWrites>,
    budget: &mut B,
) -> Result<Observation, ObservationPreparationError>
where
    B: DiagnosticPreparationBudget + FootprintBudget + ?Sized,
{
    let rows = origin_shadow_rows_with_budget(model, state, indices, writes, budget)?;
    observation.environment = if rows.is_empty() {
        observation.environment.with_reference_origin_indices(
            indices
                .try_clone_with_budget(budget)
                .map_err(|_| ObservationPreparationError::Denied)?,
        )
    } else {
        observation
            .environment
            .with_reference_origin_indices_delta_with_budget(indices, rows, budget)?
    };
    Ok(observation)
}

/// Lend the original shadow-row preparation to the immediate controlled
/// delta constructor. The caller owns final index construction and retention.
#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(crate) fn origin_shadow_rows_with_budget<B>(
    model: &StateModel,
    state: &ModelState,
    indices: &ReferenceOriginIndices,
    writes: Option<&ReferenceOriginWrites>,
    budget: &mut B,
) -> Result<Vec<Row>, ObservationPreparationError>
where
    B: DiagnosticPreparationBudget + FootprintBudget + ?Sized,
{
    shadow_rows(model, state, indices, writes, &mut Caller { budget })
}
