// SPDX-License-Identifier: AGPL-3.0-or-later
//! Origin custody is attached to the loan that issued a row, not its key.

use filament_exact::{FieldValue, ObjectReference, Presence, Value};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use fsl_semantics::model::object_environment::{
    ReferenceOccurrence, ReferenceOriginIndices, ReferenceOriginLocus, ReferenceOrigins,
};
use fsl_semantics::model::observation::{AdmittedValueOrigins, Observation};
use ix_trace_rs::implements;

use super::super::frames::preparation_stop;
use super::{stop, EvalContext, ExpansionFailure, ModelSimState, ModelSystem, RowUpdate, BROKEN};

/// Share the original index, including any assignments already made by the
/// admitted initial-state generator.
pub(super) fn root_origins(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<Option<ReferenceOriginIndices>, ExpansionFailure> {
    let Some((indices, writes)) = state.origin_custody() else {
        return Ok(None);
    };
    let Some(writes) = writes.filter(|writes| !writes.is_empty()) else {
        return Ok(Some(indices.clone()));
    };
    let rows = system
        .reference_model()
        .origin_shadow_rows_with_budget(
            state.state(),
            indices,
            Some(writes),
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(preparation_stop)?;
    indices
        .with_delta_with_budget(rows, ctx.bounds(), ctx.builder())
        .map(Some)
        .map_err(preparation_stop)
}

/// General finite writes and the optimized scalar producer both enumerate
/// semantic values, with no origin selected for the assigned field. Record
/// the empty override for an actual write even when the field value is equal.
pub(super) fn successor_origins<'a>(
    system: &ModelSystem<'_>,
    parent: Option<&ReferenceOriginIndices>,
    effects: impl IntoIterator<Item = RowUpdate<'a>>,
    ctx: &EvalContext<'_>,
) -> Result<Option<ReferenceOriginIndices>, ExpansionFailure> {
    let Some(parent) = parent else {
        return Ok(None);
    };
    let mut fields = Vec::new();
    let shadow = ReferenceOrigins::default();
    for effect in effects {
        let RowUpdate::Field {
            population,
            object,
            field,
            ..
        } = effect
        else {
            continue;
        };
        let key = system.type_key_of(object).ok_or_else(|| stop(BROKEN))?;
        let field = system
            .fields
            .get(key)
            .and_then(|fields| fields.iter().find(|candidate| &candidate.key == field))
            .ok_or_else(|| stop(BROKEN))?;
        let model = system.reference_model();
        let Some(identity) = model
            .field_identity_for_origins_with_budget(field, ctx.bounds(), ctx.builder())
            .map_err(preparation_stop)?
        else {
            return Err(stop(BROKEN));
        };
        let Some(node) = parent
            .population_node_with_work(population, &mut |_| ctx.bounds().poll())
            .map_err(ExpansionFailure::from_stop)?
        else {
            return Err(stop(BROKEN));
        };
        if !parent
            .field_reference_origins(node, object.object().as_str(), &identity)
            .is_some_and(|origins| !origins.is_empty())
        {
            continue;
        }
        fields.try_reserve(1).map_err(|_| {
            ExpansionFailure::allocation(std::mem::size_of_val(&(
                population,
                object.object().as_str(),
                field,
                &shadow,
            )))
        })?;
        fields.push((population, object.object().as_str(), field, &shadow));
    }
    if fields.is_empty() {
        return Ok(Some(parent.clone()));
    }
    let rows = system
        .reference_model()
        .field_origin_rows_with_budget(parent, fields, ctx.bounds(), ctx.builder())
        .map_err(preparation_stop)?;
    parent
        .with_delta_with_budget(rows, ctx.bounds(), ctx.builder())
        .map(Some)
        .map_err(preparation_stop)
}

/// Peel the admitted option wrappers, retaining the reference's exact path.
pub(super) fn optional_reference(mut value: &Value) -> Option<(&ObjectReference, usize)> {
    let mut depth = 0;
    while let Value::Option(option) = value {
        value = option.payload()?;
        depth += 1;
    }
    match value {
        Value::Reference(reference) => Some((reference, depth)),
        _ => None,
    }
}

pub(super) fn visit_references<'a>(
    value: &'a Value,
    types: &TypeEnvironment,
    paths: bool,
    ctx: &EvalContext<'_>,
    mut visit: impl FnMut(&ObjectReference, Option<Vec<PathStep>>) -> Result<bool, ExpansionFailure>,
) -> Result<bool, ExpansionFailure> {
    type Pending<'a> = (&'a Value, Option<Vec<PathStep>>);
    let mut pending = Vec::<Pending<'a>>::new();
    pending
        .try_reserve(1)
        .map_err(|_| ExpansionFailure::allocation(std::mem::size_of::<Pending<'_>>()))?;
    pending.push((value, paths.then(Vec::new)));
    while let Some((value, path)) = pending.pop() {
        ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let mut push = |child, step, optional| -> Result<(), ExpansionFailure> {
            pending
                .try_reserve(1)
                .map_err(|_| ExpansionFailure::allocation(std::mem::size_of::<Pending<'_>>()))?;
            let child_path = path.as_ref().zip(step).map(|(parent, step)| {
                let mut child_path = parent.clone();
                child_path.push(step);
                if optional {
                    child_path.push(PathStep::OptionValue);
                }
                child_path
            });
            pending.push((child, child_path));
            Ok(())
        };
        match value {
            Value::Reference(reference) => {
                if !visit(reference, path)? {
                    return Ok(false);
                }
            }
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    push(payload, Some(PathStep::OptionValue), false)?;
                }
            }
            Value::Composite(value) => {
                let shape = types
                    .composites()
                    .find(|decl| &decl.key() == value.declaration())
                    .ok_or_else(|| stop(BROKEN))?
                    .shape();
                for (index, slot) in value.slots().iter().enumerate().rev() {
                    if let FieldValue::Present(payload) = slot {
                        let (step, optional) = if path.is_some() {
                            match shape {
                                CompositeShape::Record(fields) => {
                                    let field = fields.get(index).ok_or_else(|| stop(BROKEN))?;
                                    (
                                        Some(PathStep::Field(field.name().to_owned())),
                                        field.presence() == Presence::Optional,
                                    )
                                }
                                CompositeShape::Tuple(_) => (Some(PathStep::Index(index)), false),
                                CompositeShape::Union(_) => return Err(stop(BROKEN)),
                            }
                        } else {
                            (None, false)
                        };
                        push(payload, step, optional)?;
                    }
                }
            }
            Value::Union(value) => {
                for (index, payload) in value.payload().iter().enumerate().rev() {
                    push(payload, Some(PathStep::Index(index)), false)?;
                }
            }
            Value::Collection(value) => {
                for (index, element) in value.elements().iter().enumerate().rev() {
                    push(element, Some(PathStep::Index(index)), false)?;
                }
            }
            Value::Map(value) => {
                // The Exact path alphabet has no map key/value coordinate.
                // Both children still participate in reference liveness.
                for (key, mapped) in value.entries().iter().rev() {
                    push(mapped, None, false)?;
                    push(key, None, false)?;
                }
            }
            _ => {}
        }
    }
    Ok(true)
}

/// The finite invocation ranks identify a reference selection only
/// when that reference occupies one unambiguous live population.
#[implements("FR-1070-AC-13", "FR-1097-AC-9")]
pub(super) fn value_origins(
    pre: &Observation,
    post: &Observation,
    arguments: &[(String, Value)],
    result: Option<&Value>,
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<AdmittedValueOrigins, ExpansionFailure> {
    let reference_origin = |observation: &Observation, value: &Value, locus| {
        let mut occurrences = Vec::new();
        visit_references(value, types, true, ctx, |reference, path| {
            let Some(path) = path else { return Ok(true) };
            let mut populations = observation.populations.keys().filter(|population| {
                observation
                    .environment
                    .population_members(population)
                    .is_some_and(|members| members.contains(reference))
            });
            if let Some(selected) = populations.next().filter(|_| populations.next().is_none()) {
                if let Some(population) = observation.environment.population_node(selected) {
                    occurrences.try_reserve(1).map_err(|_| {
                        ExpansionFailure::allocation(std::mem::size_of::<ReferenceOccurrence>())
                    })?;
                    occurrences.push(ReferenceOccurrence {
                        path,
                        population: population.clone(),
                    });
                }
            }
            Ok(true)
        })?;
        if occurrences.is_empty() {
            return Ok(None);
        }
        ReferenceOrigins::try_from_occurrences_with(occurrences, ctx.bounds(), ctx.builder())
            .map(|origins| Some(origins.with_locus(locus)))
            .map_err(|error| {
                preparation_stop(
                    fsl_semantics::model::observation::ObservationPreparationError::Origins(error),
                )
            })
    };
    let mut parameters = std::collections::BTreeMap::new();
    for (name, value) in arguments {
        if let Some(origin) =
            reference_origin(pre, value, ReferenceOriginLocus::Parameter(name.clone()))?
        {
            parameters.insert(name.clone(), origin);
        }
    }
    let result = result
        .map(|value| reference_origin(post, value, ReferenceOriginLocus::Result))
        .transpose()?
        .flatten()
        .unwrap_or_default();
    Ok(AdmittedValueOrigins { parameters, result })
}
