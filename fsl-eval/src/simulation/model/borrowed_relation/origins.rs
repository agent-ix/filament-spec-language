// SPDX-License-Identifier: AGPL-3.0-or-later
//! Origin custody is attached to the loan that issued a row, not its key.

use filament_exact::{ObjectReference, Value};
use filament_semantic_value::admission::PathStep;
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

/// The finite invocation ranks identify a reference selection only
/// when that reference occupies one unambiguous live population.
#[implements("FR-1070-AC-13", "FR-1097-AC-9")]
pub(super) fn value_origins(
    pre: &Observation,
    post: &Observation,
    arguments: &[(String, Value)],
    result: Option<&Value>,
) -> AdmittedValueOrigins {
    let reference_origin = |observation: &Observation, value: &Value, locus| {
        let (reference, depth) = optional_reference(value)?;
        let mut populations = observation.populations.keys().filter(|population| {
            observation
                .environment
                .population_members(population)
                .is_some_and(|members| members.contains(reference))
        });
        let selected = populations.next()?;
        if populations.next().is_some() {
            return None;
        }
        let population = observation.environment.population_node(selected)?.clone();
        Some(
            ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
                path: vec![PathStep::OptionValue; depth],
                population,
            }])
            .with_locus(locus),
        )
    };
    let parameters = arguments
        .iter()
        .filter_map(|(name, value)| {
            reference_origin(pre, value, ReferenceOriginLocus::Parameter(name.clone()))
                .map(|origin| (name.clone(), origin))
        })
        .collect();
    let result = result
        .and_then(|value| reference_origin(post, value, ReferenceOriginLocus::Result))
        .unwrap_or_default();
    AdmittedValueOrigins { parameters, result }
}
