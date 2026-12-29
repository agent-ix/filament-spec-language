// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted object fields shared by value evaluation and protocol narrowing.

use filament_eval::{FamilyResult, StateModelUndefined};
use filament_exact::{FieldValue, ObjectReference, Stop, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{FieldRef, TypeEnvironment};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::OutOfRange;
use ix_trace_rs::implements;

use super::super::{causes::ObjectFieldIllTyped, slot_admission};
use super::{admitted_reference, invariant, render_identity, Halt};
use crate::context::EvalContext;

/// The outcome of admitting a single model attribute slot for evaluation.
pub enum AdmittedAttributeSlotError {
    /// A configured execution limit stopped slot admission.
    Stop(Stop),
    /// Admission returned a typed family refusal or undefined result.
    Family(FamilyResult),
    /// An admission invariant failed.
    Fault(InternalFault),
}

/// Admit one object attribute slot with the same checks used by state-clause
/// evaluation, returning the slot and whether its value has a valid range
/// witness.
pub fn admitted_attribute_slot<'o>(
    types: &TypeEnvironment,
    objects: &'o ObjectEnvironment,
    reference: &ObjectReference,
    field: &FieldRef,
    ctx: &EvalContext<'_>,
) -> Result<(&'o FieldValue, bool), AdmittedAttributeSlotError> {
    admitted_slot(types, objects, reference, field, ctx).map_err(|halt| match halt {
        Halt::Stop(stop) => AdmittedAttributeSlotError::Stop(stop),
        Halt::Family(family) => AdmittedAttributeSlotError::Family(family),
        Halt::Fault(fault) => AdmittedAttributeSlotError::Fault(fault),
        Halt::Located(_)
        | Halt::MalformedNumber { .. }
        | Halt::Unavailable { .. }
        | Halt::Diagnostic(_) => {
            AdmittedAttributeSlotError::Fault(InternalFault::new(
                "FR-106",
                "attribute-slot-admission-halt-is-covered",
            ))
        }
    })
}

#[implements("FR-106-AC-12")]
pub(super) fn admitted_slot<'o>(
    types: &TypeEnvironment,
    objects: &'o ObjectEnvironment,
    reference: &ObjectReference,
    field: &FieldRef,
    ctx: &EvalContext<'_>,
) -> Result<(&'o FieldValue, bool), Halt> {
    let refuse = || {
        Halt::Family(FamilyResult::Refused(Box::new(ObjectFieldIllTyped {
            field: field.name.clone(),
        })))
    };
    // An admitted reference whose object is absent has no value to read;
    // the population correspondence distinguishes absence from a bad layout.
    let admitted_reference = admitted_reference(objects, reference);
    let is_admitted = admitted_reference.is_some()
        || (objects.references().is_empty() && objects.objects().contains(reference));
    if !is_admitted {
        let binding = objects
            .population_completeness()
            .keys()
            .find(|identity| {
                objects
                    .population_node(identity)
                    .and_then(|node| objects.population_provenance(node))
                    .is_some_and(|population| {
                        population.member_types().iter().any(|(member, universe)| {
                            member == reference.object_type() && universe == reference.universe()
                        })
                    })
                    || objects
                        .population_binding(identity)
                        .is_some_and(|binding| binding.universe() == reference.universe())
            })
            .ok_or_else(|| invariant("attribute-slot-unresolved"))?;
        return Err(Halt::Family(FamilyResult::Undefined(Box::new(
            StateModelUndefined::AbsentKey {
                binding: binding.as_str().to_owned(),
                key: render_identity(reference.object().as_str().as_bytes()),
            },
        ))));
    };
    let admitted_reference = admitted_reference.unwrap_or(reference);
    let declared = types
        .attributes(reference.object_type().clone())
        .ok_or_else(refuse)?;
    let attribute = declared
        .iter()
        .find(|attribute| attribute.stands_for(field))
        .ok_or_else(|| invariant("attribute-slot-unresolved"))?;
    let slot = objects
        .attribute(types, admitted_reference, field)
        .ok_or_else(refuse)?;
    let witnesses: Vec<&OutOfRange> = objects.witnesses(types, reference, field).collect();
    match slot_admission::admits_slot(
        types,
        attribute.field(),
        slot,
        &witnesses,
        objects.holds_out_of_range(),
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(true) => Ok((slot, !witnesses.is_empty())),
        Ok(false) => Err(refuse()),
        Err(filament_semantic_value::declaration::EnvironmentError::Stopped(stop)) => {
            Err(Halt::Stop(stop))
        }
        Err(filament_semantic_value::declaration::EnvironmentError::Failure(failure)) => {
            Err(invariant(slot_admission::fault_identifier(&failure)))
        }
    }
}

/// Read a scalar only when the ordinary evaluator admits the required
/// field at this observation. Semantic failures stay in the full constraint.
#[implements("FR-206-AC-14", "FR-206-AC-15")]
pub(crate) fn required_scalar(
    types: &TypeEnvironment,
    objects: &ObjectEnvironment,
    reference: &ObjectReference,
    field: &FieldRef,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, Stop> {
    if objects.references_are_unresolved() && !objects.objects().contains(reference) {
        return Ok(None);
    }
    match admitted_slot(types, objects, reference, field, ctx) {
        Ok((
            FieldValue::Present(value @ (Value::Boolean(_) | Value::Integer(_) | Value::Enum(_))),
            false,
        )) => value.checked_copy(ctx.bounds(), ctx.builder()).map(Some),
        Err(Halt::Stop(stop)) => Err(stop),
        _ => Ok(None),
    }
}
