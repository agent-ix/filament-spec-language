// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission for the owned parts of existing model copies; immutable Arc
//! subgraphs and structural NodeKey storage remain shared.

use std::mem::size_of;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, ObjectReference, Rational, UnitId, Value};
use fsl_semantics::model::state::{StateObject, StateObjects};
use ix_trace_rs::implements;

use super::{KeyPolicy, ModelKeyError};
use crate::simulation::ExpansionStop;

#[implements("FR-204-AC-45")]
fn admit(policy: Option<&dyn KeyPolicy>, bytes: usize) -> Result<(), ExpansionStop> {
    if let Some(policy) = policy {
        if bytes == usize::MAX {
            return Err(policy.fail(ModelKeyError::SizeOverflow));
        }
        policy.admit(bytes)?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
fn visit(policy: Option<&dyn KeyPolicy>, count: usize) -> Result<(), ExpansionStop> {
    if let Some(policy) = policy {
        policy.work(u64::try_from(count).map_err(|_| policy.fail(ModelKeyError::SizeOverflow))?)?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn text(
    value: &str,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    visit(policy, value.len())?;
    admit(policy, value.len())
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn declaration(
    value: &DeclarationKey,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    text(&value.package, policy)?;
    text(&value.node, policy)
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_transition_clone(
    value: &filament_semantic_value::model_transition::ModelTransition,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    visit(policy, 1)?;
    text(value.operation(), policy)?;
    if let Some(receiver) = value.receiver() {
        text(receiver, policy)?;
    }
    admit(policy, std::mem::size_of_val(value.arguments()))?;
    for argument in value.arguments() {
        visit(policy, 1)?;
        text(argument, policy)?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
fn map<K, V>(len: usize, policy: Option<&dyn KeyPolicy>) -> Result<(), ExpansionStop> {
    visit(policy, len)?;
    // The existing map owner accounts a complete branching node per entry.
    let bytes = super::super::retained::map::<K, V>(len)
        .checked_sub(size_of::<std::collections::BTreeMap<K, V>>())
        .unwrap_or(usize::MAX);
    admit(policy, bytes)
}

#[implements("FR-204-AC-45")]
fn integer(value: &Integer, policy: Option<&dyn KeyPolicy>) -> Result<(), ExpansionStop> {
    if let Some(policy) = policy {
        policy.integer(value)?;
    }
    let footprint = value.copy_footprint();
    visit(policy, footprint.limbs.saturating_add(1))?;
    admit(policy, footprint.bytes)
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_rational_clone(
    value: &Rational,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    integer(value.numerator(), policy)?;
    integer(value.denominator(), policy)
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_reference_clone(
    value: &ObjectReference,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    visit(policy, 1)?;
    // UniverseId owns one Box<NodeKey>; NodeKey::clone itself only shares Arc.
    admit(policy, size_of::<filament_exact::NodeKey>())?;
    text(value.object().as_str(), policy)?;
    let originals = value.object_type().owner_chain();
    admit(
        policy,
        originals
            .len()
            .checked_mul(size_of::<filament_exact::OriginalDeclarationKey>())
            .unwrap_or(usize::MAX),
    )?;
    for original in originals {
        visit(policy, 1)?;
        text(original.package(), policy)?;
        text(original.node(), policy)?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
fn unit(value: &UnitId, policy: Option<&dyn KeyPolicy>) -> Result<(), ExpansionStop> {
    match value {
        UnitId::Declared(_) => Ok(()), // NodeKey's immutable Arc is shared.
        UnitId::Compound(terms) => {
            admit(
                policy,
                terms
                    .len()
                    .checked_mul(size_of::<(filament_exact::NodeKey, Integer)>())
                    .unwrap_or(usize::MAX),
            )?;
            for (_, exponent) in terms.iter() {
                visit(policy, 1)?;
                integer(exponent, policy)?;
            }
            Ok(())
        }
    }
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_value_clone(
    value: &Value,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    visit(policy, 1)?;
    match value {
        Value::Integer(value) => integer(value, policy),
        Value::Rational(value) => admit_rational_clone(value, policy),
        Value::Decimal(value) => {
            integer(value.representation().coefficient(), policy)?;
            integer(value.normalized().coefficient(), policy)
        }
        Value::Quantity(value) => {
            admit_rational_clone(value.magnitude(), policy)?;
            unit(value.unit(), policy)
        }
        Value::Text(value) => {
            text(value.payload().as_str(), policy)?;
            text(value.retained(), policy)?;
            match value.payload().provenance() {
                filament_exact::TextProvenance::SourceLiteral(spelling) => text(spelling, policy),
                filament_exact::TextProvenance::Runtime => Ok(()),
            }
        }
        Value::String(value) => text(value, policy),
        Value::Bytes(value) => {
            visit(policy, value.len())?;
            admit(policy, value.len())
        }
        Value::JsonObject(value) => text(value.canonical_text(), policy),
        Value::ClockReference(value) => {
            admit(policy, size_of::<filament_exact::NodeKey>())?;
            text(value.text(), policy)
        }
        Value::Enum(value) => text(value.variant().case(), policy),
        Value::Reference(value) => admit_reference_clone(value, policy),
        Value::UnavailableSequenceOccurrence
        | Value::Population(_)
        | Value::Boolean(_)
        | Value::Float(_)
        | Value::Uuid(_)
        | Value::Timestamp(_)
        | Value::Option(_)
        | Value::Composite(_)
        | Value::Union(_)
        | Value::Collection(_)
        | Value::Map(_) => Ok(()),
    }
}

#[implements("FR-204-AC-45")]
fn effect(
    value: &super::super::StepEffect,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    admit(
        policy,
        value
            .created
            .len()
            .checked_add(value.deleted.len())
            .and_then(|count| count.checked_mul(size_of::<ObjectReference>()))
            .unwrap_or(usize::MAX),
    )?;
    for reference in value.created.iter().chain(&value.deleted) {
        admit_reference_clone(reference, policy)?;
    }
    admit(
        policy,
        value
            .changed
            .len()
            .checked_mul(size_of::<super::super::FieldChange>())
            .unwrap_or(usize::MAX),
    )?;
    for field in &value.changed {
        visit(policy, 1)?;
        admit_reference_clone(&field.object, policy)?;
        text(&field.field, policy)?;
        if let Some(value) = &field.pre {
            text(value, policy)?;
        }
        if let Some(value) = &field.post {
            text(value, policy)?;
        }
    }
    if let Some(value) = &value.result {
        text(value, policy)?;
    }
    admit(
        policy,
        value
            .written
            .len()
            .checked_mul(size_of::<super::super::WrittenSlots>())
            .unwrap_or(usize::MAX),
    )?;
    for written in &value.written {
        visit(policy, 1)?;
        text(&written.field, policy)?;
        admit(
            policy,
            written
                .provenance
                .len()
                .checked_mul(size_of::<crate::value::Provenance>())
                .unwrap_or(usize::MAX),
        )?;
        for origin in &written.provenance {
            visit(policy, 1)?;
            match origin {
                crate::value::Provenance::Carried { field, .. } => text(field, policy)?,
                crate::value::Provenance::Fresh(clocks) => {
                    admit(
                        policy,
                        clocks
                            .len()
                            .checked_mul(size_of::<(fsl_semantics::source::ClockId, Rational)>())
                            .unwrap_or(usize::MAX),
                    )?;
                    for (_, value) in clocks {
                        visit(policy, 1)?;
                        admit_rational_clone(value, policy)?;
                    }
                }
            }
        }
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_state_clone(
    value: &super::super::ModelSimState,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    if policy.is_none() {
        return Ok(());
    }
    let model = value.state();
    map::<DeclarationKey, Arc<StateObjects>>(model.populations.len(), policy)?;
    for population in model.populations.keys() {
        declaration(population, policy)?;
    }
    admit(policy, std::mem::size_of_val(model.extents.as_slice()))?;
    for extent in &model.extents {
        visit(policy, 1)?;
        declaration(&extent.relationship, policy)?;
        admit(policy, std::mem::size_of_val(extent.instances.as_slice()))?;
        for instance in &extent.instances {
            admit_reference_clone(&instance.source, policy)?;
            admit_reference_clone(&instance.target, policy)?;
        }
    }
    if let Some(anchor) = value.anchor() {
        text(&anchor.name, policy)?;
    }
    if let Some(value) = value.reached_by() {
        effect(value, policy)?;
    }
    Ok(())
}

/// Admission precedes ModelState::object_mut's population and object COW.
#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_object_mut(
    state: &super::super::ModelSimState,
    population: &DeclarationKey,
    key: &str,
    field: &DeclarationKey,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    let Some(policy) = policy else {
        return Ok(());
    };
    visit(Some(policy), 1)?;
    state.admit_mutation_memo(policy)?;
    let Some(objects) = state.state().populations.get(population) else {
        return Ok(());
    };
    let Some(object) = objects.get(key) else {
        return Ok(());
    };
    if Arc::strong_count(objects) > 1 {
        admit(
            Some(policy),
            super::super::retained::arc_allocation(objects.as_ref()),
        )?;
        map::<Arc<str>, Arc<StateObject>>(objects.len(), Some(policy))?;
    }
    // A previously absent count entry may grow the BTreeMap even when unique.
    // Use the same existing map-node bound as the copied map owner.
    visit(Some(policy), object.fields.len().saturating_add(1))?;
    if !object.fields.contains_key(field) {
        map::<DeclarationKey, Value>(1, Some(policy))?;
    }
    // A copied population adds one reference to each object before mutation.
    if Arc::strong_count(objects) > 1 || Arc::strong_count(object) > 1 {
        admit(
            Some(policy),
            super::super::retained::arc_allocation(object.as_ref()),
        )?;
        declaration(&object.type_identity, Some(policy))?;
        map::<DeclarationKey, Value>(object.fields.len(), Some(policy))?;
        for (field, value) in &object.fields {
            declaration(field, Some(policy))?;
            admit_value_clone(value, Some(policy))?;
        }
    }
    Ok(())
}
