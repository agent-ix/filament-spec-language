// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission for the owned parts of existing model copies; immutable Arc
//! subgraphs and structural NodeKey storage remain shared.

use std::mem::size_of;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, ObjectReference, Rational, UnitId, Value, ValueType};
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

// The reference copy owns text and limb bytes, and stores an eight-byte
// reference for shared backing. The original declaration and unit-term
// records each hold two such references. Native layouts are permission
// metadata only.
const REFERENCE_HANDLE: u64 = 8;
const REFERENCE_PAIR: u64 = 2 * REFERENCE_HANDLE;

fn admit_copy(
    policy: Option<&dyn KeyPolicy>,
    native: usize,
    reference: u64,
) -> Result<(), ExpansionStop> {
    if let Some(policy) = policy {
        if native == usize::MAX {
            return Err(policy.fail(ModelKeyError::SizeOverflow));
        }
        policy.admit_copy(native, reference)?;
    }
    Ok(())
}

fn admit_copy_records<T>(
    policy: Option<&dyn KeyPolicy>,
    count: usize,
    reference_slot: u64,
) -> Result<(), ExpansionStop> {
    if let Some(policy) = policy {
        let native = count
            .checked_mul(size_of::<T>())
            .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
        let reference = u64::try_from(count)
            .ok()
            .and_then(|count| count.checked_mul(reference_slot))
            .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
        admit_copy(Some(policy), native, reference)?;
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
    admit_copy_records::<u8>(policy, value.len(), 1)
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
    admit_copy_records::<u32>(policy, footprint.limbs, 4)
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_rational_clone(
    value: &Rational,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    integer(rational_numerator(value), policy)?;
    integer(rational_denominator(value), policy)
}

fn reference_text(value: &ObjectReference) -> &str {
    value.object().as_str()
}
fn reference_effective(value: &ObjectReference) -> &filament_exact::EffectiveId {
    value.object_type()
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_reference_clone(
    value: &ObjectReference,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    admit_reference_components_clone(reference_effective(value), reference_text(value), policy)
}

#[implements("FR-204-AC-45", "FR-895-AC-57")]
pub(in crate::simulation::model) fn admit_reference_components_clone(
    effective: &filament_exact::EffectiveId,
    object: &str,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    visit(policy, 1)?;
    // UniverseId owns one Box<NodeKey>; NodeKey::clone itself only shares Arc.
    admit_copy_records::<filament_exact::NodeKey>(policy, 1, REFERENCE_HANDLE)?;
    text(object, policy)?;
    effective_chain(effective, policy)
}

fn effective_chain(
    effective: &filament_exact::EffectiveId,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    let originals = effective.owner_chain();
    admit_copy_records::<filament_exact::OriginalDeclarationKey>(
        policy,
        originals.len(),
        REFERENCE_PAIR,
    )?;
    for original in originals {
        visit(policy, 1)?;
        text(original.package(), policy)?;
        text(original.node(), policy)?;
    }
    Ok(())
}

enum ShallowUnit<'a> {
    Declared,
    Compound(&'a [(filament_exact::NodeKey, Integer)]),
}
fn shallow_unit(value: &UnitId) -> ShallowUnit<'_> {
    match value {
        UnitId::Declared(_) => ShallowUnit::Declared,
        UnitId::Compound(terms) => ShallowUnit::Compound(terms),
    }
}
fn rational_numerator(value: &Rational) -> &Integer {
    value.numerator()
}
fn rational_denominator(value: &Rational) -> &Integer {
    value.denominator()
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_unit_clone(
    value: &UnitId,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    match shallow_unit(value) {
        ShallowUnit::Declared => Ok(()), // NodeKey's immutable Arc is shared.
        ShallowUnit::Compound(terms) => {
            admit_copy_records::<(filament_exact::NodeKey, Integer)>(
                policy,
                terms.len(),
                REFERENCE_PAIR,
            )?;
            for (_, exponent) in terms.iter() {
                visit(policy, 1)?;
                integer(exponent, policy)?;
            }
            Ok(())
        }
    }
}

// One shallow Value branch selection for copy and transfer tariffs. Shared
// payloads are classified by representation, never by reference count/depth.
enum ShallowValue<'a> {
    Integer(&'a Integer),
    Rational(&'a Rational),
    Decimal(&'a filament_exact::Decimal),
    Quantity(&'a filament_exact::Quantity),
    Text(&'a filament_exact::Text),
    String(&'a String),
    Bytes(&'a Vec<u8>),
    Json(&'a filament_exact::JsonObject),
    Clock(&'a filament_exact::ClockPlaceReference),
    Enum(&'a filament_exact::EnumMember),
    Reference(&'a ObjectReference),
    Shared,
    Inline,
}
fn shallow_value(value: &Value) -> ShallowValue<'_> {
    match value {
        Value::Integer(value) => ShallowValue::Integer(value),
        Value::Rational(value) => ShallowValue::Rational(value),
        Value::Decimal(value) => ShallowValue::Decimal(value),
        Value::Quantity(value) => ShallowValue::Quantity(value),
        Value::Text(value) => ShallowValue::Text(value),
        Value::String(value) => ShallowValue::String(value),
        Value::Bytes(value) => ShallowValue::Bytes(value),
        Value::JsonObject(value) => ShallowValue::Json(value),
        Value::ClockReference(value) => ShallowValue::Clock(value),
        Value::Enum(value) => ShallowValue::Enum(value),
        Value::Reference(value) => ShallowValue::Reference(value),
        Value::Population(_)
        | Value::Option(_)
        | Value::Composite(_)
        | Value::Union(_)
        | Value::Collection(_)
        | Value::Map(_) => ShallowValue::Shared,
        Value::UnavailableSequenceOccurrence
        | Value::Boolean(_)
        | Value::Float(_)
        | Value::Uuid(_)
        | Value::Timestamp(_) => ShallowValue::Inline,
    }
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_value_clone(
    value: &Value,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    visit(policy, 1)?;
    match shallow_value(value) {
        ShallowValue::Integer(value) => integer(value, policy),
        ShallowValue::Rational(value) => admit_rational_clone(value, policy),
        ShallowValue::Decimal(value) => {
            integer(value.representation().coefficient(), policy)?;
            integer(value.normalized().coefficient(), policy)
        }
        ShallowValue::Quantity(value) => {
            admit_rational_clone(value.magnitude(), policy)?;
            admit_unit_clone(value.unit(), policy)
        }
        ShallowValue::Text(value) => {
            text(value.payload().as_str(), policy)?;
            text(value.retained(), policy)?;
            match value.payload().provenance() {
                filament_exact::TextProvenance::SourceLiteral(spelling) => text(spelling, policy),
                filament_exact::TextProvenance::Runtime => Ok(()),
            }
        }
        ShallowValue::String(value) => text(value, policy),
        ShallowValue::Bytes(value) => {
            visit(policy, value.len())?;
            admit_copy_records::<u8>(policy, value.len(), 1)
        }
        ShallowValue::Json(value) => text(value.canonical_text(), policy),
        ShallowValue::Clock(value) => {
            admit_copy_records::<filament_exact::NodeKey>(policy, 1, REFERENCE_HANDLE)?;
            text(value.text(), policy)
        }
        ShallowValue::Enum(value) => text(value.variant().case(), policy),
        ShallowValue::Reference(value) => admit_reference_clone(value, policy),
        ShallowValue::Shared | ShallowValue::Inline => Ok(()),
    }
}

/// Admit a shallow native descriptor copy using its canonical owned fields.
/// Arc-backed child descriptors retain their original shared backing.
#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_type_clone(
    value: &ValueType,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    visit(policy, 1)?;
    match value {
        ValueType::Int(interval) => {
            integer(interval.lower(), policy)?;
            integer(interval.upper(), policy)?;
        }
        ValueType::Rational(domain) => {
            for interval in [domain.numerator(), domain.denominator()] {
                integer(interval.lower(), policy)?;
                integer(interval.upper(), policy)?;
            }
        }
        ValueType::Decimal(declared) => {
            integer(declared.lower(), policy)?;
            integer(declared.upper(), policy)?;
        }
        ValueType::Quantity(value) => admit_unit_clone(value, policy)?,
        ValueType::Reference(effective) => effective_chain(effective, policy)?,
        ValueType::Enum(shape) => {
            for variant in shape.variants() {
                visit(policy, 1)?;
                admit_copy_records::<filament_exact::VariantId>(policy, 1, REFERENCE_PAIR)?;
                text(variant.case(), policy)?;
            }
        }
        ValueType::Boolean
        | ValueType::Integer
        | ValueType::Float(_)
        | ValueType::CarriedQuantity(_)
        | ValueType::BoundedQuantity(_)
        | ValueType::Text(_)
        | ValueType::String
        | ValueType::Bytes
        | ValueType::JsonObject
        | ValueType::ClockReference
        | ValueType::Uuid
        | ValueType::Timestamp
        | ValueType::Option(_)
        | ValueType::Composite(_)
        | ValueType::Collection(_)
        | ValueType::Map(_)
        | ValueType::Population(_) => {}
    }
    Ok(())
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
            .saturating_mul(size_of::<super::super::FieldChange>()),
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
            .saturating_mul(size_of::<super::super::WrittenSlots>()),
    )?;
    for written in &value.written {
        visit(policy, 1)?;
        text(&written.field, policy)?;
        admit(
            policy,
            written
                .provenance
                .len()
                .saturating_mul(size_of::<crate::value::Provenance>()),
        )?;
        for origin in &written.provenance {
            visit(policy, 1)?;
            match origin {
                crate::value::Provenance::Carried { field, .. } => text(field, policy)?,
                crate::value::Provenance::Fresh(clocks) => {
                    admit(
                        policy,
                        clocks.len().saturating_mul(size_of::<(
                            filament_checked::model::timed::ClockId,
                            Rational,
                        )>()),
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

struct StateFields<'a> {
    populations: &'a std::collections::BTreeMap<DeclarationKey, Arc<StateObjects>>,
    extents:
        &'a Vec<filament_semantic_value::relationship_extent::RelationshipExtent<DeclarationKey>>,
}
fn state_fields(value: &fsl_semantics::model::state::ModelState) -> StateFields<'_> {
    StateFields {
        populations: &value.populations,
        extents: &value.extents,
    }
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_state_clone(
    value: &super::super::ModelSimState,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionStop> {
    if policy.is_none() {
        return Ok(());
    }
    let model = state_fields(value.state());
    map::<DeclarationKey, Arc<StateObjects>>(model.populations.len(), policy)?;
    for population in model.populations.keys() {
        declaration(population, policy)?;
    }
    admit(policy, std::mem::size_of_val(model.extents.as_slice()))?;
    for extent in model.extents {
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

use super::OwnershipScope;

#[implements("FR-895-AC-55")]
pub(crate) fn own_value(value: &Value, scope: &OwnershipScope<'_>) -> Result<(), ModelKeyError> {
    scope.visit()?;
    match shallow_value(value) {
        ShallowValue::Integer(value) => scope.integer(value),
        ShallowValue::Rational(value) => own_rational(value, scope),
        ShallowValue::Decimal(value) => {
            scope.visit()?;
            scope.integer(value.representation().coefficient())?;
            scope.integer(value.normalized().coefficient())
        }
        ShallowValue::Quantity(value) => {
            scope.visit()?;
            own_rational(value.magnitude(), scope)?;
            own_unit(value.unit(), scope)
        }
        ShallowValue::Text(value) => {
            scope.visit()?;
            scope.text(|| value.payload().as_str())?;
            scope.visit()?;
            match value.payload().provenance() {
                filament_exact::TextProvenance::SourceLiteral(spelling) => {
                    scope.text(|| spelling)?
                }
                filament_exact::TextProvenance::Runtime => {}
            }
            scope.optional_text(|| value.retained_storage())
        }
        ShallowValue::String(value) => scope.text(|| value),
        ShallowValue::Bytes(value) => scope.bytes(value),
        ShallowValue::Json(value) => scope.text(|| value.canonical_text()),
        ShallowValue::Clock(value) => {
            scope.visit()?;
            // The existing ClockPlaceReference owns its universe Box and
            // one structural NodeKey handle. Never inspect descendants.
            scope.boxed()?;
            scope.shared()?;
            scope.text(|| value.text())
        }
        ShallowValue::Enum(value) => {
            scope.visit()?;
            scope.shared()?;
            scope.text(|| value.variant().case())
        }
        ShallowValue::Reference(value) => own_reference(value, scope),
        ShallowValue::Shared => scope.shared(),
        ShallowValue::Inline => Ok(()),
    }
}

#[implements("FR-895-AC-55")]
pub(crate) fn own_rational(
    value: &Rational,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.integer(rational_numerator(value))?;
    scope.integer(rational_denominator(value))
}

#[implements("FR-895-AC-55")]
pub(crate) fn own_unit(value: &UnitId, scope: &OwnershipScope<'_>) -> Result<(), ModelKeyError> {
    scope.visit()?;
    match shallow_unit(value) {
        ShallowUnit::Declared => scope.shared(),
        ShallowUnit::Compound(terms) => scope.vector(terms, |(node, exponent)| {
            // The term key is one shared structural handle; its payload is
            // not a second unit declaration owned by this retained term.
            let _ = node;
            scope.shared()?;
            scope.integer(exponent)
        }),
    }
}

#[implements("FR-895-AC-55")]
pub(crate) fn own_effective(
    value: &filament_exact::EffectiveId,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.owned(1)?; // owned chain container
    let mut chain = value.owner_chain().iter();
    loop {
        scope.visit()?;
        let Some(original) = chain.next() else {
            break;
        };
        scope.owned(1)?;
        scope.text(|| original.package())?;
        scope.text(|| original.node())?;
    }
    Ok(())
}

#[implements("FR-895-AC-55")]
pub(crate) fn own_reference(
    value: &ObjectReference,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.boxed()?; // UniverseId's owned Box<NodeKey>
    scope.shared()?; // structural root handle, descendants are shared
    own_effective(reference_effective(value), scope)?;
    scope.text(|| reference_text(value))
}

#[implements("FR-895-AC-54")]
pub(crate) fn own_declaration(
    value: &DeclarationKey,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.text(|| &value.package)?;
    scope.text(|| &value.node)
}

#[implements("FR-895-AC-54")]
pub(crate) fn own_transition(
    value: &filament_semantic_value::model_transition::ModelTransition,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.text(|| value.operation())?;
    scope.optional_text(|| value.receiver())?;
    scope.visit()?;
    scope.owned(1)?; // argument container, getter borrows only after the visit
    let mut arguments = value.arguments().iter();
    loop {
        scope.visit()?;
        let Some(argument) = arguments.next() else {
            break;
        };
        scope.owned(1)?;
        scope.text(|| argument)?;
    }
    Ok(())
}

#[implements("FR-895-AC-54")]
pub(crate) fn own_effect(
    value: &super::super::StepEffect,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.vector(&value.created, |value| own_reference(value, scope))?;
    scope.vector(&value.deleted, |value| own_reference(value, scope))?;
    scope.vector(&value.changed, |field| {
        scope.visit()?;
        own_reference(&field.object, scope)?;
        scope.text(|| &field.field)?;
        scope.optional_text(|| field.pre.as_deref())?;
        scope.optional_text(|| field.post.as_deref())
    })?;
    scope.optional_text(|| value.result.as_deref())?;
    scope.vector(&value.written, |written| {
        scope.visit()?;
        scope.text(|| &written.field)?;
        scope.vector(&written.provenance, |origin| {
            scope.visit()?;
            match origin {
                crate::value::Provenance::Carried { field, .. } => scope.text(|| field),
                crate::value::Provenance::Fresh(clocks) => {
                    scope.vector(clocks, |(_, value)| own_rational(value, scope))
                }
            }
        })
    })
}

#[implements("FR-895-AC-54", "FR-895-AC-55")]
pub(crate) fn own_model_state(
    value: &fsl_semantics::model::state::ModelState,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    let fields = state_fields(value);
    scope.map(fields.populations, |key, _objects| {
        own_declaration(key, scope)?;
        scope.shared()
    })?;
    scope.vector(fields.extents, |extent| {
        scope.visit()?;
        own_declaration(&extent.relationship, scope)?;
        scope.vector(&extent.instances, |instance| {
            scope.visit()?;
            own_reference(&instance.source, scope)?;
            own_reference(&instance.target, scope)
        })
    })
}

#[implements("FR-895-AC-54")]
pub(crate) fn own_semantic_incomplete(
    value: &crate::semantic_incomplete::SemanticIncomplete,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.text(|| &value.code)?;
    scope.text(|| &value.cause)?;
    if let fsl_foundation::semantic_incomplete::IncompleteFields::Projected(Some(fields)) =
        &value.fields
    {
        for (key, field) in fields.iter() {
            scope.text(|| key)?;
            scope.text(|| field)?;
        }
    }
    Ok(())
}

#[implements("FR-895-AC-55")]
fn own_integer_interval(
    value: &filament_exact::IntegerInterval,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.integer(value.lower())?;
    scope.integer(value.upper())
}
#[implements("FR-895-AC-55")]
fn own_decimal_type(
    value: &filament_exact::DecimalType,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    scope.integer(value.lower())?;
    scope.integer(value.upper())
}
#[implements("FR-895-AC-55")]
fn own_rational_domain(
    value: &filament_exact::RationalDomain,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    scope.visit()?;
    own_integer_interval(value.numerator(), scope)?;
    own_integer_interval(value.denominator(), scope)
}
#[implements("FR-895-AC-55")]
fn own_refusal(
    value: &filament_exact::Refusal,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    use filament_exact::{InexactTarget, Refusal};
    scope.visit()?;
    match value {
        Refusal::InexactDecimal { target } | Refusal::InexactConversion { target } => {
            scope.visit()?;
            scope.boxed()?;
            match target {
                InexactTarget::Decimal(target) => own_decimal_type(target, scope),
                InexactTarget::Integer(target) => own_integer_interval(target, scope),
            }
        }
        Refusal::DecimalOutOfDomain { target } => {
            scope.boxed()?;
            own_decimal_type(target, scope)
        }
        Refusal::DivisionOutOfDomain { domain, .. } | Refusal::ModuloOutOfDomain { domain } => {
            scope.boxed()?;
            own_integer_interval(domain, scope)
        }
        Refusal::IntegerOutOfDomain { target } => {
            scope.boxed()?;
            own_integer_interval(target, scope)
        }
        Refusal::RationalOutOfDomain { target } | Refusal::IeeeRationalOutOfDomain { target } => {
            scope.boxed()?;
            own_rational_domain(target, scope)
        }
        Refusal::BoundedQuantityOutOfDomain { target } => {
            scope.boxed()?;
            scope.visit()?;
            own_unit(target.unit(), scope)?;
            own_rational(target.min(), scope)?;
            own_rational(target.max(), scope)
        }
        Refusal::ForeignReference { .. } => {
            // Each UniverseId owns a Box<NodeKey>, whose descendants are shared.
            scope.boxed()?;
            scope.shared()?;
            scope.boxed()?;
            scope.shared()
        }
        Refusal::TextLengthOutOfDomain { .. }
        | Refusal::IeeeNotExact { .. }
        | Refusal::IeeeNanPayloadNotRepresentable { .. }
        | Refusal::CardinalityOutOfBound { .. }
        | Refusal::CheckedInvariant { .. } => Ok(()),
    }
}

#[implements("FR-895-AC-54", "FR-895-AC-55")]
pub(crate) fn own_clause_outcome(
    value: &super::super::ClauseOutcome,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    use super::super::ClauseOutcome;
    use filament_semantic_value::location::ExpressionOwner;
    scope.visit()?;
    match value {
        ClauseOutcome::Allocation { location, .. } => {
            if let Some(location) = location {
                scope.visit()?;
                scope.visit()?;
                match &location.origin {
                    ExpressionOwner::Body { function, .. }
                    | ExpressionOwner::Measure { function, .. } => scope.text(|| function)?,
                    ExpressionOwner::TypeDeclaration { name } => scope.text(|| name)?,
                    ExpressionOwner::StateClause { clause, .. } => scope.text(|| clause)?,
                    ExpressionOwner::ModelOperationClause { operation, .. } => {
                        scope.text(|| operation)?
                    }
                    ExpressionOwner::Expression | ExpressionOwner::ProtocolAttempt { .. } => {}
                }
                scope.visit()?;
                if location.depth() != 0 {
                    scope.shared()?;
                }
            }
            Ok(())
        }
        ClauseOutcome::KernelRefused(value) => own_refusal(value, scope),
        ClauseOutcome::FamilyIncomplete(value) => own_semantic_incomplete(value, scope),
        ClauseOutcome::Incomplete(value) => {
            scope.visit()?;
            scope.integer(&value.next_charge)
        }
        ClauseOutcome::KernelUndefined(_)
        | ClauseOutcome::FamilyUndefined(_)
        | ClauseOutcome::FamilyRefused(_)
        | ClauseOutcome::NotBoolean
        | ClauseOutcome::Stopped(_) => Ok(()),
    }
}

#[cfg(test)]
mod ownership_tests {
    use super::super::ModelKeyBudget;
    use super::*;
    use filament_exact::{Cancel, IntegerDecimalBudget, Reservation, ReservationDenied, ValueType};
    use ix_trace_rs::trace;

    struct Budget {
        work: u64,
        storage: u128,
        work_limit: u64,
        storage_limit: u128,
        stopped: bool,
    }
    impl Budget {
        fn funded() -> Self {
            Self {
                work: 0,
                storage: 0,
                work_limit: 1_000_000,
                storage_limit: 1_000_000,
                stopped: false,
            }
        }
    }
    impl Reservation for Budget {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.owned_storage(bytes as u128)
                .map_err(|_| ReservationDenied)
        }
    }
    impl IntegerDecimalBudget for Budget {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            if self.stopped {
                return Err(ReservationDenied);
            }
            match self.work.checked_add(units) {
                Some(next) if next <= self.work_limit => {
                    self.work = next;
                    Ok(())
                }
                _ => {
                    self.stopped = true;
                    Err(ReservationDenied)
                }
            }
        }
    }
    impl super::super::ModelKeyBudget for Budget {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            self.work(1)
        }
        fn owned_storage(&mut self, units: u128) -> Result<(), ModelKeyError> {
            if self.stopped {
                return Err(ModelKeyError::Denied);
            }
            match self.storage.checked_add(units) {
                Some(next) if next <= self.storage_limit => {
                    self.storage = next;
                    Ok(())
                }
                _ => {
                    self.stopped = true;
                    Err(ModelKeyError::Denied)
                }
            }
        }
    }
    fn measure(value: &Value) -> (u64, u128) {
        let mut budget = Budget::funded();
        own_value(value, &OwnershipScope::new(&mut budget, &Cancel::new()))
            .expect("owned leaf fits");
        (budget.work, budget.storage)
    }

    #[trace("FR-895-AC-55")]
    #[test]
    fn ownership_shared_payload_size_stops_at_authentic_handle() {
        let short =
            filament_exact::OptionValue::present(ValueType::String, Value::String("x".into()))
                .expect("String payload is admitted");
        let long = filament_exact::OptionValue::present(
            ValueType::String,
            Value::String("x".repeat(20_000)),
        )
        .expect("String payload is admitted");
        assert_eq!(measure(&short), measure(&long));
        assert_eq!(measure(&short).1, 1, "one retained shared handle");
        assert_eq!(
            measure(&Value::String("x".into())).1,
            2,
            "one owned buffer plus byte"
        );
        assert_eq!(measure(&Value::String("xxx".into())).1, 4);
    }

    #[trace("FR-895-AC-55")]
    #[test]
    fn ownership_scalar_magnitude_uses_borrowed_bits_and_owned_buffers() {
        assert_eq!(measure(&Value::Integer(Integer::zero())).1, 2);
        assert_eq!(measure(&Value::Integer(Integer::from(255u64))).1, 2);
        assert_eq!(measure(&Value::Integer(Integer::from(256u64))).1, 3);
        assert_eq!(measure(&Value::Bytes(Vec::new())).1, 1);
        assert_eq!(measure(&Value::Bytes(vec![0, 255, 128])).1, 4);
    }

    #[trace("FR-895-AC-57")]
    #[test]
    fn ownership_exact_leaf_allowance_and_first_denial_stop() {
        let value = Value::String("abc".into());
        let (work, storage) = measure(&value);
        let cancel = Cancel::new();
        let mut exact = Budget {
            work_limit: work,
            storage_limit: storage,
            ..Budget::funded()
        };
        own_value(&value, &OwnershipScope::new(&mut exact, &cancel))
            .expect("exact owner tariff fits");
        assert_eq!((exact.work, exact.storage), (work, storage));
        let mut short = Budget {
            storage_limit: storage - 1,
            ..Budget::funded()
        };
        assert_eq!(
            own_value(&value, &OwnershipScope::new(&mut short, &cancel)),
            Err(ModelKeyError::Denied)
        );
        let before = (short.work, short.storage);
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert_eq!(
            own_value(&value, &OwnershipScope::new(&mut short, &cancel)),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(
            (short.work, short.storage),
            before,
            "latched owner refusal precedes later cancellation"
        );
    }
}
