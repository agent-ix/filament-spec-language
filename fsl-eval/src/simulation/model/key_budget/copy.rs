// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission for the owned parts of existing model copies; immutable Arc
//! subgraphs and structural NodeKey storage remain shared.

use std::mem::size_of;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    Bounds, Integer, ObjectReference, Rational, Stop, StorageBudget, UnitId, Value,
};
use fsl_semantics::model::state::{StateObject, StateObjects};
use ix_trace_rs::implements;

use super::{KeyPolicy, ModelKeyError};
use crate::simulation::ExpansionFailure;

#[implements("FR-204-AC-45")]
fn admit(policy: Option<&dyn KeyPolicy>, bytes: usize) -> Result<(), ExpansionFailure> {
    if let Some(policy) = policy {
        if bytes == usize::MAX {
            return Err(policy.fail(ModelKeyError::SizeOverflow));
        }
        policy.admit(bytes)?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
fn visit(policy: Option<&dyn KeyPolicy>) -> Result<(), ExpansionFailure> {
    if let Some(policy) = policy {
        policy.poll()?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn text(
    value: &str,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionFailure> {
    visit(policy)?;
    admit(policy, value.len())
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn declaration(
    value: &DeclarationKey,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionFailure> {
    text(&value.package, policy)?;
    text(&value.node, policy)
}

/// Admit the owned object text a reference copy allocates; its universe and
/// type identity stay shared.
#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn reference(
    value: &ObjectReference,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionFailure> {
    text(reference_text(value), policy)
}

/// Run `copy` under the policy's bounds and storage, or, with no policy, under
/// ordinary bounds: the value already exists, so its copy is bounded by its
/// own size.
fn bounded<T>(
    policy: Option<&dyn KeyPolicy>,
    copy: impl FnOnce(&Bounds, &StorageBudget) -> Result<T, Stop>,
) -> Result<T, ExpansionFailure> {
    match policy {
        Some(policy) => copy(policy.bounds(), policy.storage())
            .map_err(|stop| policy.fail(ModelKeyError::Stopped(stop))),
        None => {
            let ordinary = super::OrdinaryBounds::new();
            copy(ordinary.bounds(), ordinary.storage()).map_err(ExpansionFailure::from_stop)
        }
    }
}

/// A copy of `value` reserved under the policy.
#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn value(
    value: &Value,
    policy: Option<&dyn KeyPolicy>,
) -> Result<Value, ExpansionFailure> {
    bounded(policy, |bounds, storage| {
        value.checked_copy(bounds, storage)
    })
}

/// A copy of `value` reserved under the policy.
#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn rational(
    value: &Rational,
    policy: Option<&dyn KeyPolicy>,
) -> Result<Rational, ExpansionFailure> {
    bounded(policy, |bounds, storage| {
        value.checked_copy(bounds, storage)
    })
}

#[implements("FR-204-AC-45")]
pub(in crate::simulation::model) fn admit_transition_clone(
    value: &filament_semantic_value::model_transition::ModelTransition,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionFailure> {
    visit(policy)?;
    text(value.operation(), policy)?;
    if let Some(receiver) = value.receiver() {
        text(receiver, policy)?;
    }
    admit(policy, std::mem::size_of_val(value.arguments()))?;
    for argument in value.arguments() {
        visit(policy)?;
        text(argument, policy)?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
fn map<K, V>(len: usize, policy: Option<&dyn KeyPolicy>) -> Result<(), ExpansionFailure> {
    visit(policy)?;
    // The existing map owner accounts a complete branching node per entry.
    let bytes = super::super::retained::map::<K, V>(len)
        .checked_sub(size_of::<std::collections::BTreeMap<K, V>>())
        .unwrap_or(usize::MAX);
    admit(policy, bytes)
}

fn reference_text(value: &ObjectReference) -> &str {
    value.object().as_str()
}
fn reference_effective(value: &ObjectReference) -> &filament_exact::EffectiveId {
    value.object_type()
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

enum ShallowValue<'a> {
    Integer(&'a Integer),
    Rational(&'a Rational),
    Decimal(&'a filament_exact::Decimal),
    Quantity(&'a filament_exact::Quantity),
    Text(&'a filament_exact::Text),
    String(&'a str),
    Bytes(&'a [u8]),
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
        Value::String(value) => ShallowValue::String(value.as_str()),
        Value::Bytes(value) => ShallowValue::Bytes(value.as_slice()),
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
fn effect(
    value: &super::super::StepEffect,
    policy: Option<&dyn KeyPolicy>,
) -> Result<(), ExpansionFailure> {
    admit(
        policy,
        value
            .created
            .len()
            .checked_add(value.deleted.len())
            .and_then(|count| count.checked_mul(size_of::<ObjectReference>()))
            .unwrap_or(usize::MAX),
    )?;
    admit(
        policy,
        value
            .changed
            .len()
            .saturating_mul(size_of::<super::super::FieldChange>()),
    )?;
    for field in &value.changed {
        visit(policy)?;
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
        visit(policy)?;
        text(&written.field, policy)?;
        admit(
            policy,
            written
                .provenance
                .len()
                .saturating_mul(size_of::<crate::value::Provenance>()),
        )?;
        for origin in &written.provenance {
            visit(policy)?;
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
) -> Result<(), ExpansionFailure> {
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
        visit(policy)?;
        declaration(&extent.relationship, policy)?;
        admit(policy, std::mem::size_of_val(extent.instances.as_slice()))?;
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
) -> Result<(), ExpansionFailure> {
    let Some(policy) = policy else {
        return Ok(());
    };
    visit(Some(policy))?;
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
    visit(Some(policy))?;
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
        for field in object.fields.keys() {
            declaration(field, Some(policy))?;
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

/// A kernel stop owns only the refusal a semantic stop carries; every other
/// stop is plain data.
#[implements("FR-895-AC-55")]
pub(crate) fn own_stop(
    value: &filament_exact::Stop,
    scope: &OwnershipScope<'_>,
) -> Result<(), ModelKeyError> {
    use filament_exact::{SemanticStop, Stop};
    scope.visit()?;
    match value {
        Stop::Semantic(SemanticStop::Refused(refusal)) => own_refusal(refusal, scope),
        Stop::Semantic(_)
        | Stop::ValueLimit { .. }
        | Stop::Cancelled { .. }
        | Stop::Physical(_) => Ok(()),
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
        ClauseOutcome::KernelStopped(value) => own_stop(value, scope),
        ClauseOutcome::KernelUndefined(_)
        | ClauseOutcome::FamilyUndefined(_)
        | ClauseOutcome::FamilyRefused(_)
        | ClauseOutcome::NotBoolean
        | ClauseOutcome::Stopped(_) => Ok(()),
    }
}

#[cfg(test)]
mod ownership_tests {
    use super::super::test_route;
    use super::*;
    use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop, ValueType};
    use ix_trace_rs::trace;

    fn string(text: &str) -> Value {
        let (bounds, storage) = crate::test_support::context();
        crate::test_support::built(Value::string(text, &bounds, &storage))
    }

    fn bytes(octets: &[u8]) -> Value {
        let (bounds, storage) = crate::test_support::context();
        crate::test_support::built(Value::bytes(octets, &bounds, &storage))
    }

    /// The builder bytes `value`'s ownership holds while its scope lives.
    fn measure(value: &Value) -> u64 {
        let bounds = test_route::bounds(Cancel::new());
        let ctx = test_route::context(&bounds, 1 << 20);
        let scope = OwnershipScope::new(&ctx);
        own_value(value, &scope).expect("owned leaf fits");
        ctx.builder().live()
    }

    #[trace("FR-895-AC-55")]
    #[test]
    fn ownership_shared_payload_size_stops_at_authentic_handle() {
        let short = crate::test_support::option(ValueType::String, Some(string("x")));
        let long =
            crate::test_support::option(ValueType::String, Some(string(&"x".repeat(20_000))));
        assert_eq!(measure(&short), measure(&long));
        assert_eq!(measure(&short), 1, "one retained shared handle");
        assert_eq!(measure(&string("x")), 2, "one owned buffer plus byte");
        assert_eq!(measure(&string("xxx")), 4);
    }

    #[trace("FR-895-AC-55")]
    #[test]
    fn ownership_scalar_magnitude_uses_borrowed_bits_and_owned_buffers() {
        assert_eq!(measure(&Value::Integer(Integer::zero())), 2);
        assert_eq!(measure(&Value::Integer(Integer::from(255u64))), 2);
        assert_eq!(measure(&Value::Integer(Integer::from(256u64))), 3);
        assert_eq!(measure(&bytes(&[])), 1);
        assert_eq!(measure(&bytes(&[0, 255, 128])), 4);
    }

    #[trace("FR-895-AC-57")]
    #[test]
    fn ownership_exact_leaf_allowance_and_first_stop() {
        let value = string("abc");
        let owned = measure(&value);
        let bounds = test_route::bounds(Cancel::new());
        let exact = test_route::context(&bounds, owned);
        own_value(&value, &OwnershipScope::new(&exact)).expect("exact owner tariff fits");
        assert_eq!(exact.builder().live(), 0, "the scope's holds end with it");
        let short = test_route::context(&bounds, owned - 1);
        assert!(matches!(
            own_value(&value, &OwnershipScope::new(&short)),
            Err(ModelKeyError::Stopped(Stop::Physical(
                PhysicalStop::WorkspaceLimit { .. }
            )))
        ));
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let bounds = test_route::bounds(cancel);
        let ctx = test_route::context(&bounds, 1 << 20);
        assert_eq!(
            own_value(&value, &OwnershipScope::new(&ctx)),
            Err(ModelKeyError::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        );
    }
}
