// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain population-admission input from a checked snapshot's actual fields.

use std::cmp::Ordering;

use filament_exact::{FieldValue, Value};
use filament_semantic_value::declaration::{FieldRef, TypeEnvironment};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

use super::{
    admission_record, allocation_failed, fault, refuse, AdmissionFailure, AdmissionRecordExt,
};
use crate::model::domain_package::DomainPackageRecord;
use crate::model::key::PopulationKey;
use crate::model::normalize::EffectiveView;
use crate::model::object_environment::ObjectEnvironment;
use crate::model::population::{MemberFieldValues, PopulationDocument, PopulationMember};

/// Read an already admitted snapshot's population into the existing binding
/// admission input. `member_order` is the original snapshot order; every
/// identity must resolve in that exact admitted population. Values come only
/// from the checked object closure, including inherited and redefined slots.
///
/// This performs no new binding admission or accounting reset. The caller
/// passes the result to `population::admit_binding` with its existing meter.
/// Retention uses fallible reservations; the admission schedule has no extra
/// charge for copying already admitted field facts.
///
/// # Errors
///
/// An invariant fault if the population, member order, selected view or field
/// correspondence does not match the admitted snapshot; allocation refusal if
/// retained storage cannot be reserved.
pub fn admitted_population_document(
    view: &EffectiveView,
    types: &TypeEnvironment,
    objects: &ObjectEnvironment,
    population: &PopulationKey,
    member_order: &[&str],
) -> Result<PopulationDocument, AdmissionFailure> {
    let provenance = objects
        .population_node(population)
        .and_then(|node| objects.population_provenance(node))
        .ok_or_else(|| fault("population-provenance-unresolved"))?;
    if view.population(provenance.declaration()).is_none() {
        return Err(fault("population-view-mismatch"));
    }
    let admitted = objects
        .population_members(population)
        .ok_or_else(|| fault("population-members-unresolved"))?;
    if member_order.len() != admitted.len() {
        return Err(fault("population-member-order-mismatch"));
    }
    let mut members = Vec::new();
    members.try_reserve(member_order.len()).map_err(|_| {
        allocation_failed(
            member_order
                .len()
                .saturating_mul(std::mem::size_of::<PopulationMember>()),
        )
    })?;
    for identity in member_order {
        if members
            .iter()
            .any(|member: &PopulationMember| member.object == *identity)
        {
            return Err(fault("population-member-order-duplicate"));
        }
        let reference = admitted
            .iter()
            .find(|reference| reference.object().as_str() == *identity)
            .ok_or_else(|| fault("population-member-unresolved"))?;
        let type_identity = view
            .type_identities()
            .iter()
            .find(|(_, effective)| *effective == reference.object_type())
            .map(|(key, _)| key.clone())
            .ok_or_else(|| fault("population-type-unresolved"))?;
        let attributes = types
            .attributes(reference.object_type().clone())
            .ok_or_else(|| fault("population-attributes-unresolved"))?;
        let held = objects
            .objects()
            .object(reference)
            .ok_or_else(|| fault("population-object-unresolved"))?;
        let mut field_values = Vec::new();
        // Iterate original field declarations, retaining both sides of every
        // subset relation. A storage slot can stand for several inherited or
        // redefined declarations; each keeps its own original field key.
        for record in &view.domain_package().records {
            let DomainPackageRecord::FieldMember(field) = record else {
                continue;
            };
            let Some(owner) = view.type_identities().get(&field.owner) else {
                return Err(fault("population-field-owner-unresolved"));
            };
            let prefix = format!("{}/", field.owner.node);
            let name = field
                .key
                .node
                .strip_prefix(&prefix)
                .ok_or_else(|| fault("population-field-key-unresolved"))?;
            let original = FieldRef::new(owner.clone(), name);
            let Some(attribute) = attributes
                .iter()
                .find(|attribute| attribute.stands_for(&original))
            else {
                continue;
            };
            // Resolve the visible declaration through the same native key
            // conversion snapshot admission uses, rather than inventing an id.
            let actual_owner = view
                .type_identities()
                .iter()
                .find(|(_, effective)| **effective == attribute.owner())
                .map(|(key, _)| key)
                .ok_or_else(|| fault("population-slot-owner-unresolved"))?;
            let actual_key = super::initial::field_key_of(actual_owner, attribute);
            if !view.domain_package().records.iter().any(|record| {
                matches!(record,
                DomainPackageRecord::FieldMember(actual) if actual.key == actual_key)
            }) {
                return Err(fault("population-slot-key-unresolved"));
            }
            let slot = held
                .get(attribute.field().name())
                .ok_or_else(|| fault("population-slot-unresolved"))?;
            let values = subset_elements(slot)?;
            field_values
                .try_reserve(1)
                .map_err(|_| allocation_failed(std::mem::size_of::<MemberFieldValues>()))?;
            field_values.push(MemberFieldValues {
                field: field.key.clone(),
                values,
            });
        }
        members.push(PopulationMember {
            object: copy(identity)?,
            type_identity,
            field_values,
        });
    }
    Ok(PopulationDocument {
        model_identity: copy(&view.model_selection().identity)?,
        members,
    })
}

fn copy(value: &str) -> Result<String, AdmissionFailure> {
    let mut retained = String::new();
    retained
        .try_reserve(value.len())
        .map_err(|_| allocation_failed(value.len()))?;
    retained.push_str(value);
    Ok(retained)
}

/// The elements FR-151's subsetting check compares for one field slot, in the
/// slot's declared order: an option contributes its payload and a collection
/// each of its elements, and no element is expanded further. An element is
/// compared as one whole typed value, by [`element_key`]: an object reference
/// by its object, a Decimal by its mathematical value (FR-106's Decimal
/// equality), a record by every field, a union by its variant and payload, and
/// a nested collection by its kind and members in order, so `[1, 2]` is not
/// `[2, 1]` and a sequence is not a bag. A nullary union member is one element.
#[implements("FR-106-AC-91")]
pub(super) fn subset_elements(slot: &FieldValue) -> Result<Vec<String>, AdmissionFailure> {
    let FieldValue::Present(present) = slot else {
        return Ok(Vec::new());
    };
    let mut value = present;
    while let Value::Option(option) = value {
        match option.payload() {
            Some(payload) => value = payload,
            None => return Ok(Vec::new()),
        }
    }
    let members = match value {
        Value::Collection(collection) => collection.elements(),
        single => std::slice::from_ref(single),
    };
    let mut elements = Vec::new();
    elements.try_reserve(members.len()).map_err(|_| {
        allocation_failed(members.len().saturating_mul(std::mem::size_of::<String>()))
    })?;
    for member in members {
        elements.push(element_key(member)?);
    }
    Ok(elements)
}

/// One element's equality key: two elements are equal exactly when their keys
/// are. Leaves print through their own `Debug`, which keeps float bit identity;
/// a Decimal prints its normalized representation, so `150` at scale 2 and
/// `15` at scale 1 share a key.
fn element_key(element: &Value) -> Result<String, AdmissionFailure> {
    use std::fmt::Write;

    enum Step<'a> {
        Value(&'a Value),
        Text(&'static str),
    }
    let mut key = String::new();
    let mut pending = vec![Step::Value(element)];
    let write = |key: &mut String, args: std::fmt::Arguments<'_>| {
        key.write_fmt(args)
            .map_err(|_| allocation_failed(key.len()))
    };
    while let Some(step) = pending.pop() {
        let value = match step {
            Step::Text(text) => {
                key.push_str(text);
                continue;
            }
            Step::Value(value) => value,
        };
        let mut children: Vec<Step<'_>> = Vec::new();
        match value {
            Value::Reference(reference) => {
                write(
                    &mut key,
                    format_args!("ref:{}", reference.object().as_str()),
                )?;
            }
            Value::Decimal(decimal) => {
                write(&mut key, format_args!("decimal:{:?}", decimal.normalized()))?;
            }
            Value::Option(option) => match option.payload() {
                None => key.push_str("none"),
                Some(payload) => {
                    key.push_str("some(");
                    children.push(Step::Value(payload));
                    children.push(Step::Text(")"));
                }
            },
            Value::Collection(collection) => {
                write(
                    &mut key,
                    format_args!("{:?}[", collection.collection_type().kind()),
                )?;
                for member in collection.elements() {
                    children.push(Step::Value(member));
                    children.push(Step::Text(","));
                }
                children.push(Step::Text("]"));
            }
            Value::Composite(composite) => {
                key.push('(');
                for slot in composite.slots() {
                    match slot {
                        FieldValue::Present(field) => children.push(Step::Value(field)),
                        FieldValue::Absent => children.push(Step::Text("absent")),
                        FieldValue::Null => children.push(Step::Text("null")),
                    }
                    children.push(Step::Text(","));
                }
                children.push(Step::Text(")"));
            }
            Value::Union(union) => {
                write(&mut key, format_args!("{}(", union.member().identifier()))?;
                for payload in union.payload() {
                    children.push(Step::Value(payload));
                    children.push(Step::Text(","));
                }
                children.push(Step::Text(")"));
            }
            Value::Map(map) => {
                key.push_str("map{");
                // A map is equal in any entry order: the canonical key order.
                let mut entries: Vec<&(Value, Value)> = map.entries().iter().collect();
                let mut incomparable = false;
                entries.sort_by(|(left, _), (right, _)| match map_key_order(left, right) {
                    Some(ordering) => ordering,
                    None => {
                        incomparable = true;
                        Ordering::Equal
                    }
                });
                if incomparable {
                    return Err(unsupported_map());
                }
                for (name, entry) in entries {
                    children.push(Step::Value(name));
                    children.push(Step::Text("=>"));
                    children.push(Step::Value(entry));
                    children.push(Step::Text(","));
                }
                children.push(Step::Text("}"));
            }
            other => write(&mut key, format_args!("{other:?}"))?,
        }
        pending.extend(children.into_iter().rev());
    }
    Ok(key)
}

/// Map references in the same canonical order used for population documents.
pub(super) fn map_references<T>(
    value: &Value,
    mut map: impl FnMut(&filament_exact::ObjectReference) -> Result<T, AdmissionFailure>,
) -> Result<Vec<T>, AdmissionFailure> {
    let mut values = Vec::new();
    let mut pending = Vec::new();
    pending
        .try_reserve(1)
        .map_err(|_| allocation_failed(std::mem::size_of::<&Value>()))?;
    pending.push(value);
    while let Some(value) = pending.pop() {
        match value {
            Value::Reference(reference) => {
                values
                    .try_reserve(1)
                    .map_err(|_| allocation_failed(std::mem::size_of::<T>()))?;
                values.push(map(reference)?);
            }
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    pending
                        .try_reserve(1)
                        .map_err(|_| allocation_failed(std::mem::size_of::<&Value>()))?;
                    pending.push(payload);
                }
            }
            Value::Collection(collection) => {
                pending
                    .try_reserve(collection.elements().len())
                    .map_err(|_| {
                        allocation_failed(
                            collection
                                .elements()
                                .len()
                                .saturating_mul(std::mem::size_of::<&Value>()),
                        )
                    })?;
                pending.extend(collection.elements().iter().rev());
            }
            Value::Map(map) => {
                let mut ordered = Vec::new();
                ordered.try_reserve(map.entries().len()).map_err(|_| {
                    allocation_failed(
                        map.entries()
                            .len()
                            .saturating_mul(std::mem::size_of::<&(Value, Value)>()),
                    )
                })?;
                ordered.extend(map.entries().iter());
                let mut incomparable = false;
                ordered.sort_unstable_by(|(left, _), (right, _)| {
                    match map_key_order(left, right) {
                        Some(ordering) => ordering,
                        None => {
                            incomparable = true;
                            Ordering::Equal
                        }
                    }
                });
                if incomparable {
                    return Err(unsupported_map());
                }
                pending.try_reserve(ordered.len()).map_err(|_| {
                    allocation_failed(ordered.len().saturating_mul(std::mem::size_of::<&Value>()))
                })?;
                // FR-106's closure walk uses the canonical key order from
                // FSpec FR-144.
                for (_, value) in ordered.into_iter().rev() {
                    pending.push(value);
                }
            }
            Value::Composite(composite) => {
                pending.try_reserve(composite.slots().len()).map_err(|_| {
                    allocation_failed(
                        composite
                            .slots()
                            .len()
                            .saturating_mul(std::mem::size_of::<&Value>()),
                    )
                })?;
                for field in composite.slots().iter().rev() {
                    if let FieldValue::Present(value) = field {
                        pending.push(value);
                    }
                }
            }
            Value::Union(union) => {
                pending.try_reserve(union.payload().len()).map_err(|_| {
                    allocation_failed(
                        union
                            .payload()
                            .len()
                            .saturating_mul(std::mem::size_of::<&Value>()),
                    )
                })?;
                pending.extend(union.payload().iter().rev());
            }
            Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Uuid(_)
            | Value::Timestamp(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Enum(_)
            // A clock-place reference names no object to walk (FR-230-AC-71).
            | Value::ClockReference(_)
            | Value::Population(_)
            // The unavailable marker has no ObjectReference payload.
            | Value::UnavailableSequenceOccurrence => {}
        }
    }
    Ok(values)
}

fn map_key_order(left: &Value, right: &Value) -> Option<Ordering> {
    filament_exact::compare_keys(left, right)
}

fn unsupported_map() -> AdmissionFailure {
    refuse(admission_record(Code::UnsupportedConstruct, "not-yet-implemented").with("what", "map"))
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_exact::{
        from_admitted_map, Decimal, DecimalType, EffectiveId, Integer, MapType, NodeKey, ObjectId,
        ObjectReference, OriginalDeclarationKey, PathSegment, RoundingMode, UniverseId, ValueType,
    };
    use ix_trace_rs::trace;

    use super::{copy, map_references, subset_elements};
    use filament_exact::{from_admitted, CollectionKind, CollectionType};
    use filament_exact::{FieldValue, Value};

    fn decimal(coefficient: i64, scale: u32) -> Value {
        Value::Decimal(Decimal::new(Integer::from(coefficient), scale))
    }

    fn integers(values: &[i64]) -> Value {
        from_admitted(
            CollectionType::new(CollectionKind::Sequence, ValueType::Integer, None),
            values
                .iter()
                .map(|value| Value::Integer(Integer::from(*value)))
                .collect(),
        )
    }

    fn elements(value: Value) -> Vec<String> {
        subset_elements(&FieldValue::Present(value)).expect("elements render")
    }

    /// FR-106-AC-91: equal Decimals in different representations share one
    /// element key; unequal Decimals do not.
    #[test]
    #[trace("FR-106-AC-91")]
    fn decimal_elements_are_keyed_by_mathematical_value() {
        let kind = CollectionType::new(CollectionKind::Sequence, ValueType::String, None);
        let held = |values: Vec<Value>| elements(from_admitted(kind.clone(), values));
        assert_eq!(held(vec![decimal(150, 2)]), held(vec![decimal(15, 1)]));
        assert_ne!(held(vec![decimal(150, 2)]), held(vec![decimal(16, 1)]));
    }

    /// FR-106-AC-91: a nested collection is one element, compared whole and in
    /// order, and a collection of another kind is a different value.
    #[test]
    #[trace("FR-106-AC-91", "FR-106-AC-53")]
    fn a_nested_collection_is_one_whole_ordered_element() {
        let bag_of = |inner: Value| {
            elements(from_admitted(
                CollectionType::new(CollectionKind::Bag, ValueType::String, None),
                vec![inner],
            ))
        };
        let forward = bag_of(integers(&[1, 2]));
        assert_eq!(forward.len(), 1, "a nested sequence is one element");
        assert_eq!(forward, bag_of(integers(&[1, 2])));
        assert_ne!(forward, bag_of(integers(&[2, 1])));
        let held_bag = from_admitted(
            CollectionType::new(CollectionKind::Bag, ValueType::Integer, None),
            vec![
                Value::Integer(Integer::from(2_i64)),
                Value::Integer(Integer::from(1_i64)),
            ],
        );
        assert_ne!(forward, bag_of(held_bag));
    }

    fn reference(name: &str, universe: &UniverseId, object_type: &EffectiveId) -> Value {
        Value::Reference(ObjectReference::new(
            universe.clone(),
            object_type.clone(),
            ObjectId::new(name).expect("nonempty identity"),
        ))
    }

    /// FR-106-AC-8: nested map value references follow FSpec FR-144's
    /// mathematical Int and Decimal key order (9 before 10).
    #[test]
    #[trace("FR-106-AC-8")]
    fn map_references_follow_canonical_key_order() {
        let node = NodeKey::new("fixture", vec![PathSegment::Text("Root".to_owned())], 0)
            .expect("valid node key");
        let universe = UniverseId::new(node);
        let object_type = EffectiveId::new(None, OriginalDeclarationKey::new("fixture", "Type"));
        let integer_map_type = MapType::new(
            ValueType::Integer,
            ValueType::Reference(object_type.clone()),
            None,
        )
        .expect("integer map keys are leaves");
        let integer_map = from_admitted_map(
            integer_map_type,
            vec![
                (
                    Value::Integer(filament_exact::Integer::from(10_i64)),
                    reference("value-10", &universe, &object_type),
                ),
                (
                    Value::Integer(filament_exact::Integer::from(9_i64)),
                    reference("value-9", &universe, &object_type),
                ),
            ],
        )
        .expect("distinct integer keys admit");
        let integer_references =
            map_references(&integer_map, |reference| copy(reference.object().as_str()))
                .expect("walk integer map references");
        assert_eq!(integer_references, ["value-9", "value-10"]);

        let decimal_map_type = MapType::new(
            ValueType::Decimal(
                DecimalType::new(
                    Integer::zero(),
                    Integer::from(20_i64),
                    0,
                    0,
                    RoundingMode::Exact,
                )
                .expect("decimal map key type is well formed"),
            ),
            ValueType::Reference(object_type.clone()),
            None,
        )
        .expect("decimal map keys are leaves");
        let decimal_map = from_admitted_map(
            decimal_map_type,
            vec![
                (
                    Value::Decimal(Decimal::new(Integer::from(10_i64), 0)),
                    reference("value-10", &universe, &object_type),
                ),
                (
                    Value::Decimal(Decimal::new(Integer::from(9_i64), 0)),
                    reference("value-9", &universe, &object_type),
                ),
            ],
        )
        .expect("distinct decimal keys admit");
        let decimal_references =
            map_references(&decimal_map, |reference| copy(reference.object().as_str()))
                .expect("walk decimal map references");
        assert_eq!(decimal_references, ["value-9", "value-10"]);
    }
}
