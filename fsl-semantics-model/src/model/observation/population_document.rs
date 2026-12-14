// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain population-admission input from a checked snapshot's actual fields.

use std::cmp::Ordering;

use filament_exact::{CollectionKind, FieldValue, Value};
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
use crate::model::population::{
    MemberFieldValues, PopulationDocument, PopulationMember, SubsetElement,
};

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
/// one typed [`SubsetElement`], so a nested collection is one element and a
/// record, union, map or Decimal compares by its whole typed value.
#[implements("FR-106-AC-91")]
pub(super) fn subset_elements(slot: &FieldValue) -> Result<Vec<SubsetElement>, AdmissionFailure> {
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
        allocation_failed(
            members
                .len()
                .saturating_mul(std::mem::size_of::<SubsetElement>()),
        )
    })?;
    for member in members {
        elements.push(subset_element(member, 0)?);
    }
    Ok(elements)
}

/// The deepest value nesting [`subset_element`] reads.
const SUBSET_ELEMENT_DEPTH: usize = 128;

/// One element as a typed tree, whose derived equality is the comparison.
/// Leaves keep float bit identity through their own `Debug`; a Decimal is its
/// normalized representation, so `150` at scale 2 and `15` at scale 1 are
/// equal.
fn subset_element(element: &Value, depth: usize) -> Result<SubsetElement, AdmissionFailure> {
    if depth > SUBSET_ELEMENT_DEPTH {
        return Err(fault("subset-element-too-deep"));
    }
    let next = depth + 1;
    let all = |values: &[Value]| -> Result<Vec<SubsetElement>, AdmissionFailure> {
        values
            .iter()
            .map(|value| subset_element(value, next))
            .collect()
    };
    Ok(match element {
        Value::Reference(reference) => SubsetElement::Ref(copy(reference.object().as_str())?),
        Value::Decimal(decimal) => SubsetElement::Decimal {
            coefficient: format!("{:?}", decimal.normalized().coefficient()),
            scale: decimal.normalized().scale(),
        },
        Value::Option(option) => SubsetElement::Option(match option.payload() {
            Some(payload) => Some(Box::new(subset_element(payload, next)?)),
            None => None,
        }),
        Value::Collection(collection) => {
            let mut members = all(collection.elements())?;
            match collection.collection_type().kind() {
                CollectionKind::Sequence => SubsetElement::Sequence(members),
                CollectionKind::OrderedSet => SubsetElement::OrderedSet(members),
                CollectionKind::Set => {
                    members.sort();
                    SubsetElement::Set(members)
                }
                CollectionKind::Bag => {
                    members.sort();
                    SubsetElement::Bag(members)
                }
            }
        }
        Value::Composite(composite) => SubsetElement::Record(
            composite
                .slots()
                .iter()
                .map(|slot| match slot {
                    FieldValue::Present(value) => subset_element(value, next),
                    FieldValue::Absent => Ok(SubsetElement::Absent),
                    FieldValue::Null => Ok(SubsetElement::Null),
                })
                .collect::<Result<_, _>>()?,
        ),
        Value::Union(union) => {
            SubsetElement::Variant(copy(union.member().identifier())?, all(union.payload())?)
        }
        Value::Map(map) => {
            let mut entries = map
                .entries()
                .iter()
                .map(|(key, value)| Ok((subset_element(key, next)?, subset_element(value, next)?)))
                .collect::<Result<Vec<_>, AdmissionFailure>>()?;
            entries.sort();
            SubsetElement::Map(entries)
        }
        leaf => SubsetElement::Leaf(format!("{leaf:?}")),
    })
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
    use crate::model::population::SubsetElement;
    use filament_exact::{from_admitted, CollectionKind, CollectionType};
    use filament_exact::{FieldValue, Value};

    fn decimal(coefficient: i64, scale: u32) -> Value {
        Value::Decimal(Decimal::new(Integer::from(coefficient), scale))
    }

    fn decimal_type() -> ValueType {
        ValueType::Decimal(
            DecimalType::new(
                Integer::zero(),
                Integer::from(1000_i64),
                0,
                4,
                RoundingMode::Exact,
            )
            .expect("decimal type is well formed"),
        )
    }

    fn collection(kind: CollectionKind, element: ValueType, members: Vec<Value>) -> Value {
        from_admitted(CollectionType::new(kind, element, None), members)
    }

    fn integers(kind: CollectionKind, values: &[i64]) -> Value {
        collection(
            kind,
            ValueType::Integer,
            values
                .iter()
                .map(|value| Value::Integer(Integer::from(*value)))
                .collect(),
        )
    }

    /// The elements of the field `members` held as a bag of `element_type`.
    fn elements(element_type: ValueType, members: Vec<Value>) -> Vec<SubsetElement> {
        subset_elements(&FieldValue::Present(collection(
            CollectionKind::Bag,
            element_type,
            members,
        )))
        .expect("elements are typed")
    }

    fn sequence_type(element: ValueType) -> ValueType {
        ValueType::collection(CollectionType::new(CollectionKind::Sequence, element, None))
    }

    /// FR-106-AC-91: two pairs of references whose names join to the same
    /// text are distinct elements, and an equal pair is equal.
    #[test]
    #[trace("FR-106-AC-91")]
    fn pairs_of_references_with_joining_names_are_distinct() {
        let node = NodeKey::new("fixture", vec![PathSegment::Text("Root".to_owned())], 0)
            .expect("valid node key");
        let universe = UniverseId::new(node);
        let object_type = EffectiveId::new(None, OriginalDeclarationKey::new("fixture", "Type"));
        let reference_type = ValueType::Reference(object_type.clone());
        let pair = |first: &str, second: &str| {
            collection(
                CollectionKind::Sequence,
                reference_type.clone(),
                vec![
                    reference(first, &universe, &object_type),
                    reference(second, &universe, &object_type),
                ],
            )
        };
        let held = |first: &str, second: &str| {
            elements(
                sequence_type(reference_type.clone()),
                vec![pair(first, second)],
            )
        };
        assert_ne!(held("a,ref:b", "c"), held("a", "b,ref:c"));
        assert_eq!(held("a", "b"), held("a", "b"));
    }

    /// FR-106-AC-91: equal Decimals in different representations are one
    /// element; unequal Decimals are not.
    #[test]
    #[trace("FR-106-AC-91")]
    fn decimal_elements_are_compared_by_mathematical_value() {
        let held = |coefficient, scale| elements(decimal_type(), vec![decimal(coefficient, scale)]);
        assert_eq!(held(150, 2), held(15, 1));
        assert_ne!(held(150, 2), held(16, 1));
    }

    /// FR-106-AC-91: a sequence and a bag holding the same members in the same
    /// order are different elements, because the collection kind is part of
    /// the element.
    #[test]
    #[trace("FR-106-AC-91")]
    fn a_sequence_and_a_bag_with_the_same_members_are_unequal() {
        let sequence = elements(
            sequence_type(ValueType::Integer),
            vec![integers(CollectionKind::Sequence, &[1, 2])],
        );
        let bag = elements(
            ValueType::collection(CollectionType::new(
                CollectionKind::Bag,
                ValueType::Integer,
                None,
            )),
            vec![integers(CollectionKind::Bag, &[1, 2])],
        );
        assert_eq!(sequence.len(), 1, "a nested collection is one element");
        assert_ne!(sequence, bag);
    }

    /// FR-106-AC-91: a nested sequence is compared in order, and a nested bag
    /// in any order.
    #[test]
    #[trace("FR-106-AC-91")]
    fn a_nested_sequence_is_ordered_and_a_nested_bag_is_not() {
        let sequence = |values: &[i64]| {
            elements(
                sequence_type(ValueType::Integer),
                vec![integers(CollectionKind::Sequence, values)],
            )
        };
        assert_eq!(sequence(&[1, 2]), sequence(&[1, 2]));
        assert_ne!(sequence(&[1, 2]), sequence(&[2, 1]));
        let bag = |values: &[i64]| {
            elements(
                ValueType::collection(CollectionType::new(
                    CollectionKind::Bag,
                    ValueType::Integer,
                    None,
                )),
                vec![integers(CollectionKind::Bag, values)],
            )
        };
        assert_eq!(bag(&[1, 2]), bag(&[2, 1]));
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
