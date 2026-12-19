// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain population-admission input from a checked snapshot's actual fields.

use std::cmp::Ordering;

use filament_exact::{Bounds, FieldValue, Stop, StorageBudget, Value};
use filament_semantic_value::declaration::{FieldRef, TypeEnvironment};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

use super::{
    admission_record, allocation_failed, allocation_failed_record, fault, refuse, AdmissionFailure,
    AdmissionRecordExt,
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
/// Retention uses fallible reservations, and each retained value is copied
/// under the caller's bounds and storage.
///
/// # Errors
///
/// An invariant fault if the population, member order, selected view or field
/// correspondence does not match the admitted snapshot; allocation refusal if
/// retained storage cannot be reserved; the kernel stop of a value copy.
#[implements("FR-106-AC-91", "FR-106-AC-93")]
pub fn admitted_population_document(
    view: &EffectiveView,
    types: &TypeEnvironment,
    objects: &ObjectEnvironment,
    population: &PopulationKey,
    member_order: &[&str],
    bounds: &Bounds,
    storage: &StorageBudget,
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
            field_values
                .try_reserve(1)
                .map_err(|_| allocation_failed(std::mem::size_of::<MemberFieldValues>()))?;
            field_values.push(retain_field_values(
                field.key.clone(),
                slot,
                bounds,
                storage,
            )?);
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

#[implements("FR-106-AC-91")]
fn retain_field_values(
    field: filament_checked::key::DeclarationKey,
    slot: &FieldValue,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<MemberFieldValues, AdmissionFailure> {
    let elements = subset_elements(slot)?;
    let mut values = Vec::new();
    values.try_reserve(elements.len()).map_err(|error| {
        refuse(
            allocation_failed_record(elements.len().saturating_mul(std::mem::size_of::<Value>()))
                .with("allocation_error", error.to_string()),
        )
    })?;
    for element in elements {
        values.push(element.checked_copy(bounds, storage)?);
    }
    Ok(MemberFieldValues { field, values })
}

#[cfg(test)]
fn references(
    slot: &FieldValue,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<String>, AdmissionFailure> {
    match slot {
        FieldValue::Present(value) => map_references(
            value,
            |reference| copy(reference.object().as_str()),
            bounds,
            storage,
        ),
        FieldValue::Absent | FieldValue::Null => Ok(Vec::new()),
    }
}

/// The elements FR-151's subsetting check compares for one field slot, in the
/// slot's declared order: an option contributes its payload and a collection
/// each of its elements. No element is expanded or rebuilt; each is compared
/// whole by [`elements_equal`].
#[implements("FR-106-AC-91")]
pub(super) fn subset_elements(slot: &FieldValue) -> Result<Vec<&Value>, AdmissionFailure> {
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
    elements.try_reserve(members.len()).map_err(|error| {
        refuse(
            allocation_failed_record(members.len().saturating_mul(std::mem::size_of::<&Value>()))
                .with("allocation_error", error.to_string()),
        )
    })?;
    elements.extend(members);
    Ok(elements)
}

/// Whether two subset elements are equal under the language's value equality,
/// the kernel's membership equality: records and unions by declaration and
/// variant, Decimals by mathematical value, Text by its retained form under
/// one profile, collections by kind and members, and objects by reference.
/// Nothing here compares a value itself.
///
/// # Errors
///
/// The kernel stop of the comparison under the caller's bounds and storage.
#[implements("FR-106-AC-57", "FR-106-AC-91")]
pub(crate) fn elements_equal(
    left: &Value,
    right: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    super::completed(filament_exact::member_equal(left, right, bounds, storage))
}

/// Map references in the same canonical order used for population documents.
pub(super) fn map_references<T>(
    value: &Value,
    mut map: impl FnMut(&filament_exact::ObjectReference) -> Result<T, AdmissionFailure>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<T>, AdmissionFailure> {
    let mut values = Vec::new();
    let mut pending = Vec::new();
    pending
        .try_reserve(1)
        .map_err(|_| allocation_failed(std::mem::size_of::<&Value>()))?;
    pending.push(value);
    while let Some(value) = pending.pop() {
        bounds.poll()?;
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
                let mut stopped = None;
                ordered.sort_unstable_by(|(left, _), (right, _)| {
                    if stopped.is_some() {
                        return Ordering::Equal;
                    }
                    match filament_exact::compare_keys(left, right, bounds, storage) {
                        Ok(Some(ordering)) => ordering,
                        Ok(None) => {
                            incomparable = true;
                            Ordering::Equal
                        }
                        Err(stop) => {
                            stopped = Some(stop);
                            Ordering::Equal
                        }
                    }
                });
                if let Some(stop) = stopped {
                    return Err(stop.into());
                }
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

fn unsupported_map() -> AdmissionFailure {
    refuse(admission_record(Code::UnsupportedConstruct, "not-yet-implemented").with("what", "map"))
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::{Code, EffectiveView};
    use crate::model::accounting::ModelNormalizationLimits;
    use crate::model::dispatch::GeneralizationClosure;
    use crate::model::domain_package::{
        DomainPackage, DomainPackageRecord, Extent, FieldMemberRecord, Multiplicity,
        ObjectTypeRecord, PopulationRecord, ValueTypeRef,
    };
    use crate::model::normalize::{normalize, ModelRefusalCause, NormalizeOutcome};
    use crate::model::population::{
        admit_binding, AdmissionMeter, AdmissionOutcome, PopulationAdmissionLimits,
        PopulationDocument, PopulationMember,
    };
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use filament_exact::{
        from_admitted_map, Decimal, DecimalType, EffectiveId, Integer, MapType, NodeKey, ObjectId,
        ObjectReference, OriginalDeclarationKey, PathSegment, RoundingMode, UniverseId, ValueType,
    };
    use fsl_semantics_value::test_context::{context, node_key};
    use ix_trace_rs::trace;

    use super::references;
    use filament_exact::{FieldValue, Value};

    use super::elements_equal;
    use crate::model::observation::completed;
    use filament_exact::{
        admit_text, form_collection, from_admitted_slots, CollectionKind, CollectionType,
        TextPayload, TextProfile, TextType, UnionMember, UnionValue,
    };

    fn decimal(coefficient: i64, scale: u32) -> Value {
        let (bounds, storage) = context();
        Value::Decimal(
            Decimal::from_coefficient(Integer::from(coefficient), scale, &bounds, &storage)
                .expect("a test decimal"),
        )
    }

    fn record(declaration: NodeKey, slots: Vec<FieldValue>) -> Value {
        let (bounds, storage) = context();
        completed(from_admitted_slots(
            declaration,
            slots.into(),
            &bounds,
            &storage,
        ))
        .expect("a test record")
    }

    fn collection(kind: CollectionKind, element: ValueType, members: Vec<Value>) -> Value {
        let (bounds, storage) = context();
        completed(form_collection(
            &CollectionType::new(kind, element, None),
            members,
            &bounds,
            &storage,
        ))
        .expect("a test collection")
    }

    fn integer(value: i64) -> Value {
        Value::Integer(Integer::from(value))
    }

    fn binding_view(value_type: ValueType) -> EffectiveView {
        let (bounds, storage) = context();
        let value_type = filament_exact::StorageBox::admitted(value_type, &bounds, &storage)
            .expect("a test type");
        let key = DeclarationKey::fixture;
        let field = |name: &'static str, subsets: Vec<DeclarationKey>| {
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: key(name),
                owner: key("Box"),
                value_type: ValueTypeRef::Resolved(value_type.clone()),
                multiplicity: Multiplicity {
                    lower: 0,
                    upper: Some(3),
                    ordered: true,
                    unique: false,
                },
                presence: filament_exact::Presence::Required,
                subsets,
                redefines: None,
                position: 0,
            })
        };
        let package = DomainPackage::new(
            DomainPackageRef {
                identity: "test/orders".to_owned(),
            },
            vec![
                DomainPackageRecord::ObjectType(ObjectTypeRecord {
                    key: key("Box"),
                    interface_features: None,
                    abstract_type: false,
                    supertypes: vec![],
                }),
                field("Box/all", vec![]),
                field("Box/some", vec![key("Box/all")]),
                DomainPackageRecord::Population(PopulationRecord {
                    key: key("boxes"),
                    member_types: vec![key("Box")],
                    extent: Extent::Closed,
                    symmetric: false,
                }),
            ],
        );
        match normalize(
            &package,
            ModelNormalizationLimits::UNLIMITED,
            &bounds,
            &storage,
        ) {
            NormalizeOutcome::Completed(view) => view,
            other => panic!("view: {other:?}"),
        }
    }

    fn binding_member(object: &str, all: Value, some: Value) -> PopulationMember {
        let (bounds, storage) = context();
        let element_type = || match &all {
            Value::Composite(record) => ValueType::Composite(record.declaration().clone()),
            Value::Integer(_) => ValueType::Integer,
            Value::Float(value) => {
                ValueType::Float(filament_exact::FloatType::exact(value.width()))
            }
            _ => panic!("fixture holds integers, floats or records"),
        };
        let some = sequence(element_type(), vec![some]);
        let all = sequence(element_type(), vec![all]);
        PopulationMember {
            object: object.to_owned(),
            type_identity: DeclarationKey::fixture("Box"),
            field_values: vec![
                super::retain_field_values(
                    DeclarationKey::fixture("Box/all"),
                    &FieldValue::Present(all),
                    &bounds,
                    &storage,
                )
                .expect("all retained"),
                super::retain_field_values(
                    DeclarationKey::fixture("Box/some"),
                    &FieldValue::Present(some),
                    &bounds,
                    &storage,
                )
                .expect("some retained"),
            ],
        }
    }

    fn binding_attempt(
        view: &EffectiveView,
        members: Vec<PopulationMember>,
        work_units: u64,
    ) -> AdmissionOutcome {
        let expected_charges =
            work_units.min(u64::try_from(members.len()).expect("fixture size") + 1);
        let mut meter = AdmissionMeter::new(PopulationAdmissionLimits {
            work_units,
            ..PopulationAdmissionLimits::UNLIMITED
        });
        let outcome = admit_binding(
            view,
            &PopulationDocument {
                model_identity: "test/orders".to_owned(),
                members,
            },
            &DeclarationKey::fixture("boxes"),
            GeneralizationClosure::Closed,
            Some(3),
            &mut meter,
            &fsl_semantics_value::test_context::context().0,
            &fsl_semantics_value::test_context::context().1,
        );
        assert_eq!(meter.admission_count(), expected_charges);
        assert_eq!(
            meter.consumed(crate::model::population::AdmissionLimitKind::WorkUnits),
            expected_charges
        );
        if let AdmissionOutcome::Incomplete(incomplete) = &outcome {
            assert_eq!(
                incomplete.charge_point,
                crate::model::population::AdmissionChargePoint::BindingSubsetValue
            );
            assert_eq!(incomplete.consumed, 3);
            assert_eq!(incomplete.next_charge, 1);
        }
        outcome
    }

    fn assert_subset_refusal(outcome: AdmissionOutcome, expected: &str) {
        match outcome {
            AdmissionOutcome::Refused(refusal) => {
                assert_eq!(refusal.code, Code::InvalidRuntimeInput);
                assert!(
                    matches!(refusal.cause, ModelRefusalCause::SubsettingViolation { object, subsetting, subsetted }
                    if object == expected && subsetting == DeclarationKey::fixture("Box/some") && subsetted == DeclarationKey::fixture("Box/all"))
                );
            }
            other => panic!("expected subset refusal: {other:?}"),
        }
    }

    #[test]
    #[trace("FR-106-AC-91", "FR-106-AC-93")]
    fn binding_scalar_subsets_keep_values_and_deny_before_comparison() {
        let view = binding_view(ValueType::Integer);
        let members = || {
            vec![
                binding_member("a", integer(1), integer(2)),
                PopulationMember {
                    object: "b".to_owned(),
                    type_identity: DeclarationKey::fixture("Box"),
                    field_values: vec![],
                },
                PopulationMember {
                    object: "c".to_owned(),
                    type_identity: DeclarationKey::fixture("Box"),
                    field_values: vec![],
                },
            ]
        };
        assert!(matches!(
            binding_attempt(&view, members(), 3),
            AdmissionOutcome::Incomplete(_)
        ));
        assert_subset_refusal(binding_attempt(&view, members(), 4), "a");
        assert!(matches!(
            binding_attempt(&view, vec![binding_member("a", integer(2), integer(2))], 2),
            AdmissionOutcome::Admitted(_)
        ));
    }

    #[test]
    #[trace("FR-106-AC-93")]
    fn binding_denied_subset_charge_never_calls_value_equality() {
        let view = binding_view(ValueType::Integer);
        let member = binding_member("a", integer(1), integer(2));
        let comparisons = std::cell::Cell::new(0);
        let mut meter = AdmissionMeter::new(PopulationAdmissionLimits {
            work_units: 0,
            ..PopulationAdmissionLimits::UNLIMITED
        });
        let outcome = crate::model::population::check_subsetting(
            view.domain_package(),
            view.model_index(),
            &[&member],
            &mut meter,
            |member, field| {
                member
                    .field_values
                    .iter()
                    .find(|held| &held.field == field)
                    .map_or(&[][..], |held| held.values.as_slice())
            },
            |_, _| {
                comparisons.set(comparisons.get() + 1);
                Ok::<_, std::convert::Infallible>(false)
            },
            |value| format!("{value:?}"),
        )
        .expect("comparison is infallible");
        assert!(matches!(outcome, Some(AdmissionOutcome::Incomplete(_))));
        assert_eq!(comparisons.get(), 0);
    }

    #[test]
    #[trace("FR-106-AC-91", "FR-106-AC-93")]
    fn binding_record_subsets_compare_whole_values_under_the_same_budget() {
        let view = binding_view(ValueType::Composite(node("Pair")));
        let pair = |second| {
            record(
                node("Pair"),
                vec![
                    FieldValue::Present(integer(1)),
                    FieldValue::Present(integer(second)),
                ],
            )
        };
        let members = || {
            vec![
                binding_member("a", pair(2), pair(3)),
                PopulationMember {
                    object: "b".to_owned(),
                    type_identity: DeclarationKey::fixture("Box"),
                    field_values: vec![],
                },
                PopulationMember {
                    object: "c".to_owned(),
                    type_identity: DeclarationKey::fixture("Box"),
                    field_values: vec![],
                },
            ]
        };
        assert!(matches!(
            binding_attempt(&view, members(), 3),
            AdmissionOutcome::Incomplete(_)
        ));
        assert_subset_refusal(binding_attempt(&view, members(), 4), "a");
        assert!(matches!(
            binding_attempt(&view, vec![binding_member("a", pair(2), pair(2))], 2),
            AdmissionOutcome::Admitted(_)
        ));
    }

    #[test]
    #[trace("FR-106-AC-91", "FR-106-AC-93")]
    fn binding_whole_value_subsets_keep_reference_key_failure_order() {
        let view = binding_view(ValueType::Integer);
        assert_subset_refusal(
            binding_attempt(
                &view,
                vec![
                    binding_member("z", integer(1), integer(2)),
                    binding_member("a", integer(1), integer(2)),
                ],
                4,
            ),
            "a",
        );
    }

    /// These well-typed member fixtures pass through production slot
    /// retention and binding admission. Each matrix runs directly and inside
    /// one record, with the same caller charge boundary as integer members.
    #[test]
    #[trace("FR-106-AC-57", "FR-106-AC-91", "FR-106-AC-93")]
    fn float_binding_subsets_preserve_bits_inside_and_outside_records() {
        use filament_exact::{FloatType, IeeeValue, IeeeWidth};
        for (width, zero, negative, nan, other_nan) in [
            (
                IeeeWidth::Binary32,
                IeeeValue::binary32(0),
                IeeeValue::binary32(0x80000000),
                IeeeValue::binary32(0x7fc00001),
                IeeeValue::binary32(0x7fc00002),
            ),
            (
                IeeeWidth::Binary64,
                IeeeValue::binary64(0),
                IeeeValue::binary64(0x8000000000000000),
                IeeeValue::binary64(0x7ff8000000000001),
                IeeeValue::binary64(0x7ff8000000000002),
            ),
        ] {
            for nested in [false, true] {
                let value_type = if nested {
                    ValueType::Composite(node("FloatCell"))
                } else {
                    ValueType::Float(FloatType::exact(width))
                };
                let view = binding_view(value_type);
                let value = |bits| {
                    let value = Value::Float(bits);
                    if nested {
                        record(node("FloatCell"), vec![FieldValue::Present(value)])
                    } else {
                        value
                    }
                };
                for (all, some, equal) in [
                    (zero, negative, false),
                    (nan, nan, true),
                    (nan, other_nan, false),
                ] {
                    let members = || {
                        vec![
                            binding_member("a", value(all), value(some)),
                            PopulationMember {
                                object: "b".into(),
                                type_identity: DeclarationKey::fixture("Box"),
                                field_values: vec![],
                            },
                            PopulationMember {
                                object: "c".into(),
                                type_identity: DeclarationKey::fixture("Box"),
                                field_values: vec![],
                            },
                        ]
                    };
                    assert!(matches!(
                        binding_attempt(&view, members(), 3),
                        AdmissionOutcome::Incomplete(_)
                    ));
                    let outcome = binding_attempt(&view, members(), 4);
                    if equal {
                        assert!(
                            matches!(outcome, AdmissionOutcome::Admitted(_)),
                            "same NaN bits admit: {outcome:?}"
                        );
                    } else {
                        assert_subset_refusal(outcome, "a");
                    }
                }
            }
        }
    }

    /// Binding invocation frames use the same comparison after admitting
    /// both instants; a bit change consumes one frame.write then refuses.
    #[test]
    #[trace("FR-106-AC-57", "FSpec-FR-046-AC-3")]
    fn float_binding_frame_changes_follow_bit_identity() {
        use crate::model::population::{
            admit_invocation_bound, InvocationBinding, InvocationContext, InvocationDelta,
        };
        use filament_exact::{FloatType, IeeeValue, IeeeWidth};
        let view = binding_view(ValueType::Float(FloatType::exact(IeeeWidth::Binary64)));
        let population = DeclarationKey::fixture("boxes");
        let effect = filament_checked::model::domain_package::OperationEffect::default();
        let context = InvocationContext {
            view: &view,
            population: &population,
            subtype_closure: GeneralizationClosure::Closed,
            declared_maximum: Some(1),
        };
        let document = |bits| PopulationDocument {
            model_identity: "test/orders".into(),
            members: vec![binding_member(
                "a",
                Value::Float(IeeeValue::binary64(bits)),
                Value::Float(IeeeValue::binary64(bits)),
            )],
        };
        for (pre, post, equal) in [
            (0, 0x8000000000000000, false),
            (0x7ff8000000000001, 0x7ff8000000000001, true),
            (0x7ff8000000000001, 0x7ff8000000000002, false),
        ] {
            let mut pre_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
            let mut post_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
            let mut frame_meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
            let outcome = admit_invocation_bound(
                context,
                &document(pre),
                &document(post),
                &InvocationDelta {
                    effect: &effect,
                    declared_created: &[],
                    declared_deleted: &[],
                },
                &InvocationBinding::default(),
                &mut pre_meter,
                &mut post_meter,
                &mut frame_meter,
                &fsl_semantics_value::test_context::context().0,
                &fsl_semantics_value::test_context::context().1,
            );
            assert_eq!(pre_meter.admission_count(), 2);
            assert_eq!(post_meter.admission_count(), 2);
            if equal {
                assert!(matches!(outcome, AdmissionOutcome::Admitted(_)));
                assert_eq!(frame_meter.admission_count(), 0);
            } else {
                assert!(
                    matches!(outcome, AdmissionOutcome::Refused(refusal) if matches!(refusal.cause,
                    ModelRefusalCause::FrameFieldWriteOutsideGrant { ref object, ref field }
                    if object == "a" && *field == DeclarationKey::fixture("Box/all")))
                );
                assert_eq!(frame_meter.admission_count(), 1);
            }
        }
    }

    fn node(name: &str) -> NodeKey {
        node_key("fixture", vec![PathSegment::Text(name.to_owned())], 0).expect("node key")
    }

    fn sequence(element: ValueType, members: Vec<Value>) -> Value {
        collection(CollectionKind::Sequence, element, members)
    }

    fn text(profile: TextProfile, spelling: &str) -> Value {
        let (bounds, storage) = context();
        let text_type = TextType::new(0, 16, profile).expect("text bounds");
        let payload =
            TextPayload::construct(spelling, None, &bounds, &storage).expect("a test payload");
        Value::Text(
            completed(admit_text(&payload, &text_type, &bounds, &storage)).expect("text admits"),
        )
    }

    fn equal(left: &Value, right: &Value) -> bool {
        let (bounds, storage) = context();
        elements_equal(left, right, &bounds, &storage).expect("the kernel completes the comparison")
    }

    fn collection_kind_mismatch() -> filament_exact::Stop {
        filament_exact::Stop::Semantic(filament_exact::SemanticStop::Refused(
            filament_exact::Refusal::CheckedInvariant {
                cause: filament_exact::CheckedInvariantCause::CollectionKindMismatch,
            },
        ))
    }

    fn object_type() -> EffectiveId {
        let (bounds, storage) = context();
        let original =
            OriginalDeclarationKey::construct("fixture".into(), "Type".into(), &bounds, &storage)
                .expect("a test declaration");
        EffectiveId::construct(None, original, &bounds, &storage).expect("a test type")
    }

    fn universe() -> UniverseId {
        let (bounds, storage) = context();
        UniverseId::construct(node("Root"), &bounds, &storage).expect("a test universe")
    }

    /// FR-106-AC-91: two pairs of references whose names join to the same
    /// text are distinct elements, and an equal pair is equal.
    #[test]
    #[trace("FR-106-AC-91")]
    fn pairs_of_references_with_joining_names_are_distinct() {
        let universe = universe();
        let object_type = object_type();
        let pair = |first: &str, second: &str| {
            sequence(
                ValueType::Reference(object_type.clone()),
                vec![
                    reference(first, &universe, &object_type),
                    reference(second, &universe, &object_type),
                ],
            )
        };
        assert!(!equal(&pair("a,ref:b", "c"), &pair("a", "b,ref:c")));
        assert!(equal(&pair("a", "b"), &pair("a", "b")));
    }

    /// FR-106-AC-91: equal Decimals in different representations are one
    /// value; unequal Decimals are not.
    #[test]
    #[trace("FR-106-AC-91")]
    fn decimal_elements_are_compared_by_mathematical_value() {
        assert!(equal(&decimal(150, 2), &decimal(15, 1)));
        assert!(!equal(&decimal(150, 2), &decimal(16, 1)));
    }

    /// A deliberately inconsistent typed pair exercises the invariant-fault
    /// route, not admission of a valid language value pair.
    #[test]
    #[trace("FR-106-AC-91")]
    fn comparison_fault_for_sequence_and_bag_preserves_its_classification() {
        let members = || vec![integer(1), integer(2)];
        let bag = collection(CollectionKind::Bag, ValueType::Integer, members());
        let sequence = sequence(ValueType::Integer, members());
        let (bounds, storage) = context();
        assert_eq!(
            elements_equal(&sequence, &bag, &bounds, &storage),
            Err(collection_kind_mismatch())
        );
    }

    /// A deliberately inconsistent collection-kind fixture tests propagation
    /// after a kernel invariant failure; ordinary unequal integers still refuse.
    #[test]
    #[trace("FR-106-AC-91", "FR-106-AC-93")]
    fn comparison_fault_reaches_binding_without_becoming_a_subset_refusal() {
        let view = binding_view(ValueType::Integer);
        let sequence = sequence(ValueType::Integer, vec![integer(1)]);
        let bag = collection(CollectionKind::Bag, ValueType::Integer, vec![integer(1)]);
        let member = PopulationMember {
            object: "a".to_owned(),
            type_identity: DeclarationKey::fixture("Box"),
            field_values: vec![
                crate::model::population::MemberFieldValues {
                    field: DeclarationKey::fixture("Box/all"),
                    values: vec![sequence],
                },
                crate::model::population::MemberFieldValues {
                    field: DeclarationKey::fixture("Box/some"),
                    values: vec![bag],
                },
            ],
        };
        match binding_attempt(&view, vec![member], 2) {
            AdmissionOutcome::Fault(fault) => assert_eq!(
                fault,
                filament_semantic_value::catalog::InternalFault::new(
                    "observation-admission",
                    "subset-element-comparison"
                )
            ),
            other => panic!("expected original comparison fault: {other:?}"),
        }
        assert_subset_refusal(
            binding_attempt(&view, vec![binding_member("a", integer(1), integer(2))], 2),
            "a",
        );
    }

    /// The comparator's original error ends the decision before any write
    /// charge. A completed inequality instead charges and refuses the write.
    #[test]
    #[trace("FSpec-FR-046-AC-3")]
    fn comparison_fault_reaches_frame_before_a_write_charge() {
        use crate::model::population::{decide_frame, FrameDecision, FrameObject, FrameStop};
        let view = binding_view(ValueType::Integer);
        let effect = filament_checked::model::domain_package::OperationEffect::default();
        let frame = FrameDecision {
            index: view.model_index(),
            ancestor_steps: u64::MAX,
            effect: &effect,
            declared_created: &[],
            declared_deleted: &[],
            receiver: None,
            arguments: &[],
        };
        let object = |value| FrameObject {
            object: "a",
            type_identity: DeclarationKey::fixture("Box"),
            fields: [(DeclarationKey::fixture("Box/all"), value)]
                .into_iter()
                .collect(),
        };
        let original = filament_semantic_value::catalog::InternalFault::new(
            "comparison-fixture",
            "original-failure",
        );
        let mut charges = Vec::new();
        let failure = decide_frame(
            &frame,
            &[object(1)],
            &[object(2)],
            |_, _, _| Err(original.clone()),
            &mut |charge| {
                charges.push(charge);
                Ok(())
            },
        );
        assert!(matches!(failure, Err(FrameStop::Denied(error)) if error == original));
        assert!(charges.is_empty());
        let refusal = decide_frame(
            &frame,
            &[object(1)],
            &[object(2)],
            |_, left, right| {
                Ok::<_, filament_semantic_value::catalog::InternalFault>(left == right)
            },
            &mut |charge| {
                charges.push(charge);
                Ok(())
            },
        );
        assert!(
            matches!(refusal, Err(FrameStop::Refused(refusal)) if matches!(refusal.cause,
            ModelRefusalCause::FrameFieldWriteOutsideGrant { .. }))
        );
        assert_eq!(charges, [crate::model::population::FrameCharge::Write]);
    }

    /// FR-106-AC-91: a nested sequence is compared in order.
    #[test]
    #[trace("FR-106-AC-91")]
    fn a_nested_sequence_is_compared_in_order() {
        let nested =
            |first, second| sequence(ValueType::Integer, vec![integer(first), integer(second)]);
        assert!(equal(&nested(1, 2), &nested(1, 2)));
        assert!(!equal(&nested(1, 2), &nested(2, 1)));
    }

    /// FR-106-AC-91: equal slots under distinct record declarations are
    /// unequal, and under one declaration are equal.
    #[test]
    #[trace("FR-106-AC-91")]
    fn records_with_equal_slots_differ_by_declaration() {
        let record = |declaration: &str| {
            record(
                node(declaration),
                vec![
                    FieldValue::Present(integer(1)),
                    FieldValue::Present(integer(2)),
                ],
            )
        };
        assert!(equal(&record("Left"), &record("Left")));
        assert!(!equal(&record("Left"), &record("Right")));
    }

    /// FR-106-AC-91: a recursive union nested past any fixed ceiling is
    /// compared without recursion, and a difference at the bottom is found.
    #[test]
    #[trace("FR-106-AC-91")]
    fn a_deeply_nested_recursive_value_is_compared_without_a_depth_ceiling() {
        let (bounds, storage) = context();
        let member = |case: &str| {
            UnionMember::construct(node("List"), case.to_owned(), &bounds, &storage)
                .expect("member")
        };
        let union = |case: &str, payload| {
            completed(UnionValue::construct_admitted(
                member(case),
                payload,
                &bounds,
                &storage,
            ))
            .expect("a test union value")
        };
        let list = |bottom: i64| {
            let mut value = union("Nil", vec![integer(bottom)]);
            for depth in 0..1000 {
                value = union("Cons", vec![integer(depth), value]);
            }
            value
        };
        assert!(equal(&list(7), &list(7)));
        assert!(!equal(&list(7), &list(8)));
    }

    /// FR-106-AC-91: NFC text is compared by its retained form, so U+00E9 is
    /// U+0065 U+0301; the unicode-scalars profile is not normalized, and a
    /// different member is unequal.
    #[test]
    #[trace("FR-106-AC-91")]
    fn text_is_compared_by_profile() {
        let composed = "\u{e9}";
        let decomposed = "e\u{301}";
        assert!(equal(
            &text(TextProfile::Nfc, composed),
            &text(TextProfile::Nfc, decomposed)
        ));
        assert!(!equal(
            &text(TextProfile::UnicodeScalars, composed),
            &text(TextProfile::UnicodeScalars, decomposed)
        ));
        assert!(!equal(
            &text(TextProfile::Nfc, composed),
            &text(TextProfile::Nfc, "f")
        ));
    }

    fn reference(name: &str, universe: &UniverseId, object_type: &EffectiveId) -> Value {
        let (bounds, storage) = context();
        let object =
            ObjectId::construct(name.to_owned(), &bounds, &storage).expect("nonempty identity");
        Value::Reference(
            ObjectReference::construct(
                universe.clone(),
                object_type.clone(),
                object,
                &bounds,
                &storage,
            )
            .expect("a test reference"),
        )
    }

    /// FR-106-AC-8: nested map value references follow FSpec FR-144's
    /// mathematical Int and Decimal key order (9 before 10).
    #[test]
    #[trace("FR-106-AC-8")]
    fn map_references_follow_canonical_key_order() {
        let (bounds, storage) = context();
        let universe = universe();
        let object_type = object_type();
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
            &bounds,
            &storage,
        )
        .expect("distinct integer keys admit");
        let integer_references = references(&FieldValue::Present(integer_map), &bounds, &storage)
            .expect("walk integer map references");
        assert_eq!(integer_references, ["value-9", "value-10"]);

        let decimal_map_type = MapType::new(
            ValueType::Decimal(
                DecimalType::from_bounds(
                    Integer::zero(),
                    Integer::from(20_i64),
                    0,
                    0,
                    RoundingMode::Exact,
                    &bounds,
                    &storage,
                )
                .expect("the bounds are admitted")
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
                    decimal(10, 0),
                    reference("value-10", &universe, &object_type),
                ),
                (decimal(9, 0), reference("value-9", &universe, &object_type)),
            ],
            &bounds,
            &storage,
        )
        .expect("distinct decimal keys admit");
        let decimal_references = references(&FieldValue::Present(decimal_map), &bounds, &storage)
            .expect("walk decimal map references");
        assert_eq!(decimal_references, ["value-9", "value-10"]);
    }
}
