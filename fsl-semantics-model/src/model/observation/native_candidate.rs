// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked replay of exact native values through the snapshot owners.

use std::collections::BTreeMap;
use std::mem::size_of;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    Bounds, FieldValue, LimitKind, Needed, ObjectReference, PhysicalStop, PopulationId, Stop,
    StorageBudget, Value,
};
use filament_semantic_value::object_closure::{
    ObjectClosure, ObjectClosureCause, ObjectClosureError,
};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::eval_storage::{LeasedVec, BUILDER_BYTES_SETTING};
use fsl_foundation::exec::StorageOwner;
use ix_trace_rs::implements;

use crate::model::key::PopulationKey;
use crate::model::object_environment::ObjectEnvironment;
use crate::model::state::StateModel;

use super::relationships::{self, Listed};
use super::{
    admission_record, incomplete, refuse, AdmissionFailure, AdmissionRecordExt,
    EnvironmentRelationship, Observation,
};

/// A native candidate's one unique typed row for an object. Several population
/// memberships can refer to this row, sharing its exact attributes.
#[derive(Clone, Copy, Debug)]
pub struct NativeSnapshotObject<'a> {
    /// The object's original reference components.
    pub reference: &'a ObjectReference,
    /// Effective fields, named by their admitted declaration, in slot order.
    pub attributes: &'a [NativeSnapshotField<'a>],
}

/// One effective field slot and its candidate value.
#[derive(Clone, Copy, Debug)]
pub struct NativeSnapshotField<'a> {
    /// The field's effective declaration, including its original owner.
    pub declaration: &'a DeclarationKey,
    /// The exact present, absent or null slot.
    pub value: &'a FieldValue,
}

/// The candidate's live members of one listed population.
#[derive(Clone, Copy, Debug)]
pub struct NativeSnapshotPopulation<'a> {
    /// The original population identity.
    pub population: &'a PopulationId,
    /// Whether the listed members are complete.
    pub complete: bool,
    /// Object identities in ascending reference order.
    pub members: &'a [&'a ObjectReference],
}

/// Reconstructed typed rows of an alternate observation.
#[derive(Clone, Copy, Debug)]
pub struct NativeSnapshotCandidate<'a> {
    /// Every supplied live object, each with its fields exactly once.
    pub objects: &'a [NativeSnapshotObject<'a>],
    /// The listed populations. An omitted population remains unlisted.
    pub populations: &'a [NativeSnapshotPopulation<'a>],
    /// Listed relationships with their explicit endpoint populations.
    pub relationships: &'a [EnvironmentRelationship<'a>],
}

/// Admit exact native values against the prepared model's object closure and
/// relationship owners. This uses the same declarations, identity checks and
/// extent intake that give document observations their authority.
///
/// # Errors
/// Invalid native rows refuse at admission. Inputs requiring clock or
/// unresolved-reference provenance that this route cannot authenticate are
/// incomplete. Caller limits and cancellation remain stops.
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6", "FR-120-AC-29")]
pub fn admit_native_snapshot(
    model: &StateModel,
    original: &Observation,
    candidate: NativeSnapshotCandidate<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Observation, AdmissionFailure> {
    bounds.poll()?;
    let facts = super::observation_facts(model, &model.views, &model.types, bounds, storage)?;
    let types = model.type_environment();
    let scope = &original.environment;
    let mut rows = Vec::new();
    let _rows = reserve(&mut rows, candidate.objects.len(), storage)?;
    let mut listed = Listed::new();
    let mut sizes = BTreeMap::new();
    let mut members = BTreeMap::new();
    let mut completeness = BTreeMap::new();
    let mut object_slots = storage.reserve(0)?;
    let counts = candidate.populations.len() as u128 + candidate.objects.len() as u128;
    bounds.check(
        LimitKind::ValueOccurrences,
        u64::try_from(counts).map_err(|_| capacity())?,
    )?;
    let mut summary_bytes = counts * size_of::<(PopulationKey, Vec<ObjectReference>)>() as u128;
    for supplied in candidate.populations {
        bounds.poll()?;
        let binding = scope
            .population_provenance(supplied.population.node())
            .ok_or_else(|| invalid("wrong-population-binding"))?;
        let name = &binding.declaration().node;
        let amount = u64::try_from(supplied.members.len()).map_err(|_| capacity())?;
        if model
            .population_domain_for_declaration(binding.declaration())
            .and_then(|domain| domain.maximum())
            .is_some_and(|maximum| amount > maximum)
        {
            return Err(invalid("population-cardinality"));
        }
        summary_bytes += supplied.members.len() as u128 * size_of::<ObjectReference>() as u128;
        summary_bytes += 4 * name.len() as u128;
    }
    let mut summary_storage =
        storage.reserve(u64::try_from(summary_bytes).map_err(|_| capacity())?)?;
    for supplied in candidate.populations {
        bounds.poll()?;
        let binding = scope
            .population_provenance(supplied.population.node())
            .ok_or_else(|| invalid("wrong-population-binding"))?;
        let name = &binding.declaration().node;
        if listed.contains_key(name) {
            return Err(invalid("conflicting-identity"));
        }
        let key = PopulationKey::decode(name.clone());
        let mut local = BTreeMap::new();
        let mut ordered = Vec::new();
        let active = u64::try_from(supplied.members.len()).map_err(|_| capacity())?;
        ordered
            .try_reserve_exact(supplied.members.len())
            .map_err(|_| allocation_for::<ObjectReference>(supplied.members.len()))?;
        for &reference in supplied.members {
            bounds.poll()?;
            if ordered.last().is_some_and(|previous| previous >= reference) {
                return Err(invalid("conflicting-identity"));
            }
            let mut fits = false;
            for (member, universe) in binding.member_types() {
                bounds.poll()?;
                if universe == reference.universe()
                    && types.conforms(reference.object_type(), member, bounds, storage)?
                {
                    fits = true;
                    break;
                }
            }
            if !fits
                || local
                    .insert(reference.object().as_str().to_owned(), reference.clone())
                    .is_some()
            {
                return Err(invalid("wrong-object-membership"));
            }
            ordered.push(reference.clone());
        }
        sizes.insert(key.clone(), active);
        members.insert(key.clone(), ordered);
        completeness.insert(key, supplied.complete);
        listed.insert(name.clone(), local);
    }
    let mut object_keys = BTreeMap::new();
    for supplied in candidate.objects {
        bounds.poll()?;
        let reference = supplied.reference;
        let mut is_listed = false;
        for members in listed.values() {
            bounds.poll()?;
            if members.get(reference.object().as_str()) == Some(reference) {
                is_listed = true;
                break;
            }
        }
        if !is_listed {
            return Err(invalid("unlisted-object"));
        }
        if object_keys
            .insert((reference.universe(), reference.object()), ())
            .is_some()
        {
            return Err(invalid("conflicting-identity"));
        }
        let declaration = model
            .declaration_key_with_work(reference.object_type(), &mut |_| bounds.poll())?
            .ok_or_else(|| invalid("wrong-object-type"))?;
        let expected = facts
            .object_type(declaration)
            .ok_or_else(|| invalid("wrong-object-type"))?;
        if model.is_abstract(declaration)
            || &expected.effective != reference.object_type()
            || &expected.universe != reference.universe()
            || expected.fields.len() != supplied.attributes.len()
        {
            return Err(invalid("wrong-object-type-or-fields"));
        }
        let mut fields = Vec::new();
        let slots = reserve(&mut fields, expected.fields.len(), storage)?;
        object_slots.merge(slots).map_err(|_| capacity())?;
        for (field, provided) in expected.fields.iter().zip(supplied.attributes) {
            bounds.poll()?;
            if &field.key != provided.declaration {
                return Err(invalid("wrong-field-owner"));
            }
            let value = match provided.value {
                FieldValue::Absent => FieldValue::Absent,
                FieldValue::Null => FieldValue::Null,
                FieldValue::Present(value) => {
                    FieldValue::Present(value.checked_copy(bounds, storage)?)
                }
            };
            fields.push((field.name.as_str(), value));
        }
        rows.push((reference.clone(), fields));
    }
    let owner = StorageOwner::new(storage.clone(), BUILDER_BYTES_SETTING);
    let mut edges = LeasedVec::new(&owner)?;
    let mut pending = LeasedVec::new(&owner)?;
    for object in candidate.objects {
        for field in object.attributes {
            bounds.poll()?;
            if let FieldValue::Present(value) = field.value {
                check_field_references(
                    value,
                    candidate.populations,
                    &mut pending,
                    bounds,
                    |target| {
                        for source in candidate.populations {
                            bounds.poll()?;
                            if source.members.binary_search(&object.reference).is_ok() {
                                edges.push((
                                    population_name(scope, source.population)?,
                                    population_name(scope, target)?,
                                ))?;
                            }
                        }
                        Ok(())
                    },
                )?;
            }
        }
    }
    let closure =
        ObjectClosure::new(types, rows, &[], bounds, storage).map_err(|error| match error {
            ObjectClosureError::Stopped(stop) => AdmissionFailure::Stopped(stop),
            ObjectClosureError::Invalid(refusal) => match &refusal.cause {
                ObjectClosureCause::DanglingReference(_)
                    if completeness.values().any(|complete| !*complete) =>
                {
                    incomplete(admission_record(
                        Code::UnavailableObservation,
                        "incomplete-scope",
                    ))
                }
                ObjectClosureCause::DanglingReference(_) => {
                    super::document::map_environment_refusal(refusal)
                }
                _ => invalid("invalid-object-fields"),
            },
        })?;
    for population in members.values() {
        for reference in population {
            bounds.poll()?;
            if !closure.contains(reference) {
                return Err(invalid("missing-object-row"));
            }
        }
    }

    let extents = relationships::admit_native_candidate_extents(
        types,
        &facts,
        candidate.relationships,
        &listed,
        &completeness,
        bounds,
        storage,
    )?;
    for relationship in candidate.relationships {
        for instance in relationship.instances {
            bounds.poll()?;
            let [source, target] = instance.ends.map(|end| end.population);
            edges.push((source, target))?;
            edges.push((target, source))?;
        }
    }
    let dependency_closures =
        reference_closures(scope, edges.as_slice(), bounds, &mut summary_storage)?;
    let mut references = Vec::new();
    let reference_slots = reserve(&mut references, candidate.objects.len(), storage)?;
    summary_storage
        .merge(reference_slots)
        .map_err(|_| capacity())?;
    for (reference, _) in closure.iter() {
        bounds.poll()?;
        references.push(reference.clone());
    }
    let environment = ObjectEnvironment::new_with_budget(closure, bounds, storage)?
        .with_extents_with_budget(extents, bounds, storage)?
        .with_population_sizes_with_budget(sizes, bounds, storage)?
        .with_population_members_with_budget(members, bounds, storage)?
        .with_population_completeness_with_budget(completeness.clone(), bounds, storage)?
        .with_references(references)
        .with_original_population_provenance(scope)
        .with_population_reference_closures(dependency_closures)
        .with_native_snapshot_storage(summary_storage);
    Ok(Observation {
        identity: original.identity.clone(),
        populations: completeness,
        environment,
        out_of_range: Vec::new(),
    })
}

fn check_field_references<'a>(
    value: &'a Value,
    populations: &[NativeSnapshotPopulation<'_>],
    pending: &mut LeasedVec<&'a Value>,
    bounds: &Bounds,
    mut visit: impl FnMut(&PopulationId) -> Result<(), AdmissionFailure>,
) -> Result<(), AdmissionFailure> {
    pending.push(value)?;
    while let Some(value) = pending.pop() {
        bounds.poll()?;
        match value {
            Value::Reference(reference) => {
                if crate::model::clock_reference::is_clock_type(reference.object_type()) {
                    return Err(unavailable("clock-reference-provenance"));
                }
                let mut holder = None;
                for population in populations {
                    bounds.poll()?;
                    if population.members.binary_search(&reference).is_ok() {
                        if holder.replace(population.population).is_some() {
                            return Err(unavailable("field-reference-population"));
                        }
                    }
                }
                if let Some(holder) = holder {
                    visit(holder)?;
                }
            }
            Value::ClockReference(_) => return Err(unavailable("clock-reference-provenance")),
            Value::Population(_) => return Err(unavailable("nested-population-binding")),
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    pending.push(payload)?;
                }
            }
            Value::Collection(collection) => {
                for item in collection.elements().iter().rev() {
                    pending.push(item)?;
                }
            }
            Value::Composite(composite) => {
                for field in composite.slots().iter().rev() {
                    if let FieldValue::Present(value) = field {
                        pending.push(value)?;
                    }
                }
            }
            Value::Union(union) => {
                for item in union.payload().iter().rev() {
                    pending.push(item)?;
                }
            }
            Value::Map(map) => {
                for (key, value) in map.entries().iter().rev() {
                    pending.push(value)?;
                    pending.push(key)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn population_name<'a>(
    scope: &'a ObjectEnvironment,
    population: &PopulationId,
) -> Result<&'a str, AdmissionFailure> {
    scope
        .population_provenance(population.node())
        .map(|provenance| provenance.declaration().node.as_str())
        .ok_or_else(|| invalid("wrong-population-binding"))
}

fn reference_closures(
    scope: &ObjectEnvironment,
    edges: &[(&str, &str)],
    bounds: &Bounds,
    storage: &mut filament_exact::StorageLease,
) -> Result<BTreeMap<PopulationKey, Vec<PopulationKey>>, Stop> {
    fn own_name(
        text: &str,
        storage: &mut filament_exact::StorageLease,
    ) -> Result<PopulationKey, Stop> {
        let bytes = text.len().saturating_add(size_of::<PopulationKey>());
        let bytes = u64::try_from(bytes).map_err(|_| capacity())?;
        storage.resize(storage.bytes().checked_add(bytes).ok_or_else(capacity)?)?;
        let mut name = String::new();
        name.try_reserve_exact(text.len())
            .map_err(|_| allocation_for::<u8>(text.len()))?;
        name.push_str(text);
        Ok(PopulationKey::decode(name))
    }

    let mut closures = BTreeMap::new();
    for original in scope.retained_population_provenance() {
        bounds.poll()?;
        let name = &original.declaration().node;
        let root = own_name(name, storage)?;
        let mut seen = Vec::new();
        let mut add = |name: &str, seen: &mut Vec<PopulationKey>| -> Result<(), Stop> {
            let owned = own_name(name, storage)?;
            seen.try_reserve_exact(1)
                .map_err(|_| allocation_for::<PopulationKey>(1))?;
            seen.push(owned);
            Ok(())
        };
        add(name, &mut seen)?;
        let mut index = 0;
        while index < seen.len() {
            let at = index;
            index += 1;
            for &(source, target) in edges {
                bounds.poll()?;
                if source == seen[at].as_str() && !seen.iter().any(|key| key.as_str() == target) {
                    add(target, &mut seen)?;
                }
            }
        }
        closures.insert(root, seen);
    }
    Ok(closures)
}

fn invalid(cause: &'static str) -> AdmissionFailure {
    refuse(admission_record(Code::InvalidRuntimeInput, "invalid-value").with("what", cause))
}

fn unavailable(what: &'static str) -> AdmissionFailure {
    incomplete(
        admission_record(Code::UnavailableObservation, "incomplete-scope").with("what", what),
    )
}

pub(super) fn capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

fn allocation_for<T>(slots: usize) -> Stop {
    Stop::Physical(PhysicalStop::Allocation {
        requested_bytes: slots.saturating_mul(size_of::<T>()),
    })
}

pub(super) fn reserve<T>(
    values: &mut Vec<T>,
    slots: usize,
    storage: &StorageBudget,
) -> Result<filament_exact::StorageLease, Stop> {
    let bytes = slots.checked_mul(size_of::<T>()).ok_or_else(capacity)?;
    let lease = storage.reserve(u64::try_from(bytes).map_err(|_| capacity())?)?;
    values
        .try_reserve_exact(slots)
        .map_err(|_| allocation_for::<T>(slots))?;
    Ok(lease)
}
