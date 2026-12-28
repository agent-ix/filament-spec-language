// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked replay of exact native values through the snapshot owners.

use std::collections::BTreeMap;
use std::mem::size_of;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    Bounds, FieldValue, LimitKind, Needed, ObjectReference, PhysicalStop, PopulationId, Stop,
    StorageBudget, UniverseId, Value,
};
use filament_semantic_value::object_closure::{
    ObjectClosure, ObjectClosureCause, ObjectClosureError,
};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::eval_storage::{LeasedVec, BUILDER_BYTES_SETTING};
use fsl_foundation::exec::StorageOwner;
use ix_trace_rs::implements;

use crate::model::key::PopulationKey;
use crate::model::object_environment::{
    ObjectEnvironment, ReferenceOccurrence, ReferenceOriginProjectionError, ReferenceOrigins,
};
use crate::model::state::StateModel;

use super::relationships::{self, Listed};
use super::{
    admission_record, incomplete, refuse, AdmissionFailure, AdmissionRecordExt,
    EnvironmentRelationship, Observation, PathStep,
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

/// The actual population selected for one native field reference.
#[derive(Clone, Copy, Debug)]
pub struct NativeFieldReference<'a> {
    /// The object whose effective field holds the reference.
    pub owner: &'a ObjectReference,
    /// The listed population in which this occurrence of the object is read.
    pub holder_population: &'a PopulationId,
    /// The original declaration key of that field.
    pub field: &'a DeclarationKey,
    /// The exact typed path to the reference, or to the map for a map key.
    pub path: &'a [PathStep],
    /// The retained map entry position for a reference used as a map key.
    pub map_key: Option<usize>,
    /// The population whose declaration validates the reference.
    pub population: &'a PopulationId,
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
    supplied_origins: &[NativeFieldReference<'_>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Observation, AdmissionFailure> {
    bounds.poll()?;
    let facts = super::observation_facts(model, &model.views, &model.types, bounds, storage)?;
    let types = model.type_environment();
    let scope = &original.environment;
    let mut rows = Vec::new();
    let row_storage = reserve(&mut rows, candidate.objects.len(), storage)?;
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
        summary_bytes += supplied.members.len() as u128
            * (size_of::<ObjectReference>() + size_of::<(&str, ObjectReference)>()) as u128;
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
        if listed.contains_key(name.as_str()) {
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
                    .insert(reference.object().as_str(), reference.clone())
                    .is_some()
            {
                return Err(invalid("wrong-object-membership"));
            }
            ordered.push(reference.clone());
        }
        sizes.insert(key.clone(), active);
        members.insert(key.clone(), ordered);
        completeness.insert(key, supplied.complete);
        listed.insert(name.as_str(), local);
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
    let mut tolerated = LeasedVec::new(&owner)?;
    let mut field_origins = LeasedVec::new(&owner)?;
    let mut attached = 0usize;
    let custody = CandidateReferences {
        model,
        original: scope,
        listed: &listed,
        completeness: &completeness,
        bounds,
        storage,
    };
    for holder in candidate.populations {
        let holder_name = population_name(scope, holder.population)?;
        for object in candidate.objects {
            bounds.poll()?;
            if holder.members.binary_search(&object.reference).is_err() {
                continue;
            }
            for (position, field) in object.attributes.iter().enumerate() {
                bounds.poll()?;
                let FieldValue::Present(value) = field.value else {
                    continue;
                };
                let mut attributed = LeasedVec::new(&owner)?;
                let mut occurrences = Vec::new();
                let mut dependency = |target: &PopulationId| {
                    bounds.poll()?;
                    edges.push((holder_name, population_name(scope, target)?))?;
                    Ok(())
                };
                for claim in supplied_origins {
                    bounds.poll()?;
                    if claim.owner != object.reference
                        || claim.holder_population != holder.population
                        || claim.field != field.declaration
                    {
                        continue;
                    }
                    let reference = custody.reference_at(value, claim)?;
                    let present = custody.qualify(reference, claim.population)?;
                    if attributed.as_slice().iter().any(
                        |(_, old): &(&ObjectReference, &NativeFieldReference<'_>)| {
                            old.path == claim.path && old.map_key == claim.map_key
                        },
                    ) {
                        return Err(invalid("duplicate-field-reference"));
                    }
                    attributed.push((reference, claim))?;
                    attached += 1;
                    dependency(claim.population)?;
                    if !present {
                        tolerated.push(reference.clone())?;
                    }
                    if claim.map_key.is_none() {
                        occurrences
                            .try_reserve_exact(1)
                            .map_err(|_| allocation_for::<ReferenceOccurrence>(1))?;
                        occurrences.push(ReferenceOccurrence {
                            path: own_path(claim.path, bounds, &mut summary_storage)?,
                            population: claim.population.node().clone(),
                        });
                    }
                }
                if !occurrences.is_empty() {
                    let origins =
                        ReferenceOrigins::try_from_occurrences_with(occurrences, bounds, storage)
                            .map_err(origin_failure)?;
                    let attributes = types
                        .attributes(object.reference.object_type().clone())
                        .ok_or_else(|| invalid("wrong-object-type"))?;
                    let attribute = attributes
                        .iter()
                        .nth(position)
                        .ok_or_else(|| invalid("wrong-field-owner"))?;
                    let field_name = origin_text(attribute.field().name(), &mut summary_storage)?;
                    let object_key =
                        origin_text(object.reference.object().as_str(), &mut summary_storage)?;
                    let field = filament_semantic_value::declaration::FieldRef::new(
                        attribute.owner().checked_copy(bounds, storage)?,
                        field_name,
                    );
                    field_origins.push((
                        holder.population.node().clone(),
                        object_key,
                        field,
                        origins,
                    ))?;
                }
                check_field_references(
                    value,
                    candidate.populations,
                    &mut pending,
                    bounds,
                    |reference| {
                        if let Some(index) = attributed
                            .as_slice()
                            .iter()
                            .position(|(seen, _)| *seen == reference)
                        {
                            let last = attributed.len() - 1;
                            attributed.as_mut_slice().swap(index, last);
                            attributed.pop();
                            return true;
                        }
                        false
                    },
                    dependency,
                    |universe, text, legacy| {
                        custody.admit_clock(universe, text)?;
                        if let Some(reference) = legacy {
                            tolerated.push(reference.clone())?;
                        }
                        Ok(())
                    },
                )?;
                if !attributed.is_empty() {
                    return Err(invalid("unvisited-field-reference"));
                }
            }
        }
    }
    if attached != supplied_origins.len() {
        return Err(invalid("unvisited-field-reference"));
    }
    let closure = ObjectClosure::new(types, rows, tolerated.as_slice(), bounds, storage).map_err(
        |error| match error {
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
        },
    )?;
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
    // The semantic owner consumes the attribute rows to build another
    // representation of the same named slots. Keep the admitted slot and
    // object charges for the lifetime of that exact candidate environment.
    summary_storage.merge(row_storage).map_err(|_| capacity())?;
    summary_storage
        .merge(object_slots)
        .map_err(|_| capacity())?;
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
        .with_field_reference_origins(field_origins.into_vec())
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
    mut attributed: impl FnMut(&ObjectReference) -> bool,
    mut visit: impl FnMut(&PopulationId) -> Result<(), AdmissionFailure>,
    mut clock: impl FnMut(&UniverseId, &str, Option<&ObjectReference>) -> Result<(), AdmissionFailure>,
) -> Result<(), AdmissionFailure> {
    pending.push(value)?;
    while let Some(value) = pending.pop() {
        bounds.poll()?;
        match value {
            Value::Reference(reference) => {
                if crate::model::clock_reference::is_clock_type(reference.object_type()) {
                    clock(
                        reference.universe(),
                        reference.object().as_str(),
                        Some(reference),
                    )?;
                    continue;
                }
                if attributed(reference) {
                    continue;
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
                let holder = holder.ok_or_else(|| {
                    if populations.iter().any(|population| !population.complete) {
                        unavailable("field-reference-population")
                    } else {
                        dangling(reference.object().as_str())
                    }
                })?;
                visit(holder)?;
            }
            Value::ClockReference(place) => clock(place.universe(), place.text(), None)?,
            Value::Population(_) => return Err(invalid("nested-population-binding")),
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

struct CandidateReferences<'a> {
    model: &'a StateModel,
    original: &'a ObjectEnvironment,
    listed: &'a Listed<&'a str>,
    completeness: &'a BTreeMap<PopulationKey, bool>,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl CandidateReferences<'_> {
    fn reference_at<'a>(
        &self,
        mut value: &'a Value,
        claim: &NativeFieldReference<'_>,
    ) -> Result<&'a ObjectReference, AdmissionFailure> {
        let types = self.model.type_environment();
        for step in claim.path {
            self.bounds.poll()?;
            let next = match (step, value) {
                (PathStep::OptionValue, Value::Option(option)) => option.payload(),
                (PathStep::Index(index), Value::Collection(collection)) => {
                    collection.elements().get(*index)
                }
                (PathStep::Index(index), Value::Map(map)) => {
                    map.entries().get(*index).map(|(_, value)| value)
                }
                (PathStep::Index(index), Value::Union(union)) => union.payload().get(*index),
                (step, Value::Composite(composite)) => {
                    use filament_semantic_value::declaration::CompositeShape;
                    let shape = types
                        .composite(composite.declaration(), self.bounds, self.storage)?
                        .map(|declaration| declaration.shape());
                    let position = match (step, shape) {
                        (PathStep::Field(name), Some(CompositeShape::Record(fields))) => {
                            fields.iter().position(|field| field.name() == name)
                        }
                        (PathStep::Index(index), Some(CompositeShape::Tuple(_))) => Some(*index),
                        _ => None,
                    };
                    position.and_then(|index| match composite.slots().get(index) {
                        Some(FieldValue::Present(value)) => Some(value),
                        _ => None,
                    })
                }
                _ => None,
            };
            value = next.ok_or_else(|| invalid("field-reference-path"))?;
        }
        if let Some(index) = claim.map_key {
            let Value::Map(map) = value else {
                return Err(invalid("field-reference-map-key"));
            };
            value = map
                .entries()
                .get(index)
                .map(|(key, _)| key)
                .ok_or_else(|| invalid("field-reference-map-key"))?;
        }
        match value {
            Value::Reference(reference)
                if !crate::model::clock_reference::is_clock_type(reference.object_type()) =>
            {
                Ok(reference)
            }
            _ => Err(invalid("field-reference-path")),
        }
    }

    fn qualify(
        &self,
        reference: &ObjectReference,
        population: &PopulationId,
    ) -> Result<bool, AdmissionFailure> {
        let binding = self
            .original
            .population_provenance(population.node())
            .ok_or_else(|| invalid("wrong-field-reference-population"))?;
        let name = &binding.declaration().node;
        let members = self
            .listed
            .get(name.as_str())
            .ok_or_else(|| unavailable("field-reference-population"))?;
        for (member, universe) in binding.member_types() {
            self.bounds.poll()?;
            if reference.universe() != universe
                || !self.model.type_environment().conforms(
                    reference.object_type(),
                    member,
                    self.bounds,
                    self.storage,
                )?
            {
                continue;
            }
            if let Some(found) = members.get(reference.object().as_str()) {
                return if found == reference {
                    Ok(true)
                } else {
                    Err(invalid("field-reference-type"))
                };
            }
            let complete = self.completeness.get(name.as_str()).copied();
            return match complete {
                Some(false) => Ok(false),
                Some(true) => Err(dangling(reference.object().as_str())),
                None => Err(unavailable("field-reference-population")),
            };
        }
        Err(invalid("wrong-field-reference-population"))
    }

    #[implements("FR-106-AC-72", "FR-106-AC-73", "FSpec-FR-840-AC-6")]
    fn admit_clock(&self, universe: &UniverseId, text: &str) -> Result<(), AdmissionFailure> {
        use crate::model::clock_reference::identity::{IdentityError, PlaceIdentity};
        use crate::model::clock_reference::{
            has_valid_selectors, is_declared_owner_scope, is_declared_template,
        };
        use super::helpers::{object_reference_with_universe, recover_clock_owner};

        let bounds = self.bounds;
        let storage = self.storage;
        let ceiling =
            filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes;
        let identity = PlaceIdentity::decode_with_budget(
            text,
            filament_canonical::Limits::new(ceiling),
            bounds,
            storage,
        )
        .map_err(|error| match error {
            IdentityError::Stopped(stop) => stop.into(),
            _ => invalid("clock-identity"),
        })?;
        let table = self
            .model
            .views
            .iter()
            .find_map(|view| view.clock_declarations.as_ref())
            .ok_or_else(|| unavailable("clock-declaration-table"))?;
        let source = table.source_declarations();
        for population in self.original.retained_population_provenance() {
            bounds.poll()?;
            let scope = source
                .population_scope_with(
                    population.declaration(),
                    Some(population.node()),
                    bounds,
                    storage,
                )?
                .map_err(AdmissionFailure::Fault)?;
            if scope != identity.population {
                continue;
            }
            let name = &population.declaration().node;
            let listed_owner = self
                .listed
                .get(name.as_str())
                .and_then(|objects| objects.get(identity.owner.as_str()));
            let recovered;
            let owner = match listed_owner {
                Some(owner) => owner,
                None => {
                    let complete = self.completeness.get(name.as_str()).copied();
                    match complete {
                        Some(true) => return Err(dangling(&identity.owner)),
                        None => return Err(unavailable("clock-owner")),
                        Some(false) => {}
                    }
                    let key_bytes = u64::try_from(identity.owner.len()).map_err(|_| capacity())?;
                    let _key_storage = storage.reserve(key_bytes)?;
                    let candidates = population.member_types().iter().map(|(member, universe)| {
                        Some(object_reference_with_universe(
                            member.clone(),
                            &identity.owner,
                            universe.clone(),
                            bounds,
                            storage,
                        ))
                    });
                    recovered = recover_clock_owner(candidates, bounds)?
                        .ok_or_else(|| invalid("clock-place-declaration"))?;
                    &recovered
                }
            };
            let types = self.model.type_environment();
            if universe != owner.universe()
                || !is_declared_owner_scope(
                    &identity.template.scope,
                    owner,
                    table,
                    types,
                    bounds,
                    storage,
                )?
            {
                return Err(invalid("clock-place-declaration"));
            }
            if !is_declared_template(&identity, &scope, owner, table, types, bounds, storage)? {
                return Err(dangling(&identity.owner));
            }
            if !has_valid_selectors(&identity) {
                return Err(invalid("clock-place-selector"));
            }
            return Ok(());
        }
        Err(invalid("clock-population-declaration"))
    }
}

fn origin_text(text: &str, storage: &mut filament_exact::StorageLease) -> Result<String, Stop> {
    // The origin index retains this text both as a lookup key and in the
    // occurrence locus. Admit both copies before constructing either.
    let bytes = u64::try_from(2 * text.len() as u128).map_err(|_| capacity())?;
    storage.resize(storage.bytes().checked_add(bytes).ok_or_else(capacity)?)?;
    let mut owned = String::new();
    owned.try_reserve_exact(text.len()).map_err(|_| allocation_for::<u8>(text.len()))?;
    owned.push_str(text);
    Ok(owned)
}

fn own_path(
    path: &[PathStep],
    bounds: &Bounds,
    storage: &mut filament_exact::StorageLease,
) -> Result<Vec<PathStep>, Stop> {
    let mut amount = path.len() as u128 * size_of::<PathStep>() as u128;
    amount += size_of::<ReferenceOccurrence>() as u128;
    for step in path {
        bounds.poll()?;
        if let PathStep::Field(name) = step {
            amount += name.len() as u128;
        }
    }
    let bytes = u64::try_from(amount).map_err(|_| capacity())?;
    storage.resize(storage.bytes().checked_add(bytes).ok_or_else(capacity)?)?;
    let mut held = Vec::new();
    held.try_reserve_exact(path.len())
        .map_err(|_| allocation_for::<PathStep>(path.len()))?;
    for step in path {
        bounds.poll()?;
        let copied = match step {
            PathStep::Field(name) => {
                let mut owned = String::new();
                owned
                    .try_reserve_exact(name.len())
                    .map_err(|_| allocation_for::<u8>(name.len()))?;
                owned.push_str(name);
                PathStep::Field(owned)
            }
            PathStep::OptionValue => PathStep::OptionValue,
            PathStep::Index(index) => PathStep::Index(*index),
        };
        held.push(copied);
    }
    Ok(held)
}

fn origin_failure(error: ReferenceOriginProjectionError) -> AdmissionFailure {
    match error {
        ReferenceOriginProjectionError::Stopped(stop) => stop.into(),
        ReferenceOriginProjectionError::Allocation { requested } => {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: requested,
            })
            .into()
        }
        ReferenceOriginProjectionError::SizeOverflow => capacity().into(),
        _ => invalid("field-reference-path"),
    }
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

fn dangling(object: &str) -> AdmissionFailure {
    refuse(
        admission_record(
            Code::DanglingReference,
            "absent-target-in-complete-population",
        )
        .with("object", object),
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
