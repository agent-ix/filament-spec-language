// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120's initial-state admission and state observation: the
//! implementation behind [`crate::model::state::StateModel`].

use super::{admission_record, AdmissionRecordExt};

pub(super) mod origins;

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{
    Bounds, EffectiveId, FieldValue, ObjectReference, Presence, StorageBudget, UniverseId, Value,
};
use filament_semantic_value::declaration::{EffectiveAttribute, TypeEnvironment};
use filament_semantic_value::object_closure::ObjectClosure;
use filament_semantic_value::relationship_extent::{RelationshipExtent, RelationshipInstance};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

use super::document::{admit_initial_populations, read_document, DocumentKind};
use super::helpers::{object_reference, object_reference_with_universe};
use super::relationships::{admit_supplied_extents, model_facts};
use super::{
    check_model_any, fault, refuse, view_of, AdmissionFailure, AnchorKind, DocumentRef, ModelView,
    Observation, ObservationLimits, ObservationPreparationError, SelectedAnchor,
};
use crate::model::key::PopulationKey;
use crate::model::object_environment::ObjectEnvironment;
use crate::model::state::{ModelState, StateField, StateObject};
use filament_checked::key::DeclarationKey;

/// `attribute`'s own declaration key: its owner's key with the field name
/// appended, the key FR-106 check 11 compares fields by.
pub(super) fn field_key(
    views: &[ModelView],
    attribute: EffectiveAttribute<'_>,
) -> Result<DeclarationKey, AdmissionFailure> {
    let owner = view_of(views, attribute.owner())
        .and_then(|view| view.declaration_key(attribute.owner()))
        .ok_or_else(|| fault("state-field-owner-unresolved"))?;
    Ok(field_key_of(owner, attribute))
}

/// The same original field key when the caller already resolved its owner.
pub(super) fn field_key_of(
    owner: &DeclarationKey,
    attribute: EffectiveAttribute<'_>,
) -> DeclarationKey {
    DeclarationKey {
        package: owner.package.clone(),
        node: format!("{}/{}", owner.node, attribute.field().name()),
    }
}

/// FR-120 "Initial states": FR-106 check 1, check 3 (`current`, anchored by
/// an `initialization`), check 4, and checks 6 to 8 with every listed
/// population required.
#[implements("FR-226-AC-9")]
pub(crate) fn admit_initial_state(
    views: &[ModelView],
    types: &TypeEnvironment,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    ancestor_steps: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
    admit_initial_state_with_origins(
        views,
        types,
        provision,
        selected,
        limits,
        ancestor_steps,
        bounds,
        storage,
    )
    .map(|(state, anchor, _)| (state, anchor))
}

#[implements("FR-226-AC-9")]
pub(crate) fn admit_initial_state_with_origins(
    views: &[ModelView],
    types: &TypeEnvironment,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    ancestor_steps: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<
    (
        ModelState,
        SelectedAnchor,
        crate::model::object_environment::ObjectEnvironment,
    ),
    AdmissionFailure,
> {
    admit_initial_state_scoped_with_origins(
        views,
        None,
        types,
        provision,
        selected,
        limits,
        ancestor_steps,
        bounds,
        storage,
    )
}

#[implements("FR-226-AC-9")]
pub(crate) fn admit_initial_state_scoped(
    views: &[ModelView],
    all_views: Option<&[ModelView]>,
    types: &TypeEnvironment,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    ancestor_steps: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
    admit_initial_state_scoped_with_origins(
        views,
        all_views,
        types,
        provision,
        selected,
        limits,
        ancestor_steps,
        bounds,
        storage,
    )
    .map(|(state, anchor, _)| (state, anchor))
}

#[implements("FR-226-AC-9")]
pub(crate) fn admit_initial_state_scoped_with_origins(
    views: &[ModelView],
    all_views: Option<&[ModelView]>,
    types: &TypeEnvironment,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    ancestor_steps: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<
    (
        ModelState,
        SelectedAnchor,
        crate::model::object_environment::ObjectEnvironment,
    ),
    AdmissionFailure,
> {
    admit_initial_state_scoped_with_clock_shapes(
        views,
        all_views,
        types,
        provision,
        selected,
        limits,
        ancestor_steps,
        &[],
        bounds,
        storage,
    )
}

#[implements("FR-106-AC-84", "FR-230-AC-67")]
pub(crate) fn admit_initial_state_scoped_with_clock_shapes(
    views: &[ModelView],
    all_views: Option<&[ModelView]>,
    types: &TypeEnvironment,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    ancestor_steps: u64,
    clock_shapes: &[super::ClockSnapshotShape<'_>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<
    (
        ModelState,
        SelectedAnchor,
        crate::model::object_environment::ObjectEnvironment,
    ),
    AdmissionFailure,
> {
    // Read and bound the original document before projecting any population.
    // Duplicate members and all original shape/byte charges remain visible.
    let mut read = read_document(DocumentKind::Snapshot, provision, selected, limits, views)?;
    let snapshot = read
        .as_snapshot()
        .ok_or_else(|| fault("expected-snapshot-document"))?;

    if snapshot.observation != super::document::ObservationRole::Current {
        return Err(refuse(admission_record(
            Code::WrongSnapshot,
            "wrong-observation",
        )));
    }
    let anchor = snapshot
        .anchor
        .as_ref()
        .ok_or_else(|| refuse(admission_record(Code::WrongSnapshot, "wrong-observation")))?;
    if anchor.kind != AnchorKind::Initialization {
        return Err(refuse(
            admission_record(Code::WrongSnapshot, "wrong-anchor")
                .with("required", "initialization")
                .with(
                    "supplied",
                    format!("{} {}", anchor.kind.as_str(), anchor.name),
                ),
        ));
    }
    let selected_anchor = SelectedAnchor {
        kind: anchor.kind,
        name: anchor.name.clone(),
    };

    let snapshot = read
        .as_snapshot_mut()
        .ok_or_else(|| fault("expected-snapshot-document"))?;
    if let Some(all_views) = all_views {
        check_model_any(all_views, &snapshot.model)?;
        snapshot.populations.retain(|population| {
            super::document::has_population(views, &population.population)
                || !super::document::has_population(all_views, &population.population)
        });
        if let [view] = views
            .iter()
            .filter(|view| !view.is_source())
            .collect::<Vec<_>>()
            .as_slice()
        {
            snapshot.model.identity = Some(view.view.model_selection().identity.clone());
        }
    }
    check_model_any(views, &snapshot.model)?;

    let admitted_initial = admit_initial_populations(
        views,
        types,
        snapshot,
        selected,
        ancestor_steps,
        clock_shapes,
        bounds,
        storage,
    )?;

    let mut populations = BTreeMap::new();
    for population in admitted_initial.populations {
        let mut objects = BTreeMap::new();
        for object in population.objects {
            let type_identity = view_of(views, object.reference.object_type().clone())
                .and_then(|view| view.declaration_key(object.reference.object_type().clone()))
                .ok_or_else(|| fault("state-object-type-unresolved"))?
                .clone();
            let attributes = types
                .attributes(object.reference.object_type().clone())
                .ok_or_else(|| fault("state-object-type-has-no-checked-attributes"))?;
            let mut fields = BTreeMap::new();
            let mut slots = object.fields;
            for attribute in attributes {
                let slot = slots
                    .iter_mut()
                    .find(|(name, _)| name == attribute.field().name())
                    .map(|(_, slot)| std::mem::replace(slot, FieldValue::Absent))
                    .ok_or_else(|| fault("state-declared-field-missing"))?;
                match slot {
                    FieldValue::Present(value) => {
                        fields.insert(
                            field_key(views, attribute)?,
                            filament_exact::StorageBox::admitted(value, bounds, storage)?,
                        );
                    }
                    FieldValue::Absent => {}
                    FieldValue::Null => return Err(fault("state-field-holds-null")),
                }
            }
            for (key, size) in object.clock_sizes {
                fields.insert(
                    key,
                    filament_exact::StorageBox::admitted(size, bounds, storage)?,
                );
            }
            objects.insert(
                std::sync::Arc::<str>::from(object.reference.object().as_str()),
                std::sync::Arc::new(StateObject {
                    type_identity,
                    fields,
                }),
            );
        }
        populations.insert(population.key, std::sync::Arc::new(objects));
    }
    Ok((
        ModelState {
            populations,
            extents: admitted_initial.extents,
        },
        selected_anchor,
        admitted_initial.environment,
    ))
}

/// FR-120 "Frame and observation seam": `state`'s [`Observation`] named
/// `identity`, every listed population complete.
#[implements("FR-120-AC-29")]
#[implements("FR-1040-AC-13")]
pub(crate) fn observe_state(
    views: &[ModelView],
    types: &TypeEnvironment,
    state: &ModelState,
    identity: DocumentRef,
    facts: Option<&super::ModelFacts>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Observation, AdmissionFailure> {
    let generated_facts;
    let facts = match facts {
        Some(facts) => facts,
        None => {
            generated_facts = model_facts(views, types, bounds, storage)?;
            &generated_facts
        }
    };
    observe_state_with_budget(views, types, state, identity, facts, bounds, storage)
        .map_err(state_observation_failure)
}

pub(crate) fn state_observation_failure(error: ObservationPreparationError) -> AdmissionFailure {
    match error {
        ObservationPreparationError::Native(failure) => failure,
        ObservationPreparationError::Stopped(stop) => AdmissionFailure::Stopped(stop),
        ObservationPreparationError::ObjectClosure(refusal) => {
            super::document::map_environment_refusal(refusal)
        }
        ObservationPreparationError::ClockIdentity(_) | ObservationPreparationError::Origins(_) => {
            fault("state-observation-builds-no-origin-or-clock-identity")
        }
    }
}

/// The same observer for a caller that keeps the preparation stages'
/// typed failures apart. `facts` are the model's prepared facts.
#[implements("FR-120-AC-29")]
#[implements("FR-226-AC-13")]
#[implements("FR-226-AC-16")]
pub(crate) fn observe_state_with_budget(
    views: &[ModelView],
    types: &TypeEnvironment,
    state: &ModelState,
    identity: DocumentRef,
    facts: &super::ModelFacts,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Observation, ObservationPreparationError> {
    let mut projection = StateObservationProjection::new(facts, bounds, storage);
    for (population, members) in &state.populations {
        projection.population(population, members.len(), |projected| {
            for (key, object) in members.iter() {
                projected.object(key, &object.type_identity, |field| {
                    object
                        .fields
                        .get(&field.key)
                        .map(|value| value.checked_copy(bounds, storage).map_err(Into::into))
                        .transpose()
                })?;
            }
            Ok(())
        })?;
    }
    let extents = state.extents.iter().map(|extent| RelationshipExtent {
        relationship: extent.relationship.clone(),
        complete: extent.complete,
        instances: extent
            .instances
            .iter()
            .map(|instance| RelationshipInstance {
                source: instance.source.clone(),
                target: instance.target.clone(),
                positions: instance.positions,
            })
            .collect(),
    });
    projection.finish(views, types, identity, extents)
}

/// A fallible observation builder over the checked model's original facts.
/// Used by state representations that can project fields without rebuilding
/// the simulator's object maps.
pub struct StateObservationProjection<'a> {
    facts: &'a super::ModelFacts,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    objects: Vec<(ObjectReference, Vec<(&'a str, FieldValue)>)>,
    completeness: BTreeMap<String, bool>,
    sizes: BTreeMap<String, u64>,
    listed: BTreeMap<String, Vec<ObjectReference>>,
    complete_populations: Vec<DeclarationKey>,
    universes: BTreeMap<EffectiveId, UniverseId>,
}

impl<'a> StateObservationProjection<'a> {
    pub(crate) fn new(
        facts: &'a super::ModelFacts,
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
    ) -> Self {
        Self {
            facts,
            bounds,
            storage,
            objects: Vec::new(),
            completeness: BTreeMap::new(),
            sizes: BTreeMap::new(),
            listed: BTreeMap::new(),
            complete_populations: Vec::new(),
            universes: BTreeMap::new(),
        }
    }

    /// Observe one complete population and its live objects, in key order.
    /// Population calls follow the checked declaration order.
    pub fn population(
        &mut self,
        population: &DeclarationKey,
        size: usize,
        objects: impl FnOnce(
            &mut StateObservationPopulation<'_, 'a>,
        ) -> Result<(), ObservationPreparationError>,
    ) -> Result<(), ObservationPreparationError> {
        self.bounds.poll()?;
        self.completeness.insert(population.node.clone(), true);
        self.sizes.insert(
            population.node.clone(),
            u64::try_from(size).unwrap_or(u64::MAX),
        );
        let mut references = Vec::with_capacity(size);
        objects(&mut StateObservationPopulation {
            projection: self,
            references: &mut references,
        })?;
        if references.len() != size {
            return Err(fault("state-population-size-mismatch").into());
        }
        self.complete_populations.push(population.clone());
        self.listed.insert(population.node.clone(), references);
        Ok(())
    }

    pub(crate) fn finish(
        self,
        views: &[ModelView],
        types: &TypeEnvironment,
        identity: DocumentRef,
        extents: impl IntoIterator<Item = RelationshipExtent<DeclarationKey>>,
    ) -> Result<Observation, ObservationPreparationError> {
        let Self {
            facts,
            bounds,
            storage,
            objects,
            completeness,
            sizes,
            listed,
            complete_populations,
            ..
        } = self;
        let references = crate::model::clock_reference::references_in(
            objects.iter().flat_map(|(_, slots)| {
                slots.iter().filter_map(|(_, slot)| match slot {
                    FieldValue::Present(value) => Some(value),
                    _ => None,
                })
            }),
            bounds,
            storage,
        )?;
        let mut tolerated = Vec::new();
        for reference in references {
            bounds.poll()?;
            let mut declared = false;
            'owners: for (owner, _) in &objects {
                for view in views {
                    if view
                        .clock_places
                        .contains(reference, owner, types, bounds, storage)?
                    {
                        declared = true;
                        break 'owners;
                    }
                }
            }
            if declared {
                tolerated.push(reference.clone());
            }
        }
        let mut closure_objects = Vec::new();
        let mut closure_references = BTreeSet::new();
        for (reference, attributes) in objects {
            bounds.poll()?;
            if closure_references.insert(reference.clone()) {
                closure_objects.push((reference, attributes));
            }
        }
        let closure = ObjectClosure::new(types, closure_objects, &tolerated, bounds, storage)?;
        let extents = admit_supplied_extents(
            types,
            facts,
            extents.into_iter().collect(),
            complete_populations,
            bounds,
            storage,
        )?;
        let environment = ObjectEnvironment::new_with_budget(closure, bounds, storage)?
            .with_extents_with_budget(extents, bounds, storage)?
            .with_population_sizes_with_budget(key_population_map(sizes), bounds, storage)?
            .with_population_members_with_budget(key_population_map(listed), bounds, storage)?
            .with_population_completeness_with_budget(
                key_population_map(completeness.clone()),
                bounds,
                storage,
            )?
            .with_population_provenance(facts.population_provenance(bounds, storage)?);
        Ok(Observation {
            identity,
            environment,
            populations: super::typed_population_map(completeness),
            out_of_range: Vec::new(),
        })
    }
}

/// The checked observation of one complete population.
pub struct StateObservationPopulation<'p, 'a> {
    projection: &'p mut StateObservationProjection<'a>,
    references: &'p mut Vec<ObjectReference>,
}

impl StateObservationPopulation<'_, '_> {
    /// Observe a live object. The field reader runs in the checked effective
    /// attribute order. It returns owned values under the observation's bounds.
    pub fn object(
        &mut self,
        key: &str,
        declaration: &DeclarationKey,
        mut read: impl FnMut(&StateField) -> Result<Option<Value>, ObservationPreparationError>,
    ) -> Result<(), ObservationPreparationError> {
        let projection = &mut self.projection;
        projection.bounds.poll()?;
        let object = projection
            .facts
            .object_type(declaration)
            .ok_or_else(|| fault("state-object-type-unresolved"))?;
        let mut slots = Vec::with_capacity(object.fields.len());
        for field in object.fields.iter() {
            let slot = match read(field)? {
                Some(value) => FieldValue::Present(value),
                None if field.optional => FieldValue::Absent,
                None => return Err(fault("state-required-field-missing").into()),
            };
            slots.push((field.name.as_str(), slot));
        }
        let universe = projection
            .universes
            .entry(object.effective.clone())
            .or_insert_with(|| object.universe.clone())
            .clone();
        let reference = object_reference_with_universe(
            object.effective.clone(),
            key,
            universe,
            projection.bounds,
            projection.storage,
        )?;
        self.references.push(reference.clone());
        projection.objects.push((reference, slots));
        Ok(())
    }
}

fn key_population_map<T>(values: BTreeMap<String, T>) -> BTreeMap<PopulationKey, T> {
    values
        .into_iter()
        .map(|(key, value)| (PopulationKey::decode(key), value))
        .collect()
}

/// [`crate::model::state::StateModel::fields`].
#[implements("FR-120-AC-29")]
pub(crate) fn state_fields(
    views: &[ModelView],
    types: &TypeEnvironment,
    type_key: &DeclarationKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<StateField>>, AdmissionFailure> {
    let Some(identity) = views
        .iter()
        .find_map(|view| view.view.type_identities().get(type_key).cloned())
    else {
        return Ok(None);
    };
    let Some(attributes) = types.attributes(identity) else {
        return Ok(None);
    };
    let mut fields = Vec::new();
    for attribute in attributes {
        fields.push(StateField {
            key: field_key(views, attribute)?,
            name: attribute.field().name().to_owned(),
            value_type: filament_exact::StorageBox::admitted(
                attribute.field().value_type().checked_copy(bounds, storage)?,
                bounds,
                storage,
            )?,
            optional: attribute.field().presence() == Presence::Optional,
        });
    }
    Ok(Some(fields))
}

/// [`crate::model::state::StateModel::object_reference`].
pub(crate) fn state_reference(
    views: &[ModelView],
    type_key: &DeclarationKey,
    object: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ObjectReference, AdmissionFailure> {
    let identity = views
        .iter()
        .find_map(|view| view.view.type_identities().get(type_key).cloned())
        .ok_or_else(|| fault("state-object-type-unresolved"))?;
    object_reference(views, identity, object, bounds, storage)
}
