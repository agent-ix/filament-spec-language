// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120's initial-state admission and state observation: the
//! implementation behind [`crate::model::state::StateModel`].

use super::{admission_record, AdmissionRecordExt};
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{FieldValue, ObjectReference, Presence};
use filament_semantic_value::declaration::{EffectiveAttribute, TypeEnvironment};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

use super::document::{
    admit_initial_populations, map_environment_refusal, read_document, DocumentKind,
};
use super::helpers::{object_reference, object_reference_with_universe};
use super::relationships::{admit_supplied_extents, model_facts};
use super::{
    check_model_any, fault, refuse, view_of, AdmissionFailure, AnchorKind, DocumentRef, ModelView,
    Observation, ObservationLimits, SelectedAnchor,
};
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
pub(crate) fn admit_initial_state(
    views: &[ModelView],
    types: &TypeEnvironment,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    ancestor_steps: u64,
) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
    admit_initial_state_scoped(
        views,
        None,
        types,
        provision,
        selected,
        limits,
        ancestor_steps,
    )
}

pub(crate) fn admit_initial_state_scoped(
    views: &[ModelView],
    all_views: Option<&[ModelView]>,
    types: &TypeEnvironment,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    ancestor_steps: u64,
) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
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

    let admitted_initial =
        admit_initial_populations(views, types, snapshot, selected, ancestor_steps)?;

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
            for attribute in attributes {
                let slot = object
                    .fields
                    .iter()
                    .find(|(name, _)| name == attribute.field().name())
                    .map(|(_, slot)| slot)
                    .ok_or_else(|| fault("state-declared-field-missing"))?;
                match slot {
                    FieldValue::Present(value) => {
                        fields.insert(field_key(views, attribute)?, value.clone());
                    }
                    FieldValue::Absent => {}
                    FieldValue::Null => return Err(fault("state-field-holds-null")),
                }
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
) -> Result<Observation, AdmissionFailure> {
    let mut objects = Vec::new();
    let mut completeness = BTreeMap::new();
    let mut sizes = BTreeMap::new();
    let mut listed = BTreeMap::new();
    let mut universes: BTreeMap<filament_exact::EffectiveId, filament_exact::UniverseId> =
        BTreeMap::new();
    let generated_facts;
    let facts = match facts {
        Some(facts) => facts,
        None => {
            generated_facts = model_facts(views, types)?;
            &generated_facts
        }
    };
    for (population, members) in &state.populations {
        completeness.insert(population.node.clone(), true);
        sizes.insert(
            population.node.clone(),
            u64::try_from(members.len()).unwrap_or(u64::MAX),
        );
        let mut references = Vec::with_capacity(members.len());
        for (key, object) in members.iter() {
            let object_type = facts
                .object_type(&object.type_identity)
                .ok_or_else(|| fault("state-object-type-unresolved"))?;
            let mut slots: Vec<(&str, FieldValue)> = Vec::with_capacity(object_type.fields.len());
            for field in &object_type.fields {
                let slot = match object.fields.get(&field.key) {
                    Some(value) => FieldValue::Present(value.clone()),
                    None if field.optional => FieldValue::Absent,
                    None => return Err(fault("state-required-field-missing")),
                };
                slots.push((field.name.as_str(), slot));
            }
            let reference = match universes.get(&object_type.effective) {
                Some(universe) => object_reference_with_universe(
                    object_type.effective.clone(),
                    key,
                    universe.clone(),
                )?,
                None => {
                    let reference = object_reference_with_universe(
                        object_type.effective.clone(),
                        key,
                        object_type.universe.clone(),
                    )?;
                    universes.insert(object_type.effective.clone(), object_type.universe.clone());
                    reference
                }
            };
            references.push(reference.clone());
            objects.push((reference, slots));
        }
        listed.insert(population.node.clone(), references);
    }
    let references =
        crate::model::clock_reference::references_in(objects.iter().flat_map(|(_, slots)| {
            slots.iter().filter_map(|(_, slot)| match slot {
                FieldValue::Present(value) => Some(value),
                _ => None,
            })
        }));
    let tolerated: Vec<_> = references
        .into_iter()
        .filter(|reference| {
            objects.iter().any(|(owner, _)| {
                views
                    .iter()
                    .any(|view| view.clock_places.contains(reference, owner, types))
            })
        })
        .cloned()
        .collect();
    let mut closure_objects = Vec::new();
    let mut closure_references = BTreeSet::new();
    for (reference, attributes) in objects {
        if closure_references.insert(reference.clone()) {
            closure_objects.push((reference, attributes));
        }
    }
    let closure =
        ObjectClosure::new(types, closure_objects, &tolerated).map_err(map_environment_refusal)?;
    let complete_populations = state.populations.keys().cloned().collect();
    let extents =
        admit_supplied_extents(types, facts, state.extents.clone(), complete_populations)?;
    Ok(Observation {
        identity,
        environment: ObjectEnvironment::new(closure)
            .with_extents(extents)
            .with_population_sizes(sizes)
            .with_population_members(listed)
            .with_population_completeness(completeness.clone())
            .with_population_provenance(facts.population_provenance()?),
        populations: completeness,
        out_of_range: Vec::new(),
    })
}

/// [`crate::model::state::StateModel::fields`].
pub(crate) fn state_fields(
    views: &[ModelView],
    types: &TypeEnvironment,
    type_key: &DeclarationKey,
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
            value_type: attribute.field().value_type().clone(),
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
) -> Result<ObjectReference, AdmissionFailure> {
    let identity = views
        .iter()
        .find_map(|view| view.view.type_identities().get(type_key).cloned())
        .ok_or_else(|| fault("state-object-type-unresolved"))?;
    object_reference(views, identity, object)
}
