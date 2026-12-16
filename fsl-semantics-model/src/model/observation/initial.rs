// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120's initial-state admission and state observation: the
//! implementation behind [`crate::model::state::StateModel`].

use super::{admission_record, AdmissionRecordExt};

pub(super) mod origins;
pub(super) mod provision;
use provision::Provision;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{FieldValue, ObjectReference, Presence};
use filament_semantic_value::declaration::{EffectiveAttribute, TypeEnvironment};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

use super::document::{admit_initial_populations, read_document, DocumentKind};
use super::helpers::object_reference;
use super::relationships::{admit_supplied_extents, model_facts};
use super::{
    check_model_any, fault, refuse, view_of, AdmissionFailure, AnchorKind, DocumentRef, ModelView,
    Observation, ObservationLimits, SelectedAnchor,
};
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
) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
    admit_initial_state_with_origins(views, types, provision, selected, limits, ancestor_steps)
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
) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
    admit_initial_state_scoped_with_origins(
        views,
        all_views,
        types,
        provision,
        selected,
        limits,
        ancestor_steps,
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
) -> Result<
    (
        ModelState,
        SelectedAnchor,
        crate::model::object_environment::ObjectEnvironment,
    ),
    AdmissionFailure,
> {
    admit_initial_state_scoped_with_clock_shapes(
        views, all_views, types, provision, selected, limits, ancestor_steps, &[],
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

    let admitted_initial =
        admit_initial_populations(views, types, snapshot, selected, ancestor_steps, clock_shapes)?;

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
            fields.extend(object.clock_sizes);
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
) -> Result<Observation, AdmissionFailure> {
    observe_state_using(views, types, state, identity, facts, &mut provision::Legacy)
}

/// Local caller-funded ownership operations of the SAME original observer.
/// `facts` must be the original prepared facts; this seam never runs a cold
/// facts initializer under an unrelated budget or invents an empty model.
#[implements("FR-120-AC-29")]
#[implements("FR-226-AC-13")]
pub(crate) fn observe_state_with_budget<B>(
    views: &[ModelView],
    types: &TypeEnvironment,
    state: &ModelState,
    identity: DocumentRef,
    facts: &super::ModelFacts,
    budget: &mut B,
) -> Result<Observation, super::ObservationPreparationError>
where
    B: fsl_foundation::budget::DiagnosticPreparationBudget
        + crate::model::footprint::FootprintBudget
        + ?Sized,
{
    observe_state_using(
        views,
        types,
        state,
        identity,
        Some(facts),
        &mut provision::Caller { budget },
    )
}

#[implements("FR-120-AC-29")]
#[implements("FR-226-AC-13")]
#[implements("FR-226-AC-16")]
fn observe_state_using<P: Provision>(
    views: &[ModelView],
    types: &TypeEnvironment,
    state: &ModelState,
    identity: DocumentRef,
    facts: Option<&super::ModelFacts>,
    provision: &mut P,
) -> Result<Observation, P::Error> {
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
            generated_facts = model_facts(views, types).map_err(P::Error::from)?;
            &generated_facts
        }
    };
    provision.step()?;
    for (population, members) in &state.populations {
        provision.step()?;
        provision.string_entry(&completeness, &population.node)?;
        let population_key = provision.text(&population.node)?;
        completeness.insert(population_key, true);
        provision.string_entry(&sizes, &population.node)?;
        sizes.insert(
            provision.text(&population.node)?,
            u64::try_from(members.len()).unwrap_or(u64::MAX),
        );
        let mut references = provision.list(members.len())?;
        provision.step()?;
        for (key, object) in members.iter() {
            provision.step()?;
            facts.admit_object_type_lookup(&object.type_identity, provision)?;
            let object_type = facts
                .object_type(&object.type_identity)
                .ok_or_else(|| P::Error::from(fault("state-object-type-unresolved")))?;
            let mut slots: Vec<(&str, FieldValue)> = provision.list(object_type.fields.len())?;
            provision.step()?;
            for field in object_type.fields.iter() {
                provision.step()?;
                provision.slot(&mut slots)?;
                provision.key_map(&object.fields, &field.key)?;
                let slot = match object.fields.get(&field.key) {
                    Some(value) => FieldValue::Present(provision.value(value)?),
                    None if field.optional => FieldValue::Absent,
                    None => return Err(P::Error::from(fault("state-required-field-missing"))),
                };
                slots.push((field.name.as_str(), slot));
            }
            provision.effective_map(&universes, &object_type.effective)?;
            let reference = match universes.get(&object_type.effective) {
                Some(universe) => {
                    let effective = provision.effective(&object_type.effective)?;
                    let universe = provision.universe(universe)?;
                    provision.object_reference(effective, key, universe)?
                }
                None => {
                    let effective = provision.effective(&object_type.effective)?;
                    let universe = provision.universe(&object_type.universe)?;
                    let reference = provision.object_reference(effective, key, universe)?;
                    provision.effective_map(&universes, &object_type.effective)?;
                    provision.entry()?;
                    let effective = provision.effective(&object_type.effective)?;
                    let universe = provision.universe(&object_type.universe)?;
                    universes.insert(effective, universe);
                    reference
                }
            };
            provision.slot(&mut references)?;
            references.push(provision.reference(&reference)?);
            provision.slot(&mut objects)?;
            objects.push((reference, slots));
        }
        provision.string_entry(&listed, &population.node)?;
        listed.insert(provision.text(&population.node)?, references);
    }
    let references = provision.clock_references(objects.iter().flat_map(|(_, slots)| {
        slots.iter().filter_map(|(_, slot)| match slot {
            FieldValue::Present(value) => Some(value),
            _ => None,
        })
    }))?;
    let mut tolerated = Vec::new();
    provision.step()?;
    for reference in references {
        provision.step()?;
        let mut declared = false;
        provision.step()?;
        for (owner, _) in &objects {
            provision.step()?;
            provision.step()?;
            for view in views {
                provision.step()?;
                if provision.clock_contains(&view.clock_places, reference, owner, types)? {
                    declared = true;
                    break;
                }
            }
            if declared {
                break;
            }
        }
        if declared {
            provision.slot(&mut tolerated)?;
            tolerated.push(provision.reference(reference)?);
        }
    }
    let mut closure_objects = Vec::new();
    let mut closure_references = BTreeSet::new();
    provision.step()?;
    for (reference, attributes) in objects {
        provision.step()?;
        provision.reference_set(&closure_references, &reference)?;
        if !closure_references.contains(&reference) {
            provision.entry()?;
        }
        provision.reference_set(&closure_references, &reference)?;
        if closure_references.insert(provision.reference(&reference)?) {
            provision.slot(&mut closure_objects)?;
            closure_objects.push((reference, attributes));
        }
    }
    let closure = provision.closure(types, closure_objects, &tolerated)?;
    let mut complete_populations = Vec::new();
    provision.step()?;
    for population in state.populations.keys() {
        provision.step()?;
        provision.slot(&mut complete_populations)?;
        complete_populations.push(provision.key(population)?);
    }
    let supplied_extents = provision.extents(&state.extents)?;
    let extents = admit_supplied_extents(types, facts, supplied_extents, complete_populations)
        .map_err(P::Error::from)?;
    let mut environment_completeness = BTreeMap::new();
    provision.step()?;
    for (key, complete) in &completeness {
        provision.step()?;
        provision.string_entry(&environment_completeness, key)?;
        environment_completeness.insert(provision.text(key)?, *complete);
    }
    Ok(Observation {
        identity,
        environment: provision
            .environment(closure, extents, sizes, listed, environment_completeness)?
            .with_population_provenance(facts.population_provenance().map_err(P::Error::from)?),
        populations: super::typed_population_map(completeness),
        out_of_range: Vec::new(),
    })
}

/// [`crate::model::state::StateModel::fields`].
#[implements("FR-120-AC-29")]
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
