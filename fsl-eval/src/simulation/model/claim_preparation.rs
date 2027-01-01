// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable root admission for claims over the same checked subject.

use super::{
    admitted_types, clock_size, fault, finite_replay, initial_domain, record, reference_bindings,
    refused, universe_failure, AdmittedTypes, ModelCheckInput, ModelKeyError, ModelSimState,
    ModelSimulationRequest, PopulationUniverse, ReferenceBindings, SplitIdentities,
};
use filament_checked::key::DeclarationKey;
use filament_exact::{
    length_amount, Bounds, EffectiveId, ObjectReference, StorageBudget, StorageLease, ValueLimits,
};
use fsl_foundation::Code;
use fsl_semantics::model::{
    accounting::ModelNormalizationLimits,
    intake::NormalizedModel,
    observation::{AdmissionFailure, DocumentRef, ModelSelections, ObservationLimits},
    state::{StateModel, StatePopulation},
};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, PoisonError};

use crate::model_subject::ModelInstance;
use crate::simulation::NotSimulated;

pub(super) struct AdmittedRoots {
    pub(super) populations: Vec<StatePopulation>,
    pub(super) universes: BTreeMap<DeclarationKey, Vec<String>>,
    pub(super) initial: Vec<ModelSimState>,
    pub(super) admitted_types: AdmittedTypes,
    pub(super) split_identities: SplitIdentities,
    pub(super) reference_bindings: ReferenceBindings,
    pub(super) facts: Option<Arc<PreparedModelFacts>>,
    pub(super) reusable: bool,
}

impl AdmittedRoots {
    fn copy_admission(&self) -> Self {
        Self {
            populations: self.populations.clone(),
            universes: self.universes.clone(),
            initial: self
                .initial
                .iter()
                .map(ModelSimState::copy_initial_admission)
                .collect(),
            admitted_types: self.admitted_types.clone(),
            split_identities: self.split_identities.clone(),
            reference_bindings: self.reference_bindings.clone(),
            facts: self.facts.clone(),
            reusable: self.reusable,
        }
    }
}

#[derive(Default)]
pub(super) struct SubjectPreparation(Mutex<Vec<PreparedSubject>>);

pub(super) struct PreparedModelFacts {
    entries: Mutex<Vec<BindingEntry>>,
    layout_references: Mutex<Vec<LayoutReferencesEntry>>,
    cache: StorageBudget,
}

struct BindingEntry {
    parameter: EffectiveId,
    values: ValueLimits,
    builder_bytes: u64,
    instances: Vec<ModelInstance>,
    _lease: StorageLease,
}

pub(super) type LayoutReferences = BTreeMap<EffectiveId, Vec<ObjectReference>>;

struct LayoutReferencesEntry {
    values: ValueLimits,
    builder_bytes: u64,
    references: Arc<LayoutReferences>,
    _lease: StorageLease,
}

impl PreparedModelFacts {
    #[implements("FR-101-AC-21", "FR-125-AC-9")]
    pub(super) fn layout_references(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        prepare: impl FnOnce() -> Result<Option<LayoutReferences>, super::ExpansionFailure>,
    ) -> Result<Option<Arc<LayoutReferences>>, super::ExpansionFailure> {
        let mut held = self
            .layout_references
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(entry) = held.iter().find(|entry| {
            entry.values == *bounds.limits() && entry.builder_bytes == storage.bound()
        }) {
            bounds.poll().map_err(super::ExpansionFailure::from_stop)?;
            return Ok(Some(Arc::clone(&entry.references)));
        }
        let Some(references) = prepare()? else {
            return Ok(None);
        };
        let retained = references.values().fold(
            std::mem::size_of::<LayoutReferencesEntry>(),
            |total, objects| {
                total
                    .saturating_add(std::mem::size_of::<(EffectiveId, Vec<ObjectReference>)>())
                    .saturating_add(
                        objects
                            .capacity()
                            .saturating_mul(std::mem::size_of::<ObjectReference>()),
                    )
                    .saturating_add(objects.iter().fold(0usize, |bytes, object| {
                        bytes.saturating_add(object.object().as_str().len())
                    }))
            },
        );
        let references = Arc::new(references);
        if let Ok(lease) = self.cache.reserve(length_amount(retained)) {
            if held.try_reserve_exact(1).is_ok() {
                held.push(LayoutReferencesEntry {
                    values: *bounds.limits(),
                    builder_bytes: storage.bound(),
                    references: Arc::clone(&references),
                    _lease: lease,
                });
            }
        }
        Ok(Some(references))
    }

    #[implements("FR-125-AC-19", "FR-125-AC-20")]
    pub(super) fn get_or_bind(
        &self,
        parameter: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
        bind: impl FnOnce() -> Result<Vec<ModelInstance>, NotSimulated>,
    ) -> Result<Vec<ModelInstance>, NotSimulated> {
        let mut held = self.entries.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(entry) = held.iter().find(|entry| {
            &entry.parameter == parameter
                && entry.values == *bounds.limits()
                && entry.builder_bytes == storage.bound()
        }) {
            bounds.poll().map_err(NotSimulated::from)?;
            #[cfg(any(test, feature = "test-support"))]
            count(|counts| counts.bindings_reused += 1);
            return Ok(entry.instances.clone());
        }
        let instances = bind()?;
        let bytes = instances.iter().fold(
            length_amount(std::mem::size_of::<BindingEntry>()),
            |bytes, item| {
                bytes
                    .saturating_add(length_amount(std::mem::size_of::<ModelInstance>()))
                    .saturating_add(length_amount(item.population.package.len()))
                    .saturating_add(length_amount(item.population.node.len()))
                    .saturating_add(length_amount(item.key.len()))
            },
        );
        if let Ok(lease) = self.cache.reserve(bytes) {
            if held.try_reserve_exact(1).is_ok() {
                held.push(BindingEntry {
                    parameter: parameter.clone(),
                    values: *bounds.limits(),
                    builder_bytes: storage.bound(),
                    instances: instances.clone(),
                    _lease: lease,
                });
            }
        }
        Ok(instances)
    }
}

enum SubjectOwner {
    Source(Arc<fsl_semantics::check::SourceCheckedGraph>),
    Package(Arc<fsl_package_read::BareWorld>),
}

impl SubjectOwner {
    fn matches(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Source(left), Self::Source(right)) => Arc::ptr_eq(left, right),
            (Self::Package(left), Self::Package(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }
}

struct PreparedSubject {
    normalized: Arc<Vec<NormalizedModel>>,
    owner: SubjectOwner,
    selected_models: Vec<filament_checked::model::domain_package::DomainPackageRef>,
    clock_places: Vec<filament_exact::NodeKey>,
    initial: Vec<DocumentRef>,
    universes: Vec<PopulationUniverse>,
    observation_limits: ObservationLimits,
    normalization_limits: ModelNormalizationLimits,
    value_limits: ValueLimits,
    builder_bytes: u64,
    roots: AdmittedRoots,
    _lease: StorageLease,
}

impl SubjectPreparation {
    #[implements("FR-125-AC-9", "FR-940-AC-61")]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn get_or_admit(
        &self,
        request: &ModelSimulationRequest<'_>,
        input: &ModelCheckInput<'_>,
        normalized: &Arc<Vec<NormalizedModel>>,
        clock_places: &[clock_size::SelectedPlace<'_>],
        bounds: &Bounds,
        storage: &StorageBudget,
        admit: impl FnOnce() -> Result<AdmittedRoots, AdmissionFailure>,
    ) -> Result<AdmittedRoots, AdmissionFailure> {
        let owner = if let Some(package) = input.package_owner() {
            SubjectOwner::Package(Arc::clone(package.refinement_world_owner()))
        } else if let Some(source) = input.reference_source_owner() {
            SubjectOwner::Source(source.shared_graph())
        } else {
            return admit();
        };
        let mut prepared = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(held) = prepared.iter().find(|held| {
            Arc::ptr_eq(&held.normalized, normalized)
                && held.owner.matches(&owner)
                && held.selected_models == input.model_selections
                && held
                    .clock_places
                    .iter()
                    .eq(clock_places.iter().map(|place| place.key))
                && held.initial == request.initial
                && held.universes == request.universes
                && held.observation_limits == request.limits.observation
                && held.normalization_limits == request.limits.normalization
                && held.value_limits == *bounds.limits()
                && held.builder_bytes == storage.bound()
        }) {
            bounds.poll()?;
            #[cfg(any(test, feature = "test-support"))]
            count(|counts| counts.root_sets_reused += 1);
            return Ok(held.roots.copy_admission());
        }

        let mut roots = admit()?;
        if !roots.reusable {
            return Ok(roots);
        }
        let cache = input.cache_owner();
        let retain_bytes = request
            .limits
            .observation
            .document_bytes
            .saturating_mul(length_amount(roots.initial.len()))
            .saturating_add(length_amount(std::mem::size_of::<PreparedSubject>()));
        let Ok(lease) = cache.reserve(retain_bytes) else {
            return Ok(roots);
        };
        if prepared.try_reserve_exact(1).is_err() {
            return Ok(roots);
        }
        roots.facts = Some(Arc::new(PreparedModelFacts {
            entries: Mutex::default(),
            layout_references: Mutex::default(),
            cache: cache.clone(),
        }));
        prepared.push(PreparedSubject {
            normalized: Arc::clone(normalized),
            owner,
            selected_models: input.model_selections.to_vec(),
            clock_places: clock_places.iter().map(|place| place.key.clone()).collect(),
            initial: request.initial.clone(),
            universes: request.universes.clone(),
            observation_limits: request.limits.observation,
            normalization_limits: request.limits.normalization,
            value_limits: *bounds.limits(),
            builder_bytes: storage.bound(),
            roots: roots.copy_admission(),
            _lease: lease,
        });
        Ok(roots)
    }
}

#[implements("FR-125-AC-9", "FR-120-AC-37", "FR-120-AC-38", "FR-940-AC-61")]
#[allow(clippy::too_many_arguments)]
pub(super) fn admit_roots(
    request: &ModelSimulationRequest<'_>,
    input: &ModelCheckInput<'_>,
    model: &StateModel,
    other_models: Option<&StateModel>,
    other_populations: &[StatePopulation],
    selections: ModelSelections<'_>,
    initial_domain: bool,
    clock_size_places: &[clock_size::SelectedPlace<'_>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedRoots, AdmissionFailure> {
    let types = input.types;
    let populations = model.populations();
    #[cfg(any(test, feature = "test-support"))]
    count(|counts| counts.root_sets_admitted += 1);
    let universes = finite_replay::admit_universes(
        request.universes.clone(),
        &populations,
        other_populations,
        || {
            bounds.poll().map_err(|stop| {
                crate::automaton::PolicyStateError::NativeKey(ModelKeyError::from(stop))
            })
        },
    )
    .map_err(universe_failure)?;

    let mut initial = Vec::new();
    let snapshot_clock_shapes: Vec<_> = clock_size_places
        .iter()
        .filter(|selected| selected.needs_snapshot_shape() || selected.needs_snapshot_map())
        .map(
            |selected| fsl_semantics::model::observation::ClockSnapshotShape {
                owner: selected.field.owner(),
                path: selected.field.path(),
                presence: selected.field.presence_bit(),
                cell: &selected.cell,
            },
        )
        .collect();
    for document in &request.initial {
        let (state, anchor, environment) = if snapshot_clock_shapes.is_empty() {
            match other_models {
                Some(all_models) => model.admit_initial_scoped_with_origins(
                    all_models,
                    request.snapshots,
                    document,
                    request.limits.observation,
                    bounds,
                    storage,
                ),
                None => model.admit_initial_with_origins(
                    request.snapshots,
                    document,
                    request.limits.observation,
                    bounds,
                    storage,
                ),
            }
        } else {
            model.admit_initial_with_clock_shapes(
                other_models,
                request.snapshots,
                document,
                request.limits.observation,
                &snapshot_clock_shapes,
                bounds,
                storage,
            )
        }?;
        for population in universes.keys() {
            if !state.populations.contains_key(population) {
                return Err(AdmissionFailure::Incomplete(Box::new(record(
                    Code::IncompletePopulation,
                    "incomplete-scope",
                    &[("population", population.node.clone())],
                ))));
            }
        }
        for (population, objects) in &state.populations {
            let Some(keys) = universes.get(population) else {
                continue;
            };
            'objects: for key in objects.keys() {
                for held in keys {
                    if held.as_str() == key.as_ref() {
                        continue 'objects;
                    }
                }
                return Err(refused(
                    Code::InvalidRuntimeInput,
                    "invalid-value",
                    &[
                        ("population", population.node.clone()),
                        ("object", key.to_string()),
                    ],
                ));
            }
        }
        initial.push(ModelSimState::anchored_admitted(state, anchor, environment));
    }

    if initial_domain {
        let mut supplied_types = BTreeMap::new();
        for reference in request.snapshots.keys() {
            let (environment, _) = fsl_semantics::model::observation::admit_current_snapshot(
                selections,
                types,
                request.packages,
                request.limits.normalization,
                request.snapshots,
                reference,
                request.limits.observation,
                bounds,
                storage,
            )?;
            for population in &populations {
                for object in environment
                    .population_members(
                        &fsl_semantics::model::key::PopulationKey::from_declaration(
                            &population.key,
                        ),
                    )
                    .into_iter()
                    .flatten()
                {
                    let Some(type_key) = model.type_key(object.object_type().clone()) else {
                        return Err(fault("admitted-universe-object-type"));
                    };
                    let key = (population.key.clone(), object.object().as_str().to_owned());
                    if supplied_types
                        .insert(key, type_key.clone())
                        .is_some_and(|previous| previous != *type_key)
                    {
                        return Err(refused(
                            Code::InvalidRuntimeInput,
                            "conflicting-identity",
                            &[("object", object.object().as_str().to_owned())],
                        ));
                    }
                }
            }
        }
        initial.push(initial_domain::basis(
            &populations,
            &universes,
            &supplied_types,
        )?);
    }

    // Before reference bindings or any instance is formed: otherwise one
    // reference could denote different objects depending on which
    // population or initial snapshot supplied the row.
    let (admitted_types, split_identities) =
        admitted_types(model, &universes, &initial, bounds, storage)?;

    let (reference_bindings, reusable) = if let Some(package) = input.source_package() {
        match ReferenceBindings::bind(
            package.checked(),
            reference_bindings::ReferenceLiteralContext {
                model: model,
                types,
                populations: &populations,
                universes: &universes,
                initial: &initial,
            },
            bounds,
            storage,
        ) {
            Ok(bindings) => (bindings, true),
            // A claim over the split key refuses it before it reads a
            // literal, so a literal that cannot bind does not preempt it.
            // The suppression applies only to this construction. A later
            // item's context must be able to resolve its own literals.
            Err(_) if !split_identities.is_empty() => (ReferenceBindings::default(), false),
            Err(failure) => return Err(failure),
        }
    } else {
        (ReferenceBindings::default(), true)
    };

    Ok(AdmittedRoots {
        populations,
        universes,
        initial,
        admitted_types,
        split_identities,
        reference_bindings,
        facts: None,
        reusable,
    })
}

/// Scope-level counters for the calling test thread.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[cfg(any(test, feature = "test-support"))]
pub struct PreparationCounts {
    /// Original root and universe admissions.
    pub root_sets_admitted: u64,
    /// Root and universe admissions borrowed from an earlier compatible item.
    pub root_sets_reused: u64,
    /// Original canonical instance enumerations.
    pub bindings_enumerated: u64,
    /// Canonical instance lists reused from the same admitted subject.
    pub bindings_reused: u64,
}

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static PREPARATION_COUNTS: std::cell::Cell<PreparationCounts> =
        const { std::cell::Cell::new(PreparationCounts {
            root_sets_admitted: 0,
            root_sets_reused: 0,
            bindings_enumerated: 0,
            bindings_reused: 0,
        }) };
}

/// Reset and return the calling test thread's preparation counts.
#[cfg(any(test, feature = "test-support"))]
pub fn take_preparation_counts() -> PreparationCounts {
    PREPARATION_COUNTS.take()
}

#[cfg(any(test, feature = "test-support"))]
pub(super) fn count(event: impl FnOnce(&mut PreparationCounts)) {
    let mut counts = PREPARATION_COUNTS.get();
    event(&mut counts);
    PREPARATION_COUNTS.set(counts);
}
