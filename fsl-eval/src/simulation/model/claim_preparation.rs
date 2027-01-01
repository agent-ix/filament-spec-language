// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable root admission for claims over the same checked subject.

use super::{
    admitted_types, clock_size, fault, finite_replay, initial_domain, record, reference_bindings,
    refused, universe_failure, AdmittedTypes, ModelCheckInput, ModelKeyError, ModelSimState,
    ModelSimulationRequest, PopulationUniverse, ReferenceBindings, SplitIdentities,
};
use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, StorageBudget, ValueLimits};
use fsl_foundation::Code;
use fsl_semantics::model::{
    intake::{ModelNormalizationLimits, NormalizedModel},
    observation::{AdmissionFailure, DocumentRef, ModelSelections, ObservationLimits},
    state::{StateModel, StatePopulation},
};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, PoisonError};

pub(super) struct AdmittedRoots {
    pub(super) universes: BTreeMap<DeclarationKey, Vec<String>>,
    pub(super) initial: Vec<ModelSimState>,
    pub(super) admitted_types: AdmittedTypes,
    pub(super) split_identities: SplitIdentities,
    pub(super) reference_bindings: ReferenceBindings,
}

impl AdmittedRoots {
    fn copy_admission(&self) -> Self {
        Self {
            universes: self.universes.clone(),
            initial: self
                .initial
                .iter()
                .map(ModelSimState::copy_initial_admission)
                .collect(),
            admitted_types: self.admitted_types.clone(),
            split_identities: self.split_identities.clone(),
            reference_bindings: self.reference_bindings.clone(),
        }
    }
}

#[derive(Default)]
pub(super) struct SubjectPreparation<'a>(Mutex<Option<PreparedSubject<'a>>>);

struct PreparedSubject<'a> {
    normalized: Arc<Vec<NormalizedModel>>,
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
    source: Option<&'a fsl_package::CheckedPackage>,
    package: Option<&'a filament_contract_model::CheckedPackageV2>,
    package_world: Option<Arc<fsl_package_read::BareWorld>>,
    selected_models: &'a [filament_checked::model::domain_package::DomainPackageRef],
    source_models: &'a [fsl_semantics::model::domain_package::DomainPackage],
    clock_declarations:
        Option<&'a fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable>,
    clock_places: Vec<clock_size::SelectedPlace<'a>>,
    initial: Vec<DocumentRef>,
    universes: Vec<PopulationUniverse>,
    observation_limits: ObservationLimits,
    normalization_limits: ModelNormalizationLimits,
    value_limits: ValueLimits,
    builder_bytes: u64,
    roots: AdmittedRoots,
}

impl<'a> SubjectPreparation<'a> {
    #[implements("FR-125-AC-9", "FR-940-AC-61")]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn get_or_admit(
        &self,
        request: &ModelSimulationRequest<'a>,
        input: &ModelCheckInput<'a>,
        normalized: &Arc<Vec<NormalizedModel>>,
        clock_places: &[clock_size::SelectedPlace<'a>],
        bounds: &Bounds,
        storage: &StorageBudget,
        admit: impl FnOnce() -> Result<AdmittedRoots, AdmissionFailure>,
    ) -> Result<AdmittedRoots, AdmissionFailure> {
        let package_world = input
            .package_owner()
            .map(|owner| owner.refinement_world_owner());
        let mut prepared = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(held) = prepared.as_ref() {
            if Arc::ptr_eq(&held.normalized, normalized)
                && std::ptr::eq(held.types, input.types)
                && same_owner(held.source, input.source_package())
                && same_owner(held.package, input.admitted_package())
                && same_owner(
                    held.package_world.as_deref(),
                    package_world.map(Arc::as_ref),
                )
                && std::ptr::eq(held.selected_models, input.model_selections)
                && std::ptr::eq(held.source_models, input.source_packages)
                && same_owner(held.clock_declarations, input.clock_declarations)
                && held.clock_places.len() == clock_places.len()
                && held
                    .clock_places
                    .iter()
                    .zip(clock_places)
                    .all(|(held, place)| {
                        held.key == place.key
                            && std::ptr::eq(held.field, place.field)
                            && held.cell == place.cell
                    })
                && held.initial == request.initial
                && held.universes == request.universes
                && held.observation_limits == request.limits.observation
                && held.normalization_limits == request.limits.normalization
                && held.value_limits == *bounds.limits()
                && held.builder_bytes == storage.bound()
            {
                bounds.poll()?;
                return Ok(held.roots.copy_admission());
            }
            drop(prepared);
            return admit();
        }

        let roots = admit()?;
        *prepared = Some(PreparedSubject {
            normalized: Arc::clone(normalized),
            types: input.types,
            source: input.source_package(),
            package: input.admitted_package(),
            package_world: package_world.cloned(),
            selected_models: input.model_selections,
            source_models: input.source_packages,
            clock_declarations: input.clock_declarations,
            clock_places: clock_places.to_vec(),
            initial: request.initial.clone(),
            universes: request.universes.clone(),
            observation_limits: request.limits.observation,
            normalization_limits: request.limits.normalization,
            value_limits: *bounds.limits(),
            builder_bytes: storage.bound(),
            roots: roots.copy_admission(),
        });
        Ok(roots)
    }
}

fn same_owner<T>(left: Option<&T>, right: Option<&T>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => std::ptr::eq(left, right),
        (None, None) => true,
        _ => false,
    }
}

#[implements("FR-125-AC-9", "FR-120-AC-37", "FR-120-AC-38", "FR-940-AC-61")]
#[allow(clippy::too_many_arguments)]
pub(super) fn admit_roots(
    request: &ModelSimulationRequest<'_>,
    input: &ModelCheckInput<'_>,
    model: &StateModel,
    populations: &[StatePopulation],
    other_models: Option<&StateModel>,
    other_populations: &[StatePopulation],
    selections: ModelSelections<'_>,
    initial_domain: bool,
    clock_size_places: &[clock_size::SelectedPlace<'_>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedRoots, AdmissionFailure> {
    let types = input.types;
    let universes = finite_replay::admit_universes(
        request.universes.clone(),
        populations,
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
            for population in populations {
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
            populations,
            &universes,
            &supplied_types,
        )?);
    }

    // Before reference bindings or any instance is formed: otherwise one
    // reference could denote different objects depending on which
    // population or initial snapshot supplied the row.
    let (admitted_types, split_identities) =
        admitted_types(model, &universes, &initial, bounds, storage)?;

    let reference_bindings = if let Some(package) = input.source_package() {
        match ReferenceBindings::bind(
            package.checked(),
            reference_bindings::ReferenceLiteralContext {
                model: model,
                types,
                populations: populations,
                universes: &universes,
                initial: &initial,
            },
            bounds,
            storage,
        ) {
            Ok(bindings) => bindings,
            // A claim over the split key refuses it before it reads a
            // literal, so a literal that cannot bind does not preempt it.
            Err(_) if !split_identities.is_empty() => ReferenceBindings::default(),
            Err(failure) => return Err(failure),
        }
    } else {
        ReferenceBindings::default()
    };

    Ok(AdmittedRoots {
        universes,
        initial,
        admitted_types,
        split_identities,
        reference_bindings,
    })
}
