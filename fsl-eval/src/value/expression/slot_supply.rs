// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-390 supply admission, shared by the checked package and the package
//! read from its bytes alone (FR-533).

use super::*;
use filament_exact::NodeKey;
use filament_semantic_value::declaration::EnvironmentError;
use ix_trace_rs::implements;

/// The checked package and the slot selected through its view.
pub(super) struct CheckedHost<'a, 'p, 's> {
    pub(super) package: &'a CheckedPackage,
    pub(super) selected: &'a fsl_package_read::evaluation_view::SelectedProtocolTerm<'p, 's>,
    pub(super) bounds: &'a filament_exact::Bounds,
    pub(super) storage: &'a filament_exact::StorageBudget,
}

impl SlotHost for CheckedHost<'_, '_, '_> {
    fn types(&self) -> &filament_semantic_value::declaration::TypeEnvironment {
        self.package.checked().scope().types()
    }

    fn bounds(&self) -> &filament_exact::Bounds {
        self.bounds
    }

    fn storage(&self) -> &filament_exact::StorageBudget {
        self.storage
    }

    fn clock_declarations(
        &self,
    ) -> Result<
        fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
        CallFailure,
    > {
        Ok(self.package.clock_declaration_table().clone())
    }

    fn binder_level(&self, key: &NodeKey) -> usize {
        let graph = self.package.checked();
        graph
            .protocols()
            .iter()
            .filter_map(|protocol| graph.protocol_node_keys(protocol.name()))
            .flat_map(|keys| keys.binders())
            .find(|binder| binder.node() == key)
            .map_or(usize::MAX, |binder| binder.level())
    }

    fn population_types(
        &self,
        node: &NodeKey,
    ) -> Option<(
        &filament_checked::key::DeclarationKey,
        &[filament_exact::EffectiveId],
    )> {
        self.package.checked().protocol_population_types(node)
    }

    fn holds_model(
        &self,
        model: &filament_checked::model::domain_package::DomainPackageRef,
    ) -> bool {
        self.package.checked().model_selections().contains(model)
    }

    fn observation_is_for_view(
        &self,
        observation: &fsl_package_read::evaluation_view::AdmittedProtocolObservation<'_>,
    ) -> bool {
        observation.is_for_view(self.selected.root().view())
    }
}

/// One binder a slot reads, as supply admission sees it.
pub(super) struct SourceView<'s> {
    pub(super) index: usize,
    pub(super) value_type: &'s filament_exact::ValueType,
    pub(super) binder: &'s NodeKey,
}

/// What supply admission reads from the package whose slot it admits for:
/// the checked package, or a package read from its bytes alone (FR-533).
pub(super) trait SlotHost {
    fn types(&self) -> &filament_semantic_value::declaration::TypeEnvironment;
    /// The route's value limits and cancellation.
    fn bounds(&self) -> &filament_exact::Bounds;
    /// The route's storage owner.
    fn storage(&self) -> &filament_exact::StorageBudget;
    /// The checked/admitted table used to authenticate Clock DATA inputs.
    fn clock_declarations(
        &self,
    ) -> Result<
        fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
        CallFailure,
    >;
    /// The level of the protocol binder `key`, `usize::MAX` for a node that
    /// is none.
    fn binder_level(&self, key: &NodeKey) -> usize;
    fn population_types(
        &self,
        node: &NodeKey,
    ) -> Option<(
        &filament_checked::key::DeclarationKey,
        &[filament_exact::EffectiveId],
    )>;
    fn holds_model(
        &self,
        model: &filament_checked::model::domain_package::DomainPackageRef,
    ) -> bool;
    fn observation_is_for_view(
        &self,
        observation: &fsl_package_read::evaluation_view::AdmittedProtocolObservation<'_>,
    ) -> bool;
}

/// The frame a slot's supply admits to.
pub(super) type AdmittedSupply =
    fsl_foundation::diagnostic::ProtocolFrame<super::evaluate::ReferenceOrigins>;

/// The call failure for a binder value whose occurrences could not be
/// listed: an unsupported construct, or the stop that interrupted the walk.
fn occurrence_walk_failure(
    failure: protocol_slot::OccurrenceWalkFailure,
    index: usize,
    key: &NodeKey,
) -> CallFailure {
    match failure {
        protocol_slot::OccurrenceWalkFailure::Unsupported => super::unsupported_construct_failure(
            "map",
            filament_eval::CallAdmissionLocus::Binder(key.clone()),
        ),
        protocol_slot::OccurrenceWalkFailure::Stopped(stop) => bare::call_stop(index, stop),
    }
}

/// FR-390 supply admission, in the order it states: duplicates, unknown and
/// missing binders, then each value's membership and reference provenance.
/// It takes no dispatch.
#[implements("FR-390-AC-23")]
pub(super) fn admit_slot_supply(
    host: &dyn SlotHost,
    sources: &[SourceView<'_>],
    frame_len: usize,
    supply: &ProtocolSupply<'_>,
) -> Result<AdmittedSupply, CallFailure> {
    admit_slot_supply_with(host, sources, frame_len, supply, true, |path, binder| {
        Err(CallFailure::Admission(Box::new(
            CallAdmissionFailure::Refused(filament_eval::CallAdmissionRecord {
                record: occurrence_record("invalid_runtime_input", "missing-member", path.to_vec()),
                locus: CallAdmissionLocus::Binder(binder.clone()),
            }),
        )))
    })
}

/// Model execution already owns these generated values. Absent population
/// metadata remains absent, so it cannot authorize a Clock-place read. Every
/// explicit origin still crosses the same membership and observation checks.
pub(super) fn admit_generated_slot_supply(
    host: &dyn SlotHost,
    sources: &[SourceView<'_>],
    frame_len: usize,
    supply: &ProtocolSupply<'_>,
) -> Result<AdmittedSupply, CallFailure> {
    admit_slot_supply_with(host, sources, frame_len, supply, false, |_, _| Ok(()))
}

#[implements("FR-230-AC-45", "FR-390-AC-6", "FR-390-AC-23")]
fn admit_slot_supply_with(
    host: &dyn SlotHost,
    sources: &[SourceView<'_>],
    frame_len: usize,
    supply: &ProtocolSupply<'_>,
    reject_clock_references: bool,
    missing_origin: impl Fn(
        &[filament_semantic_value::admission::PathStep],
        &NodeKey,
    ) -> Result<(), CallFailure>,
) -> Result<AdmittedSupply, CallFailure> {
    let sources = sources
        .iter()
        .map(|source| (source.index, source, source.binder.clone()))
        .collect::<Vec<_>>();
    let mut supplied = supply.binders.iter().collect::<Vec<_>>();
    supplied.sort_by_key(|(key, _)| (host.binder_level(key), key.clone()));
    for (position, (key, _)) in supplied.iter().enumerate() {
        if supplied[..position].iter().any(|(prior, _)| prior == key) {
            return Err(protocol_slot::resolve::refused(
                "invalid_runtime_input",
                "duplicate-member",
                CallAdmissionLocus::Binder(key.clone()),
            ));
        }
    }
    for (key, _) in &supplied {
        if !sources.iter().any(|(_, _, source)| *source == *key) {
            return Err(protocol_slot::resolve::refused(
                "invalid_runtime_input",
                "unknown-member",
                CallAdmissionLocus::Binder(key.clone()),
            ));
        }
    }
    for (_, _, key) in &sources {
        if !supplied.iter().any(|(candidate, _)| candidate == key) {
            return Err(protocol_slot::resolve::refused(
                "invalid_runtime_input",
                "missing-member",
                CallAdmissionLocus::Binder(key.clone()),
            ));
        }
    }
    let mut frame = Vec::new();
    frame.resize_with(frame_len, || None);
    let mut reference_origins = vec![super::evaluate::ReferenceOrigins::default(); frame_len];
    let mut unavailable = std::collections::BTreeMap::new();
    let mut binder_slots = std::collections::BTreeMap::new();
    for (index, source, key) in sources {
        binder_slots.insert(index, key.clone());
        let Some((_, supplied)) = supply
            .binders
            .iter()
            .find(|(candidate, _)| *candidate == key)
        else {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-390",
                "admitted-source-is-supplied",
            )));
        };
        match &supplied.value {
            SuppliedValue::Value(value) => {
                if let Some(filament_semantic_value::admission::ObservationAdmission::Admitted(
                    observation,
                )) = supply.observation
                {
                    let occurrences = protocol_slot::reference_occurrences(
                            value,
                            host.types(),
                            host.bounds(),
                            host.storage(),
                        )
                        .map_err(|failure| occurrence_walk_failure(failure, index, &key))?;
                    let offending = occurrences.iter().find(|(_, reference)| {
                        protocol_slot::foreign_to_observation(reference, observation)
                            || !observation
                                .environment()
                                .has_population_universe(reference.universe())
                    });
                    if let Some((_, reference)) = offending {
                        let required = match source.value_type {
                            filament_exact::ValueType::Reference(expected) => observation
                                .environment()
                                .population_universe_for_type(expected),
                            _ => None,
                        };
                        let supplied_universe = reference.universe();
                        return Err(protocol_slot::resolve::foreign_reference_refused(
                            required,
                            supplied_universe,
                            CallAdmissionLocus::Binder(key.clone()),
                            index,
                            host.bounds(),
                            host.storage(),
                        ));
                    }
                }
                let admitted = host
                    .types()
                    .admits(source.value_type, value, host.bounds(), host.storage())
                    .map_err(|error| match error {
                        EnvironmentError::Stopped(stop) => CallFailure::Storage {
                            parameter: index,
                            stop,
                        },
                        EnvironmentError::Failure(failure) => CallFailure::Body(Box::new(
                            filament_eval::BodyFailure::FsvEnvironment { failure },
                        )),
                    })?;
                if !admitted {
                    let shaped = protocol_slot::resolve::shape_matches(
                        source.value_type,
                        value,
                        host.types(),
                        host.bounds(),
                        host.storage(),
                    )
                    .map_err(|stop| bare::call_stop(index, stop))?;
                    return Err(protocol_slot::resolve::refused(
                        "invalid_runtime_input",
                        if shaped {
                            "invalid-value"
                        } else {
                            "wrong-value-kind"
                        },
                        CallAdmissionLocus::Binder(key),
                    ));
                }
                let clock_seeds = if reject_clock_references {
                    let mut clock_seeds = Vec::new();
                    if let Some(
                        filament_semantic_value::admission::ObservationAdmission::Admitted(
                            observation,
                        ),
                    ) = supply.observation
                    {
                        if protocol_slot::contains_foreign_clock_reference(
                            value,
                            observation.environment(),
                        ) {
                            return Err(protocol_slot::resolve::refused(
                                "invalid_runtime_input",
                                "invalid-value",
                                CallAdmissionLocus::Binder(key.clone()),
                            ));
                        }
                    }
                    let clock_occurrences =
                        protocol_slot::clock_reference_occurrences(
                            value,
                            host.types(),
                            host.bounds(),
                            host.storage(),
                        )
                        .map_err(|failure| occurrence_walk_failure(failure, index, &key))?;
                    if !clock_occurrences.is_empty() {
                        let Some(
                            filament_semantic_value::admission::ObservationAdmission::Admitted(
                                observation,
                            ),
                        ) = supply.observation
                        else {
                            return Err(super::unsupported_construct_failure(
                                "clock_reference_input",
                                CallAdmissionLocus::Binder(key.clone()),
                            ));
                        };
                        let declarations = host.clock_declarations()?;
                        for (path, reference) in clock_occurrences {
                            let identity =
                                fsl_semantics::model::clock_reference::identity::PlaceIdentity::decode(
                                    reference.text(),
                                    filament_canonical::Limits::new(
                                        filament_semantic_value::identity_limits::IdentityLimits::default()
                                            .input_bytes,
                                    ),
                                )
                                .map_err(|_| {
                                    protocol_slot::resolve::refused(
                                        "invalid_runtime_input",
                                        "invalid-value",
                                        CallAdmissionLocus::Binder(key.clone()),
                                    )
                                })?;
                            let node = declarations
                                .source_declarations()
                                .node_for_scope(&identity.population)
                                .filter(|node| host.population_types(node).is_some())
                                .ok_or_else(|| {
                                    protocol_slot::resolve::refused(
                                        "invalid_model_binding",
                                        "wrong-model-selection",
                                        CallAdmissionLocus::Binder(key.clone()),
                                    )
                                })?;
                            let (bounds, storage) = (host.bounds(), host.storage());
                            let stopped = |stop| CallFailure::Storage {
                                parameter: index,
                                stop,
                            };
                            let object = filament_exact::ObjectId::construct(
                                reference.text().to_owned(),
                                bounds,
                                storage,
                            )
                            .map_err(|stop| match stop {
                                filament_exact::Stop::Semantic(
                                    filament_exact::SemanticStop::EmptyObjectIdentity,
                                ) => protocol_slot::resolve::refused(
                                    "invalid_runtime_input",
                                    "invalid-value",
                                    CallAdmissionLocus::Binder(key.clone()),
                                ),
                                stop => stopped(stop),
                            })?;
                            let target = fsl_semantics::clock_reference_target(bounds, storage)
                                .map_err(stopped)?;
                            clock_seeds.push((
                                filament_exact::ObjectReference::construct(
                                    reference.universe().clone(),
                                    target,
                                    object,
                                    bounds,
                                    storage,
                                )
                                .map_err(stopped)?,
                                node.clone(),
                                path,
                            ));
                        }
                        if !host.holds_model(observation.model_selection()) {
                            return Err(protocol_slot::resolve::refused(
                                "invalid_model_binding",
                                "wrong-model-selection",
                                CallAdmissionLocus::Binder(key.clone()),
                            ));
                        }
                        if !host.observation_is_for_view(observation) {
                            return Err(protocol_slot::resolve::refused(
                                "invalid_model_binding",
                                "wrong-model-selection",
                                CallAdmissionLocus::Binder(key.clone()),
                            ));
                        }
                    }
                    clock_seeds
                } else {
                    Vec::new()
                };
                let occurrences = protocol_slot::reference_occurrences(
                        value,
                        host.types(),
                        host.bounds(),
                        host.storage(),
                    )
                    .map_err(|failure| occurrence_walk_failure(failure, index, &key))?;
                for (position, metadata) in supplied.references.iter().enumerate() {
                    if supplied.references[..position]
                        .iter()
                        .any(|prior| prior.path == metadata.path)
                    {
                        return Err(CallFailure::Admission(Box::new(
                            CallAdmissionFailure::Refused(filament_eval::CallAdmissionRecord {
                                record: occurrence_record(
                                    "invalid_runtime_input",
                                    "duplicate-member",
                                    metadata.path.clone(),
                                ),
                                locus: CallAdmissionLocus::Binder(key),
                            }),
                        )));
                    }
                }
                for metadata in &supplied.references {
                    if !occurrences.iter().any(|(path, _)| *path == metadata.path) {
                        return Err(CallFailure::Admission(Box::new(
                            CallAdmissionFailure::Refused(filament_eval::CallAdmissionRecord {
                                record: occurrence_record(
                                    "invalid_runtime_input",
                                    "unknown-member",
                                    metadata.path.clone(),
                                ),
                                locus: CallAdmissionLocus::Binder(key),
                            }),
                        )));
                    }
                }
                for (path, _) in &occurrences {
                    if !supplied
                        .references
                        .iter()
                        .any(|metadata| metadata.path == *path)
                    {
                        missing_origin(path, &key)?;
                    }
                }
                for (path, reference) in &occurrences {
                    let Some(metadata) = supplied
                        .references
                        .iter()
                        .find(|metadata| metadata.path == *path)
                    else {
                        continue;
                    };
                    let Some((declaration, members)) = host.population_types(&metadata.population)
                    else {
                        return Err(protocol_slot::resolve::refused(
                            "invalid_model_binding",
                            "wrong-model-selection",
                            CallAdmissionLocus::Binder(key.clone()),
                        ));
                    };
                    if fsl_semantics::model::clock_reference::is_clock_type(reference.object_type())
                    {
                        // Clock references are DATA. Their supplied P selects
                        // an owner context, not a population of Clock objects.
                        // The shared seed admission below validates the full
                        // canonical identity and the actual owner membership.
                        continue;
                    }
                    if declaration.package != reference.object_type().original().package() {
                        return Err(protocol_slot::resolve::refused(
                            "invalid_model_binding",
                            "wrong-model-selection",
                            CallAdmissionLocus::Binder(key.clone()),
                        ));
                    }
                    let mut conforms = false;
                    for member in members {
                        if host.types().conforms(
                            reference.object_type(),
                            member,
                            host.bounds(),
                            host.storage(),
                        )
                        .map_err(|stop| bare::call_stop(index, stop))?
                        {
                            conforms = true;
                            break;
                        }
                    }
                    if !conforms {
                        return Err(protocol_slot::resolve::refused(
                            "invalid_runtime_input",
                            "wrong-value-kind",
                            CallAdmissionLocus::Binder(key.clone()),
                        ));
                    }
                }
                if !supplied.references.is_empty() || !clock_seeds.is_empty() {
                    let Some(observation_admission) = supply.observation else {
                        return Err(CallFailure::Admission(Box::new(
                            CallAdmissionFailure::Incomplete(filament_eval::CallAdmissionRecord {
                                record: occurrence_record(
                                    "unavailable_observation",
                                    "missing-required-artifact",
                                    occurrences[0].0.clone(),
                                ),
                                locus: CallAdmissionLocus::Binder(key),
                            }),
                        )));
                    };
                    let observation = match observation_admission {
                        filament_semantic_value::admission::ObservationAdmission::Admitted(
                            observation,
                        ) => observation,
                        filament_semantic_value::admission::ObservationAdmission::Refused(
                            record,
                        ) => {
                            return Err(CallFailure::Admission(Box::new(
                                CallAdmissionFailure::Refused(filament_eval::CallAdmissionRecord {
                                    record: record.clone(),
                                    locus: CallAdmissionLocus::Binder(key),
                                }),
                            )));
                        }
                        filament_semantic_value::admission::ObservationAdmission::Incomplete(
                            record,
                        ) => {
                            return Err(CallFailure::Admission(Box::new(
                                CallAdmissionFailure::Incomplete(
                                    filament_eval::CallAdmissionRecord {
                                        record: record.clone(),
                                        locus: CallAdmissionLocus::Binder(key),
                                    },
                                ),
                            )));
                        }
                        filament_semantic_value::admission::ObservationAdmission::Fault(fault) => {
                            return Err(CallFailure::Fault(fault.clone()));
                        }
                    };
                    if !host.holds_model(observation.model_selection()) {
                        return Err(protocol_slot::resolve::refused(
                            "invalid_model_binding",
                            "wrong-model-selection",
                            CallAdmissionLocus::Binder(key),
                        ));
                    }
                    if !host.observation_is_for_view(observation) {
                        return Err(protocol_slot::resolve::refused(
                            "invalid_model_binding",
                            "wrong-model-selection",
                            CallAdmissionLocus::Binder(key),
                        ));
                    }
                    let mut seeds = clock_seeds;
                    seeds.reserve(occurrences.len());
                    for (path, reference) in occurrences {
                        let Some(metadata) = supplied
                            .references
                            .iter()
                            .find(|metadata| metadata.path == path)
                        else {
                            continue;
                        };
                        // Clock DATA authenticates its outer universe against
                        // the decoded owner's actual P after completeness.
                        // Ordinary object references retain their preflight.
                        if !fsl_semantics::model::clock_reference::is_clock_type(
                            reference.object_type(),
                        ) && (protocol_slot::foreign_to_observation(&reference, observation)
                            || !observation
                                .environment()
                                .has_population_universe(reference.universe()))
                        {
                            let required = match source.value_type {
                                filament_exact::ValueType::Reference(expected) => observation
                                    .environment()
                                    .population_universe_for_type(expected),
                                _ => None,
                            };
                            return Err(protocol_slot::resolve::foreign_reference_refused(
                                required,
                                reference.universe(),
                                CallAdmissionLocus::Binder(key),
                                index,
                                host.bounds(),
                                host.storage(),
                            ));
                        }
                        seeds.push((reference, metadata.population.clone(), path));
                    }
                    let clock_declarations = seeds
                        .iter()
                        .any(|(reference, _, _)| {
                            fsl_semantics::model::clock_reference::is_clock_type(
                                reference.object_type(),
                            )
                        })
                        .then(|| host.clock_declarations())
                        .transpose()?;
                    if let Err(failure) =
                        fsl_semantics::model::observation::admit_protocol_reference_seeds(
                            host.types(),
                            observation.observation(),
                            &seeds,
                            clock_declarations
                                .as_ref()
                                .map(|table| (table, filament_semantic_value::identity_limits::IdentityLimits::default())),
                            host.bounds(),
                            host.storage(),
                        )
                    {
                        return Err(protocol_reference_failure(observation, index, key, failure));
                    }
                    // These paths were already owned by the existing typed
                    // admission walk. Move them once after validation; every
                    // frame and Local read subsequently shares this backing.
                    reference_origins[index] = super::evaluate::ReferenceOrigins::from_occurrences(
                        seeds
                            .into_iter()
                            .map(|(_, population, path)| {
                                super::protocol_slot::ProtocolReferenceOccurrence {
                                    path,
                                    population,
                                }
                            })
                            .collect::<Vec<_>>(),
                    );
                }
                frame[index] = Some(
                    value
                        .checked_copy(host.bounds(), host.storage())
                        .map_err(|stop| bare::call_stop(index, stop))?,
                );
            }
            SuppliedValue::Unavailable(cause) => {
                if let Some(metadata) = supplied.references.first() {
                    return Err(CallFailure::Admission(Box::new(
                        CallAdmissionFailure::Refused(filament_eval::CallAdmissionRecord {
                            record: occurrence_record(
                                "invalid_runtime_input",
                                "unknown-member",
                                metadata.path.clone(),
                            ),
                            locus: CallAdmissionLocus::Binder(key),
                        }),
                    )));
                }
                unavailable.insert(index, (key, *cause));
            }
        }
    }
    Ok(AdmittedSupply {
        frame,
        reference_origins,
        unavailable,
        binder_slots,
    })
}
