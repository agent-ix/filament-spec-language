// SPDX-License-Identifier: AGPL-3.0-or-later
//! Occurrence-local native facts belong to the original admitted invocation.

use super::*;
use fsl_package_read::analysis_view::AnalysisView;
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
use ix_trace_rs::implements;

#[cfg(test)]
#[path = "preparation_tests.rs"]
mod tests;

#[derive(Clone)]
pub(super) enum PreparedTarget {
    Value(std::sync::Arc<ValueTarget<'static>>),
    Temporal(TemporalTarget<'static>),
    State,
}

struct Entry {
    claim: OccurrenceKey,
    positions: u64,
    target: PreparedTarget,
}

#[implements("FR-752-AC-26")]
fn find_prepared(
    cache: &PreparationCache,
    node: &NodeKey,
    origin: Option<&filament_exact::Origin>,
    positions: u64,
    preparation: &mut InputPreparation<'_>,
) -> Result<Option<usize>, InputPreparationFailure> {
    preparation.work(1)?;
    for (index, entry) in cache.entries.iter().enumerate() {
        preparation.work(1)?;
        if entry.positions != positions {
            continue;
        }
        if let Some(origin) = origin {
            preparation.work(
                1 + origin.role().as_str().len() as u128
                    + entry.claim.origin().role().as_str().len() as u128,
            )?;
            if entry.claim.origin() != origin {
                continue;
            }
        }
        if fsl_package_base::wire_id::compare_node_keys_native(
            entry.claim.node(),
            node,
            preparation,
        )?
        .is_eq()
        {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

#[derive(Default)]
pub(in crate::simulation::model) struct PreparationCache {
    entries: Vec<Entry>,
}

pub(super) enum Selection {
    Value {
        claim: OccurrenceKey,
        owner: usize,
        function: fsl_package_read::analysis_view::ValueFunction,
    },
    Temporal {
        claim: OccurrenceKey,
        owner: usize,
    },
    State {
        claim: OccurrenceKey,
        frame: Option<(EffectiveId, String)>,
    },
}

impl Selection {
    fn claim(&self) -> &OccurrenceKey {
        match self {
            Self::Value { claim, .. }
            | Self::Temporal { claim, .. }
            | Self::State { claim, .. } => claim,
        }
    }
}

#[implements("FR-752-AC-23", "FR-752-AC-26")]
pub(super) fn select(
    package: &super::super::PackageModelInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Selection, ModelBasedTestError> {
    let identity = request_identity(request).map_err(request_error)?;
    let input = package.input();
    if input.package_owner().is_none() {
        return Err(request_error(refuse_binding("package")));
    }
    let owners = std::iter::once(package.package()).chain(package.package().dependency_views());
    let mut selected = None;
    for (owner_index, owner) in owners.enumerate() {
        let mut named = None;
        for row in owner.clause_names().iter() {
            if owner.node_key(&row.declaration, bounds, storage)?.as_ref() == Some(identity) {
                named = Some(row);
                break;
            }
        }
        if let Some(row) = named {
            selected = Some(Selection::Temporal {
                owner: owner_index,
                claim: OccurrenceKey::new(
                    identity.clone(),
                    origin("claim", row.occurrence, bounds, storage)?,
                ),
            });
            break;
        }
        let mut found = None;
        for node in &owner.package().resolved_graph().nodes {
            if owner.node_key(&node.node_id, bounds, storage)?.as_ref() == Some(identity) {
                found = Some(node);
                break;
            }
        }
        let Some(node) = found else {
            continue;
        };
        if owner.package().node_kind(&node.node_id)
            == Some(filament_contract_model::CheckedNodeKind::State(
                filament_contract_model::StateForm::Frame,
            ))
        {
            let frame = owner
                .frame_operation(identity, bounds, storage)
                .map_err(|original| {
                    if let Some(stop) = crate::value::selection_stop(&original) {
                        return stop.into();
                    }
                    match original {
                        fsl_package_read::BareSelectionFailure::Slot(
                            fsl_package_read::SlotSelectionFailure::Fault(original),
                        ) => ModelBasedTestError::Fault(original),
                        original => ModelBasedTestError::PackageValueInput {
                            node: identity.clone(),
                            failure: Box::new(super::super::PendingPackageForm::World(Box::new(
                                original,
                            ))),
                        },
                    }
                })?;
            if input
                .operations
                .declared_by(frame.declaring.clone())
                .iter()
                .any(|operation| {
                    operation.name() == frame.operation && !operation.effect().is_empty()
                })
            {
                let occurrence = node
                    .occurrences
                    .iter()
                    .find(|occurrence| {
                        occurrence.role == filament_contract_model::CheckedOccurrenceRole::Generated
                    })
                    .ok_or_else(|| {
                        ModelBasedTestError::Fault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "model-based-test",
                                "selected-frame-has-generated-occurrence",
                            ),
                        )
                    })?;
                selected = Some(Selection::State {
                    claim: OccurrenceKey::new(
                        identity.clone(),
                        origin(
                            occurrence.role.as_wire(),
                            occurrence.ordinal,
                            bounds,
                            storage,
                        )?,
                    ),
                    frame: Some((frame.declaring, frame.operation)),
                });
                break;
            }
        }
        if let Some(declaration) = &node.declaration {
            let name = declaration
                .qualified_name
                .iter()
                .map(AsRef::as_ref)
                .collect::<Vec<&str>>()
                .join("::");
            if let Some(function) = owner
                .value_function(&name)
                .filter(|function| function.node == node.node_id)
            {
                selected = Some(Selection::Value {
                    owner: owner_index,
                    claim: OccurrenceKey::new(
                        identity.clone(),
                        origin(
                            function.declaration.role.as_wire(),
                            function.declaration.ordinal,
                            bounds,
                            storage,
                        )?,
                    ),
                    function,
                });
                break;
            }
        }
    }
    if selected.is_none() {
        selected = package
            .state_clause_at(identity)
            .map(|clause| Selection::State {
                claim: OccurrenceKey::new(clause.identity.clone(), clause.claim.clone()),
                frame: None,
            });
    }
    let selected = selected.ok_or_else(|| request_error(refuse("clause", "unknown-member")))?;
    match &selected {
        Selection::Value { .. } if request.subject.is_some() => {
            return Err(request_error(refuse("subject", "unknown-member")))
        }
        Selection::Value { .. } => {}
        _ if request.max_trace_length.is_none() => {
            return Err(request_error(refuse("max_trace_length", "missing-member")))
        }
        _ if request.subject.is_none() => {
            return Err(request_error(refuse("subject", "missing-member")))
        }
        _ => {}
    }
    Ok(selected)
}

/// The claim origin `role`/`ordinal`, admitted under the caller's bounds.
fn origin(
    role: &str,
    ordinal: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_exact::Origin, Stop> {
    let role = filament_exact::Role::construct(role.to_owned(), bounds, storage)?;
    filament_exact::Origin::construct(role, ordinal, bounds, storage)
}

impl super::super::PackageModelInput<'_> {
    #[implements("FR-752-AC-26")]
    fn fund_cache_access<T>(
        &self,
        node: &NodeKey,
        form: &'static str,
        bounds: &Bounds,
        storage: &StorageBudget,
        run: impl FnOnce(&mut InputPreparation<'_>) -> Result<T, InputPreparationFailure>,
    ) -> Result<T, ModelBasedTestError> {
        let mut preparation = InputPreparation::new(
            bounds,
            storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form,
            },
        );
        run(&mut preparation).map_err(|failure| package_input(node, failure.into()))
    }
    /// Prepare only this request's selected native target under the original
    /// invocation. The sole tester consumes these facts without another evaluator.
    ///
    /// # Errors
    /// The original request refusal or typed package/clausal projection stop.
    #[implements("FR-752-AC-25", "FR-752-AC-26")]
    pub fn prepare_model_based_target(
        &self,
        request: &ModelBasedTestRequest<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), ModelBasedTestError> {
        let selected = match select(self, request, bounds, storage) {
            Ok(selected) => selected,
            // Selecting the target is the start of the cached lookup: a stop
            // there leaves no older tuple authorized, as a stop in the lookup
            // itself does not either.
            Err(
                stopped @ (ModelBasedTestError::Stopped(_) | ModelBasedTestError::Expansion(_)),
            ) => {
                self.model_test_preparation
                    .lock()
                    .map_err(|original| {
                        ModelBasedTestError::Fault(super::super::input::poisoned_input_lock(
                            "model-based-targets",
                            original,
                        ))
                    })?
                    .entries
                    .clear();
                return Err(stopped);
            }
            Err(refused) => return Err(refused),
        };
        self.prepare_selected_model_based_target(request, &selected, bounds, storage)
    }

    #[implements("FR-752-AC-25", "FR-752-AC-26")]
    fn prepare_selected_model_based_target(
        &self,
        request: &ModelBasedTestRequest<'_>,
        selected: &Selection,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), ModelBasedTestError> {
        if !self.original_binding_valid() {
            return Err(request_error(refuse_binding("package")));
        }
        let mut cache = self.model_test_preparation.lock().map_err(|original| {
            ModelBasedTestError::Fault(super::super::input::poisoned_input_lock(
                "model-based-targets",
                original,
            ))
        })?;
        let key = selected.claim();
        let native_failure =
            |failure: InputPreparationFailure| package_input(key.node(), failure.into());
        let found = self.fund_cache_access(
            key.node(),
            "model-based-target",
            bounds,
            storage,
            |preparation| {
                let found = find_prepared(
                    &cache,
                    key.node(),
                    Some(key.origin()),
                    request.position_limit,
                    preparation,
                )?;
                if let Some(index) = found {
                    preparation.work((cache.entries.len() - index) as u128)?;
                }
                preparation.storage(
                    1,
                    (std::mem::size_of::<Entry>() + key.origin().role().as_str().len()) as u128,
                )?;
                Ok(found)
            },
        );
        let found = match found {
            Ok(found) => found,
            Err(original) => {
                cache.entries.clear();
                return Err(original);
            }
        };
        let previous = found.map(|index| cache.entries.remove(index));
        let target = match previous {
            Some(entry) => {
                if let PreparedTarget::Value(target) = &entry.target {
                    validate_value_bound(
                        target.parameters().map(|(_, ty)| ty),
                        request.max_value_bits,
                    )
                    .map_err(entry_error)?;
                }
                entry.target
            }
            None => match selected {
                Selection::Value {
                    owner, function, ..
                } => {
                    let bare = self.prepared_owner(*owner, key.node(), bounds, storage)?;
                    let target = ValueTarget::prepare_package(
                        self,
                        bare,
                        function,
                        key,
                        request.max_value_bits,
                        bounds,
                        storage,
                    )?;
                    self.fund_cache_access(
                        key.node(),
                        "model-based-target",
                        bounds,
                        storage,
                        |preparation| {
                            let bytes = std::mem::size_of::<ValueTarget<'_>>()
                                + 2 * std::mem::size_of::<usize>();
                            preparation.storage(1, bytes as u128).map_err(Into::into)
                        },
                    )?;
                    PreparedTarget::Value(std::sync::Arc::new(target))
                }
                Selection::Temporal { owner, .. } => {
                    PreparedTarget::Temporal(TemporalTarget::prepare_package(
                        self,
                        self.prepared_owner(*owner, key.node(), bounds, storage)?,
                        key,
                        request.position_limit,
                        bounds,
                        storage,
                    )?)
                }
                Selection::State { .. } => PreparedTarget::State,
            },
        };
        self.fund_cache_access(
            key.node(),
            "model-based-target",
            bounds,
            storage,
            |preparation| {
                if cache.entries.len() < cache.entries.capacity() {
                    return Ok(());
                }
                let requested = cache
                    .entries
                    .len()
                    .checked_add(1)
                    .and_then(|length| length.checked_mul(std::mem::size_of::<Entry>()))
                    .ok_or(InputPreparationFailure::Codec(
                        fsl_package_base::wire_id::WireGraphPreparationError::SizeOverflow,
                    ))?;
                preparation.storage(1, requested as u128)?;
                Ok(())
            },
        )?;
        cache.entries.try_reserve(1).map_err(|failure| {
            native_failure(InputPreparationFailure::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::Allocation(failure),
            ))
        })?;
        cache.entries.push(Entry {
            claim: key.clone(),
            positions: request.position_limit,
            target,
        });
        Ok(())
    }

    #[implements("FR-752-AC-26")]
    fn prepared_owner(
        &self,
        index: usize,
        node: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&fsl_package_read::BarePackage<'_>, ModelBasedTestError> {
        self.fund_cache_access(node, "model-based-owner", bounds, storage, |preparation| {
            preparation.work(index as u128 + 1)?;
            Ok(())
        })?;
        std::iter::once(self.package())
            .chain(self.package().dependency_views())
            .nth(index)
            .ok_or_else(|| request_error(refuse_binding("package")))
    }

    #[implements("FR-752-AC-25", "FR-752-AC-26")]
    pub(super) fn prepared_model_based_target(
        &self,
        request: &ModelBasedTestRequest<'_>,
        selected: &Selection,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<PreparedTarget, ModelBasedTestError> {
        if !self.original_binding_valid() {
            return Err(request_error(refuse_binding("package")));
        }
        let mut cache = self.model_test_preparation.lock().map_err(|original| {
            ModelBasedTestError::Fault(super::super::input::poisoned_input_lock(
                "model-based-targets",
                original,
            ))
        })?;
        let key = selected.claim();
        let result = self.fund_cache_access(
            key.node(),
            "prepared-model-target",
            bounds,
            storage,
            |preparation| {
                let found = find_prepared(
                    &cache,
                    key.node(),
                    Some(key.origin()),
                    request.position_limit,
                    preparation,
                )?;
                if let Some(index) = found {
                    preparation.work(1)?;
                    preparation.storage(1, std::mem::size_of::<PreparedTarget>() as u128)?;
                    Ok(Some(cache.entries[index].target.clone()))
                } else {
                    Ok(None)
                }
            },
        );
        match result {
            Ok(Some(target)) => Ok(target),
            Ok(None) => Err(request_error(refuse_binding("package"))),
            Err(original) => {
                cache.entries.clear();
                Err(original)
            }
        }
    }

    #[implements("FR-752-AC-26")]
    pub(super) fn prepared_temporal_target(
        &self,
        identity: &NodeKey,
        positions: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<TemporalTarget<'static>>, ModelBasedTestError> {
        if !self.original_binding_valid() {
            return Err(request_error(refuse_binding("package")));
        }
        let mut cache = self.model_test_preparation.lock().map_err(|original| {
            ModelBasedTestError::Fault(super::super::input::poisoned_input_lock(
                "model-based-targets",
                original,
            ))
        })?;
        let result = self.fund_cache_access(
            identity,
            "prepared-temporal-target",
            bounds,
            storage,
            |preparation| {
                let Some(index) = find_prepared(&cache, identity, None, positions, preparation)?
                else {
                    return Ok(None);
                };
                match &cache.entries[index].target {
                    PreparedTarget::Temporal(target) => {
                        preparation.work(1)?;
                        preparation
                            .storage(3, std::mem::size_of::<TemporalTarget<'_>>() as u128)?;
                        Ok(Some(target.clone()))
                    }
                    _ => Ok(None),
                }
            },
        );
        if result.is_err() {
            cache.entries.clear();
        }
        result
    }
}
