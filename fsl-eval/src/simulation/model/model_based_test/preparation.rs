// SPDX-License-Identifier: AGPL-3.0-or-later
//! Occurrence-local native facts belong to the original admitted invocation.

use super::*;
use fsl_package_read::analysis_view::AnalysisView;
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};

#[derive(Clone)]
pub(in crate::simulation::model) enum PreparedTarget {
    Value(std::sync::Arc<ValueTarget<'static>>),
    Temporal(TemporalTarget<'static>),
    State,
}

struct Entry {
    claim: OccurrenceKey,
    positions: u64,
    target: PreparedTarget,
}

#[derive(Default)]
pub(in crate::simulation::model) struct PreparationCache {
    original: Option<super::super::ReferenceBudget>,
    rebound: bool,
    entries: Vec<Entry>,
}

impl PreparationCache {
    pub(in crate::simulation::model) fn bind(&mut self, budget: &super::super::ReferenceBudget) {
        match &self.original {
            None => self.original = Some(budget.clone()),
            Some(original) if std::sync::Arc::ptr_eq(&original.0, &budget.0) && original.1 == budget.1 => {}
            Some(_) => self.rebound = true,
        }
    }

    fn bound_to(&self, input: &ModelCheckInput<'_>) -> bool {
        !self.rebound && self.original.as_ref().zip(input.reference_budget()).is_some_and(|(original, actual)| {
            std::sync::Arc::ptr_eq(&original.0, actual.0) && original.1 == actual.1
        })
    }
}

pub(super) enum Selection {
    Value { claim: OccurrenceKey },
    Temporal { claim: OccurrenceKey },
    State { claim: OccurrenceKey, frame: Option<(EffectiveId, String)> },
}

impl Selection {
    fn claim(&self) -> &OccurrenceKey {
        match self { Self::Value { claim } | Self::Temporal { claim } | Self::State { claim, .. } => claim }
    }
}

pub(super) fn select(
    package: &super::super::PackageModelInput<'_>,
    request: &ModelBasedTestRequest<'_>,
) -> Result<Selection, ModelBasedTestRefusal> {
    let identity = request_identity(request)?;
    let input = package.input();
    if input.package_owner().is_none() {
        return Err(refuse_binding("package"));
    }
    let owners = std::iter::once(package.package()).chain(package.package().dependency_views());
    let mut selected = None;
    for owner in owners {
        if let Some(row) = owner.clause_names().iter().find(|row| owner.node_key(&row.declaration).as_ref() == Some(identity)) {
            selected = Some(Selection::Temporal { claim: OccurrenceKey::new(identity.clone(),
                filament_exact::Origin::new(filament_exact::Role::new("claim"), row.occurrence)) });
            break;
        }
        let Some(node) = owner.package().resolved_graph().nodes.iter().find(|node| owner.node_key(&node.node_id).as_ref() == Some(identity)) else { continue };
        if owner.package().node_kind(&node.node_id) == Some(filament_contract_model::CheckedNodeKind::State(filament_contract_model::StateForm::Frame)) {
            let frame = owner.frame_operation(identity).map_err(|_| refuse_fault())?;
            if input.operations.declared_by(frame.declaring.clone()).iter()
                .any(|operation| operation.name() == frame.operation && !operation.effect().is_empty()) {
                let occurrence = node.occurrences.iter().find(|occurrence| occurrence.role == filament_contract_model::CheckedOccurrenceRole::Declaration)
                    .ok_or_else(refuse_fault)?;
                selected = Some(Selection::State { claim: OccurrenceKey::new(identity.clone(), filament_exact::Origin::new(
                    filament_exact::Role::new(occurrence.role.as_wire()), occurrence.ordinal)),
                    frame: Some((frame.declaring, frame.operation)) });
                break;
            }
        }
        if let Some(declaration) = &node.declaration {
            let name = declaration.qualified_name.iter().map(AsRef::as_ref).collect::<Vec<&str>>().join("::");
            if let Some(function) = owner.value_function(&name).filter(|function| function.node == node.node_id) {
                selected = Some(Selection::Value { claim: OccurrenceKey::new(identity.clone(), filament_exact::Origin::new(
                    filament_exact::Role::new(function.declaration.role.as_wire()), function.declaration.ordinal)) });
                break;
            }
        }
    }
    if selected.is_none() {
        selected = package.state_clause_at(identity).map(|clause| Selection::State {
            claim: OccurrenceKey::new(clause.identity.clone(), clause.claim.clone()), frame: None,
        });
    }
    let selected = selected.ok_or_else(|| refuse("clause", "unknown-member"))?;
    match &selected {
        Selection::Value { .. } if request.subject.is_some() => return Err(refuse("subject", "unknown-member")),
        Selection::Value { .. } => {}
        _ if request.max_trace_length.is_none() => return Err(refuse("max_trace_length", "missing-member")),
        _ if request.subject.is_none() => return Err(refuse("subject", "missing-member")),
        _ => {}
    }
    Ok(selected)
}

impl super::super::PackageModelInput<'_> {
    /// Prepare only this request's selected native target under the original
    /// invocation. The sole tester consumes these facts without another evaluator.
    ///
    /// # Errors
    /// The original request refusal or typed package/clausal projection stop.
    pub fn prepare_model_based_target(&self, request: &ModelBasedTestRequest<'_>) -> Result<(), ModelBasedTestError> {
        let request_error = |refusal| ModelBasedTestError::RequestRefused(Box::new(refusal));
        let selected = select(self, request).map_err(request_error)?;
        let input = self.input();
        let mut cache = self.model_test_preparation.lock().map_err(|_| ModelBasedTestError::Unspelled)?;
        if !cache.bound_to(&input) {
            return Err(request_error(refuse_binding("package")));
        }
        let key = selected.claim().clone();
        let previous = cache.entries.iter().position(|entry| entry.claim == key && entry.positions == request.position_limit)
            .map(|at| cache.entries.remove(at));
        let native_failure = |failure| ModelBasedTestError::PackageValueInput {
            node: key.node().clone(), failure: Box::new(super::super::PendingPackageForm::Preparation(failure)),
        };
        {
            let (original, _) = input.reference_budget().expect("validated original cache binding");
            let mut budget = original.lock().map_err(|_| ModelBasedTestError::Unspelled)?;
            let mut preparation = InputPreparation::new(Some(&mut budget), self.model_test_cancel(),
                filament_contract_model::NativeJoinLocus { source: filament_contract_model::NativeJoinLocusSource::Package, form: "model-based-target" });
            preparation.work(1).map_err(InputPreparationFailure::from).map_err(native_failure)?;
            if previous.is_none() {
                preparation.storage(1, std::mem::size_of::<Entry>() as u128)
                    .map_err(InputPreparationFailure::from).map_err(native_failure)?;
            }
        }
        let target = match previous {
            Some(entry) => entry.target,
            None => match selected {
                Selection::Value { .. } => PreparedTarget::Value(std::sync::Arc::new(ValueTarget::prepare_package(self, key.node())?
                    .ok_or(ModelBasedTestError::Unspelled)?)),
                Selection::Temporal { .. } => PreparedTarget::Temporal(TemporalTarget::prepare_package(self, key.node(), request.position_limit)?
                    .ok_or(ModelBasedTestError::Unspelled)?),
                Selection::State { .. } => PreparedTarget::State,
            },
        };
        cache.entries.try_reserve(1).map_err(|failure| native_failure(InputPreparationFailure::Graph(
            fsl_package_base::wire_id::NativeWireGraphError::Allocation(failure))))?;
        cache.entries.push(Entry { claim: key.clone(), positions: request.position_limit, target });
        Ok(())
    }

    pub(super) fn prepared_model_based_target(&self, request: &ModelBasedTestRequest<'_>, selected: &Selection) -> Result<PreparedTarget, ModelBasedTestRefusal> {
        let cache = self.model_test_preparation.lock().map_err(|_| refuse_fault())?;
        if !cache.bound_to(&self.input()) { return Err(refuse_binding("package")); }
        cache.entries.iter().find(|entry| entry.claim == *selected.claim() && entry.positions == request.position_limit)
            .map(|entry| entry.target.clone()).ok_or_else(|| refuse_binding("package"))
    }

    pub(super) fn prepared_temporal_target(&self, identity: &NodeKey, positions: u64) -> Option<TemporalTarget<'static>> {
        let cache = self.model_test_preparation.lock().ok()?;
        if !cache.bound_to(&self.input()) { return None; }
        cache.entries.iter().find_map(|entry| match &entry.target {
            PreparedTarget::Temporal(target) if entry.claim.node() == identity && entry.positions == positions => Some(target.clone()),
            _ => None,
        })
    }
}
