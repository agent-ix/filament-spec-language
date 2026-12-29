// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-294, FR-560, FR-561, FR-568: the [`Jit`] backend and [`PreparedJit`],
//! the safe wrapper that upholds the contract of the `exec` module.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use filament_eval::{
    CallFailure, EnvironmentRefusal, Evaluation, ExecutionBackendChoice, FamilyOutcome,
    FamilyResult, FrameRecord, StopRecord, UnsupportedCause, UnsupportedEntry,
    UntranslatableConstruct,
};
use filament_exact::{
    BoundViolation, Cancel, CardinalityBound, CollectionKind, Integer, NodeKey, ObjectReference,
    Outcome, Refusal, SemanticStop, Stop, Value,
};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use filament_semantic_value::loss::LocatedLoss;
use filament_semantic_value::supplied_stop::SuppliedRun;
use fsl_eval::execution::{
    CallLimits, EntryKind, EntrySelection, ExecutionBackend, PrepareFailure, PrepareLimits,
    PrepareSteps, PreparedCall, PreparedEntries,
};
use fsl_eval::value::{
    admit_arguments, ClauseEvaluation, ClauseRead, ComparisonReport, InvocationBinding,
    InvocationIdentity, NativeClauseReport, ObservationIdentity, RuntimeValuePath, StopReport,
    ValuePathStep, ValuePathSubject,
};
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::AdmittedObservations;
use ix_trace_rs::implements;

use crate::exec::{Entry, EntryFrame, EntryRefusal, Halt, Machine, Status};
use crate::kernel::frame_occurrences;
use crate::operand_pool::OperandPool;
use crate::shim::{register_kind, RegisterKind};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::coverage::OutsideCoverage as Outside;
use fsl_plan::analysis::analysis;
use fsl_plan::coverage;

struct JitClauseObserver<'p> {
    package: &'p CheckedPackage,
    observation: ObservationIdentity,
    claim_locations: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    call_locations: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    receiver_operands: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    local_slots: Arc<std::collections::BTreeMap<ExpressionLocation, usize>>,
    local_sources: Arc<std::collections::BTreeMap<ExpressionLocation, ExpressionLocation>>,
    call_sources: Arc<std::collections::BTreeMap<ExpressionLocation, ExpressionLocation>>,
    navigated_sources: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    built_collection_sources: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    receiver: ObjectReference,
    context_invocation: Option<InvocationIdentity>,
    context_receiver_without_invocation: bool,
    active_binders:
        std::collections::BTreeMap<usize, (RuntimeValuePath, filament_exact::StorageLease)>,
    call_stack: Vec<ExpressionLocation>,
    report: NativeClauseReport,
    source_paths: std::collections::BTreeMap<ExpressionLocation, RuntimeValuePath>,
    stored_collection_paths: std::collections::BTreeMap<ExpressionLocation, RuntimeValuePath>,
    sequence_origins: std::collections::BTreeMap<ExpressionLocation, Vec<usize>>,
    sequence_sources: std::collections::BTreeMap<ExpressionLocation, ExpressionLocation>,
    computed_origins: std::collections::BTreeMap<ExpressionLocation, Vec<usize>>,
    computed_sources: std::collections::BTreeMap<ExpressionLocation, ExpressionLocation>,
}

struct ClauseLocations {
    claim: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    calls: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    receiver_operands: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    local_slots: Arc<std::collections::BTreeMap<ExpressionLocation, usize>>,
    local_sources: Arc<std::collections::BTreeMap<ExpressionLocation, ExpressionLocation>>,
    call_sources: Arc<std::collections::BTreeMap<ExpressionLocation, ExpressionLocation>>,
    navigated_sources: Arc<std::collections::BTreeSet<ExpressionLocation>>,
    built_collection_sources: Arc<std::collections::BTreeSet<ExpressionLocation>>,
}

impl ClauseLocations {
    fn entry_count(&self) -> usize {
        self.claim
            .len()
            .saturating_add(self.calls.len())
            .saturating_add(self.receiver_operands.len())
            .saturating_add(self.local_sources.len())
            .saturating_add(self.local_slots.len())
            .saturating_add(self.call_sources.len())
            .saturating_add(self.navigated_sources.len())
            .saturating_add(self.built_collection_sources.len())
    }

    fn shallow_bytes(&self) -> usize {
        use std::mem::size_of;

        self.claim
            .len()
            .saturating_mul(size_of::<ExpressionLocation>())
            .saturating_add(
                self.calls
                    .len()
                    .saturating_mul(size_of::<ExpressionLocation>()),
            )
            .saturating_add(
                self.receiver_operands
                    .len()
                    .saturating_mul(size_of::<ExpressionLocation>()),
            )
            .saturating_add(
                self.local_slots
                    .len()
                    .saturating_mul(size_of::<(ExpressionLocation, usize)>()),
            )
            .saturating_add(
                self.local_sources
                    .len()
                    .saturating_mul(size_of::<(ExpressionLocation, ExpressionLocation)>()),
            )
            .saturating_add(
                self.call_sources
                    .len()
                    .saturating_mul(size_of::<(ExpressionLocation, ExpressionLocation)>()),
            )
            .saturating_add(
                self.navigated_sources
                    .len()
                    .saturating_mul(size_of::<ExpressionLocation>()),
            )
            .saturating_add(
                self.built_collection_sources
                    .len()
                    .saturating_mul(size_of::<ExpressionLocation>()),
            )
    }

    fn new(
        package: &CheckedPackage,
        clause: &filament_checked::model::state_clause::CheckedStateClause,
    ) -> Self {
        let graph = package.checker_record().checked();
        let mut calls = std::collections::BTreeSet::new();
        let mut receiver_operands = std::collections::BTreeSet::new();
        let mut local_nodes = Vec::new();
        let mut bindings = std::collections::BTreeMap::new();
        let mut call_sources = std::collections::BTreeMap::new();
        let mut navigated_sources = std::collections::BTreeSet::new();
        let mut built_collection_sources = std::collections::BTreeSet::new();
        let mut pending = vec![clause.body().root()];
        while let Some(node) = pending.pop() {
            calls.insert(node.location().clone());
            match node.kind() {
                filament_checked::node::NodeKind::Local(slot) => {
                    local_nodes.push((*slot, node.location().clone()));
                    if *slot == 0 {
                        receiver_operands.insert(node.location().clone());
                    }
                }
                filament_checked::node::NodeKind::Let { slot, value, .. } => {
                    bindings.insert(*slot, node.at(*value).location().clone());
                }
                filament_checked::node::NodeKind::Call {
                    function,
                    arguments,
                } => {
                    if let Some(function) = package.checked().functions().functions().get(*function)
                    {
                        if let filament_checked::node::NodeKind::Local(slot) =
                            function.body().root().kind()
                        {
                            if let Some(argument) = arguments.get(*slot) {
                                call_sources.insert(
                                    node.location().clone(),
                                    node.at(*argument).location().clone(),
                                );
                            }
                        }
                    }
                }
                filament_checked::node::NodeKind::Collection { .. } => {
                    built_collection_sources.insert(node.location().clone());
                }
                filament_checked::node::NodeKind::Query { source, .. } => {
                    let source_node = node.at(*source);
                    let mut source_kind = source_node;
                    loop {
                        match source_kind.kind() {
                            filament_checked::node::NodeKind::Navigate { .. } => {
                                navigated_sources.insert(source_node.location().clone());
                                break;
                            }
                            filament_checked::node::NodeKind::Value(operand)
                            | filament_checked::node::NodeKind::Pre(operand)
                            | filament_checked::node::NodeKind::Coerce(operand, _) => {
                                source_kind = source_kind.at(*operand);
                            }
                            _ => break,
                        }
                    }
                }
                _ => {}
            }
            pending.extend(node.children());
        }
        let local_sources = local_nodes
            .iter()
            .filter_map(|(slot, location)| {
                bindings
                    .get(slot)
                    .cloned()
                    .map(|source| (location.clone(), source))
            })
            .collect();
        let local_slots = local_nodes
            .into_iter()
            .map(|(slot, location)| (location, slot))
            .collect();
        let mut claim = std::collections::BTreeSet::new();
        let mut pending = vec![clause.body().root()];
        while let Some(node) = pending.pop() {
            claim.insert(node.location().clone());
            let excluded_child = match node.kind() {
                filament_checked::node::NodeKind::Query { body, .. } => Some(node.at(*body)),
                filament_checked::node::NodeKind::Fold { step, .. } => Some(node.at(*step)),
                _ => None,
            };
            let excluded_key = excluded_child.and_then(|child| graph.node_key(child));
            pending.extend(node.children().into_iter().filter(|child| {
                excluded_key.is_none_or(|key| graph.node_key(*child) != Some(key))
            }));
        }
        Self {
            claim: Arc::new(claim),
            calls: Arc::new(calls),
            receiver_operands: Arc::new(receiver_operands),
            local_slots: Arc::new(local_slots),
            local_sources: Arc::new(local_sources),
            call_sources: Arc::new(call_sources),
            navigated_sources: Arc::new(navigated_sources),
            built_collection_sources: Arc::new(built_collection_sources),
        }
    }
}

impl JitClauseObserver<'_> {
    fn for_clause<'p>(
        package: &'p CheckedPackage,
        locations: &ClauseLocations,
        observation: ObservationIdentity,
        receiver: ObjectReference,
        context_invocation: Option<InvocationIdentity>,
        context_receiver_without_invocation: bool,
    ) -> JitClauseObserver<'p> {
        JitClauseObserver {
            package,
            observation,
            claim_locations: locations.claim.clone(),
            call_locations: locations.calls.clone(),
            receiver_operands: locations.receiver_operands.clone(),
            local_slots: locations.local_slots.clone(),
            local_sources: locations.local_sources.clone(),
            call_sources: locations.call_sources.clone(),
            navigated_sources: locations.navigated_sources.clone(),
            built_collection_sources: locations.built_collection_sources.clone(),
            receiver,
            context_invocation,
            context_receiver_without_invocation,
            active_binders: std::collections::BTreeMap::new(),
            call_stack: Vec::new(),
            report: NativeClauseReport::default(),
            source_paths: std::collections::BTreeMap::new(),
            stored_collection_paths: std::collections::BTreeMap::new(),
            sequence_origins: std::collections::BTreeMap::new(),
            sequence_sources: std::collections::BTreeMap::new(),
            computed_origins: std::collections::BTreeMap::new(),
            computed_sources: std::collections::BTreeMap::new(),
        }
    }

    fn visible_claim_event(&self, location: &ExpressionLocation) -> bool {
        self.claim_locations.contains(location)
    }

    fn operand_is_receiver(&self, operand: &ExpressionLocation) -> bool {
        let mut location = operand;
        loop {
            if self.receiver_operands.contains(location) {
                return true;
            }
            let Some(source) = self.local_sources.get(location) else {
                return false;
            };
            location = source;
        }
    }

    fn copy_path(
        storage: &mut Vec<filament_exact::StorageLease>,
        path: &RuntimeValuePath,
        exec: &EvalContext<'_>,
    ) -> Result<RuntimeValuePath, filament_exact::Stop> {
        let (copied, lease) = Self::copy_path_with_lease(path, exec)?;
        storage.try_reserve(1).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: storage
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<filament_exact::StorageLease>()),
            })
        })?;
        storage.push(lease);
        Ok(copied)
    }

    fn copy_path_with_lease(
        path: &RuntimeValuePath,
        exec: &EvalContext<'_>,
    ) -> Result<(RuntimeValuePath, filament_exact::StorageLease), filament_exact::Stop> {
        let mut bytes = std::mem::size_of::<RuntimeValuePath>()
            .saturating_add(
                path.steps
                    .len()
                    .saturating_mul(std::mem::size_of::<ValuePathStep>()),
            )
            .saturating_add(std::mem::size_of::<filament_exact::StorageLease>());
        for step in &path.steps {
            bytes = bytes.saturating_add(match step {
                ValuePathStep::Field(name) | ValuePathStep::Member(name) => name.len(),
                ValuePathStep::Reference(reference) => {
                    std::mem::size_of::<filament_exact::ObjectReference>()
                        .saturating_add(reference.object().as_str().len())
                        .saturating_add(reference.object_type().owner_chain().iter().fold(
                            0usize,
                            |total, part| {
                                total
                                    .saturating_add(part.package().len())
                                    .saturating_add(part.node().len())
                            },
                        ))
                }
                ValuePathStep::OptionValue | ValuePathStep::Index(_) => 0,
                ValuePathStep::MapKey(_) => std::mem::size_of::<Value>(),
            });
        }
        let bytes = u64::try_from(bytes).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?;
        let lease = exec.builder().reserve(bytes)?;
        let copied = copy_runtime_path(path, exec)?;
        Ok((copied, lease))
    }

    fn operand_path(
        &mut self,
        operand: &ExpressionLocation,
        exec: &EvalContext<'_>,
    ) -> Result<Option<RuntimeValuePath>, filament_exact::Stop> {
        let mut location = operand;
        loop {
            if let Some(path) = self.source_paths.get(location) {
                return Self::copy_path(&mut self.report.storage, path, exec).map(Some);
            }
            if let Some(slot) = self.local_slots.get(location) {
                if let Some(path) = self.active_binders.get(slot) {
                    return Self::copy_path(&mut self.report.storage, &path.0, exec).map(Some);
                }
            }
            let Some(source) = self.local_sources.get(location) else {
                return Ok(None);
            };
            location = source;
        }
    }

    fn source_origin<'a>(&'a self, location: &'a ExpressionLocation) -> &'a ExpressionLocation {
        let mut origin = location;
        while let Some(source) = self
            .local_sources
            .get(origin)
            .or_else(|| self.call_sources.get(origin))
        {
            origin = source;
        }
        origin
    }

    fn occurrence(
        &self,
        location: &ExpressionLocation,
    ) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
        fsl_eval::value::expression_locus(self.package, location)
    }
    fn runtime_source_occurrence(
        &self,
        location: &ExpressionLocation,
    ) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
        let graph = self.package.checked();
        let at = graph.occurrences().at(location);
        let occurrence = at
            .iter()
            .find(|(key, _)| {
                graph
                    .semantic_graph()
                    .node(key)
                    .and_then(|node| node.application())
                    .is_some()
            })
            .or_else(|| at.first())?;
        Some(filament_semantic_value::provenance::OccurrenceKey::new(
            occurrence.0.clone(),
            occurrence.1.clone(),
        ))
    }

    fn copy(value: &Value, exec: &EvalContext<'_>) -> Result<Value, filament_exact::Stop> {
        value.checked_copy(exec.bounds(), exec.builder())
    }

    fn reserve_event<T>(
        events: &mut Vec<T>,
        storage: &mut Vec<filament_exact::StorageLease>,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        let bytes = std::mem::size_of::<T>()
            .saturating_add(std::mem::size_of::<filament_exact::StorageLease>());
        let bytes = u64::try_from(bytes).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?;
        let lease = exec.builder().reserve(bytes)?;
        storage.try_reserve(1).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: storage
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<filament_exact::StorageLease>()),
            })
        })?;
        events.try_reserve(1).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: events
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<T>()),
            })
        })?;
        storage.push(lease);
        Ok(())
    }

    fn reserve_path_mapping(
        &mut self,
        location: &ExpressionLocation,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        if !self.source_paths.contains_key(location) {
            let bytes = std::mem::size_of::<(ExpressionLocation, RuntimeValuePath)>()
                .saturating_add(std::mem::size_of::<filament_exact::StorageLease>());
            let bytes = u64::try_from(bytes).map_err(|_| {
                filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                })
            })?;
            let lease = exec.builder().reserve(bytes)?;
            self.report.storage.try_reserve(1).map_err(|_| {
                filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: self
                        .report
                        .storage
                        .len()
                        .saturating_add(1)
                        .saturating_mul(std::mem::size_of::<filament_exact::StorageLease>()),
                })
            })?;
            self.report.storage.push(lease);
        }
        Ok(())
    }
}

fn copy_runtime_path(
    path: &RuntimeValuePath,
    exec: &EvalContext<'_>,
) -> Result<RuntimeValuePath, filament_exact::Stop> {
    let mut steps = Vec::new();
    steps.try_reserve_exact(path.steps.len()).map_err(|_| {
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: path
                .steps
                .len()
                .saturating_mul(std::mem::size_of::<ValuePathStep>()),
        })
    })?;
    for step in &path.steps {
        steps.push(match step {
            ValuePathStep::Field(name) => ValuePathStep::Field(name.clone()),
            ValuePathStep::OptionValue => ValuePathStep::OptionValue,
            ValuePathStep::Member(name) => ValuePathStep::Member(name.clone()),
            ValuePathStep::Index(index) => ValuePathStep::Index(*index),
            ValuePathStep::MapKey(key) => {
                ValuePathStep::MapKey(key.checked_copy(exec.bounds(), exec.builder())?)
            }
            ValuePathStep::Reference(reference) => ValuePathStep::Reference(reference.clone()),
        });
    }
    Ok(RuntimeValuePath {
        observation: path.observation.clone(),
        subject: path.subject.clone(),
        steps,
    })
}

impl fsl_plan::ExecutorObserver for JitClauseObserver<'_> {
    fn iteration_element(
        &mut self,
        source: &ExpressionLocation,
        binder: usize,
        position: Option<usize>,
        element: Option<&Value>,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        if !self.call_stack.is_empty() {
            return Ok(());
        }
        let (Some(position), Some(element)) = (position, element) else {
            self.active_binders.remove(&binder);
            return Ok(());
        };
        if self.navigated_sources.contains(source) {
            if let Value::Reference(reference) = element {
                let path = RuntimeValuePath {
                    observation: self.observation.clone(),
                    subject: ValuePathSubject::Object(reference.clone()),
                    steps: Vec::new(),
                };
                let (owned, lease) = Self::copy_path_with_lease(&path, exec)?;
                self.active_binders.insert(binder, (owned, lease));
            } else {
                self.active_binders.remove(&binder);
            }
            return Ok(());
        }
        let source_origin = self.source_origin(source);
        let mut indexed_source = source_origin;
        let mut index = position;
        while let Some(indices) = self.computed_origins.get(indexed_source) {
            let Some(mapped) = indices.get(index).copied() else {
                self.active_binders.remove(&binder);
                return Ok(());
            };
            index = mapped;
            let Some(parent) = self.computed_sources.get(indexed_source) else {
                self.active_binders.remove(&binder);
                return Ok(());
            };
            indexed_source = self.source_origin(parent);
        }
        let base = self
            .stored_collection_paths
            .get(source)
            .or_else(|| self.source_paths.get(source))
            .or_else(|| self.stored_collection_paths.get(indexed_source))
            .or_else(|| self.source_paths.get(indexed_source));
        let mut path = match base {
            Some(path) => copy_runtime_path(path, exec)?,
            None => {
                if !self.sequence_origins.contains_key(source)
                    && !self.sequence_origins.contains_key(source_origin)
                    && !self.built_collection_sources.contains(source)
                    && !self.built_collection_sources.contains(source_origin)
                {
                    self.active_binders.remove(&binder);
                    return Ok(());
                }
                let Some(occurrence) = self
                    .occurrence(indexed_source)
                    .or_else(|| self.occurrence(source_origin))
                    .or_else(|| self.occurrence(source))
                else {
                    self.active_binders.remove(&binder);
                    return Ok(());
                };
                RuntimeValuePath {
                    observation: self.observation.clone(),
                    subject: ValuePathSubject::Built(occurrence),
                    steps: Vec::new(),
                }
            }
        };
        if matches!(&path.subject, ValuePathSubject::Built(_)) {
            let index = u64::try_from(index).map_err(|_| {
                filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                })
            })?;
            path.steps.push(ValuePathStep::Index(index));
            if let Value::Reference(reference) = element {
                path.steps.push(ValuePathStep::Reference(reference.clone()));
            }
        } else if let Value::Reference(reference) = element {
            path.steps.push(ValuePathStep::Reference(reference.clone()));
        }
        let (owned, lease) = Self::copy_path_with_lease(&path, exec)?;
        self.active_binders.insert(binder, (owned, lease));
        Ok(())
    }

    fn sequence_origins(
        &mut self,
        location: &ExpressionLocation,
        element: &ExpressionLocation,
        indices: &[usize],
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        let bytes = std::mem::size_of::<(ExpressionLocation, Vec<usize>)>()
            .saturating_add(indices.len().saturating_mul(std::mem::size_of::<usize>()))
            .saturating_add(std::mem::size_of::<filament_exact::StorageLease>());
        let bytes = u64::try_from(bytes).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?;
        let lease = exec.builder().reserve(bytes)?;
        let mut saved = Vec::new();
        saved.try_reserve_exact(indices.len()).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: indices.len().saturating_mul(std::mem::size_of::<usize>()),
            })
        })?;
        saved.extend_from_slice(indices);
        self.report.storage.try_reserve(1).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: self
                    .report
                    .storage
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<filament_exact::StorageLease>()),
            })
        })?;
        self.report.storage.push(lease);
        self.sequence_origins.insert(location.clone(), saved);
        self.sequence_sources
            .insert(location.clone(), element.clone());
        Ok(())
    }

    fn computed_origins(
        &mut self,
        location: &ExpressionLocation,
        source: &ExpressionLocation,
        indices: &[usize],
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        let bytes = std::mem::size_of::<(ExpressionLocation, Vec<usize>)>()
            .saturating_add(indices.len().saturating_mul(std::mem::size_of::<usize>()))
            .saturating_add(std::mem::size_of::<filament_exact::StorageLease>());
        let bytes = u64::try_from(bytes).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?;
        let lease = exec.builder().reserve(bytes)?;
        let mut saved = Vec::new();
        saved.try_reserve_exact(indices.len()).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: indices.len().saturating_mul(std::mem::size_of::<usize>()),
            })
        })?;
        saved.extend_from_slice(indices);
        self.report.storage.try_reserve(1).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: self
                    .report
                    .storage
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<filament_exact::StorageLease>()),
            })
        })?;
        self.report.storage.push(lease);
        self.computed_origins.insert(location.clone(), saved);
        self.computed_sources
            .insert(location.clone(), source.clone());
        Ok(())
    }

    fn call_enter(
        &mut self,
        location: &ExpressionLocation,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        if self.call_locations.contains(location) {
            Self::reserve_event(&mut self.call_stack, &mut self.report.storage, exec)?;
            self.call_stack.push(location.clone());
        }
        Ok(())
    }

    fn call_exit(&mut self, location: &ExpressionLocation) -> Result<(), filament_exact::Stop> {
        if self.call_stack.last() == Some(location) {
            self.call_stack.pop();
        }
        Ok(())
    }

    fn decision(
        &mut self,
        location: &ExpressionLocation,
        value: bool,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        if self.visible_claim_event(location) {
            Self::reserve_event(&mut self.report.decisions, &mut self.report.storage, exec)?;
            self.report.decisions.push((location.clone(), value));
        }
        Ok(())
    }

    fn field_read(
        &mut self,
        location: &ExpressionLocation,
        operand: &ExpressionLocation,
        _record: &Value,
        field: &filament_checked::node::RecordField,
        _value: &Value,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        let path = if self.call_stack.is_empty() {
            self.operand_path(operand, exec)?.map(|mut path| {
                path.steps
                    .push(ValuePathStep::Field(field.name().to_owned()));
                path
            })
        } else {
            None
        };
        let read_path = path
            .as_ref()
            .map(|path| Self::copy_path(&mut self.report.storage, path, exec))
            .transpose()?;
        Self::reserve_event(&mut self.report.reads, &mut self.report.storage, exec)?;
        self.report.reads.push(ClauseRead {
            location: location.clone(),
            path: read_path,
        });
        if let Some(path) = &path {
            self.reserve_path_mapping(location, exec)?;
            let source_copy = Self::copy_path(&mut self.report.storage, path, exec)?;
            self.source_paths.insert(location.clone(), source_copy);
        }
        Ok(())
    }

    fn attribute_read(
        &mut self,
        location: &ExpressionLocation,
        operand: &ExpressionLocation,
        receiver: &filament_exact::ObjectReference,
        field: &filament_semantic_value::declaration::FieldRef,
        value: &Value,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        let operand_path = if self.call_stack.is_empty() {
            self.operand_path(operand, exec)?
        } else {
            None
        };
        let invocation_receiver = operand_path.as_ref().is_some_and(|path| {
            path.steps.is_empty()
                && matches!(
                    &path.subject,
                    ValuePathSubject::Invocation {
                        binding: InvocationBinding::Receiver,
                        ..
                    }
                )
        });
        let path = if self.call_stack.is_empty() {
            match operand_path {
                Some(mut path) => {
                    if invocation_receiver {
                        path.steps.push(ValuePathStep::Field(field.name.to_owned()));
                    } else {
                        let direct_object = path.steps.is_empty()
                            && matches!(
                                &path.subject,
                                ValuePathSubject::Object(object) if object == receiver
                            );
                        let already_referenced = matches!(
                            path.steps.last(),
                            Some(ValuePathStep::Reference(object)) if object == receiver
                        );
                        if !direct_object && !already_referenced {
                            path.steps.push(ValuePathStep::Reference(receiver.clone()));
                        }
                        path.steps
                            .push(ValuePathStep::Member(field.name.to_owned()));
                    }
                    Some(path)
                }
                None if self.context_invocation.is_some()
                    && receiver == &self.receiver
                    && self.operand_is_receiver(operand) =>
                {
                    Some(RuntimeValuePath {
                        observation: self.observation.clone(),
                        subject: ValuePathSubject::Invocation {
                            invocation: self.context_invocation.clone().expect("checked above"),
                            binding: InvocationBinding::Receiver,
                        },
                        steps: vec![ValuePathStep::Field(field.name.to_owned())],
                    })
                }
                None if self.context_receiver_without_invocation
                    && receiver == &self.receiver
                    && self.operand_is_receiver(operand) =>
                {
                    None
                }
                None => Some(RuntimeValuePath {
                    observation: self.observation.clone(),
                    subject: ValuePathSubject::Object(receiver.clone()),
                    steps: vec![ValuePathStep::Member(field.name.to_owned())],
                }),
            }
        } else {
            None
        };
        let read_path = path
            .as_ref()
            .map(|path| Self::copy_path(&mut self.report.storage, path, exec))
            .transpose()?;
        Self::reserve_event(&mut self.report.reads, &mut self.report.storage, exec)?;
        self.report.reads.push(ClauseRead {
            location: location.clone(),
            path: read_path,
        });
        if let Some(path) = &path {
            self.reserve_path_mapping(location, exec)?;
            let source_copy = Self::copy_path(&mut self.report.storage, &path, exec)?;
            self.source_paths.insert(location.clone(), source_copy);
        }
        if matches!(value, Value::Collection(_)) {
            let Some(path) = path else {
                return Ok(());
            };
            let context_field = match (&path.subject, path.steps.as_slice()) {
                (
                    ValuePathSubject::Invocation {
                        binding: InvocationBinding::Receiver,
                        ..
                    },
                    [ValuePathStep::Field(name)],
                ) => name == &field.name,
                _ => false,
            };
            let stored = if context_field {
                path
            } else {
                RuntimeValuePath {
                    observation: self.observation.clone(),
                    subject: ValuePathSubject::Object(receiver.clone()),
                    steps: vec![ValuePathStep::Member(field.name.clone())],
                }
            };
            let stored_copy = Self::copy_path(&mut self.report.storage, &stored, exec)?;
            self.stored_collection_paths
                .insert(location.clone(), stored_copy);
        }
        Ok(())
    }

    fn comparison(
        &mut self,
        location: &ExpressionLocation,
        left: &Value,
        right: &Value,
        result: bool,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        if !self.visible_claim_event(location) {
            return Ok(());
        }
        let Some(comparison) = self.occurrence(location) else {
            return Ok(());
        };
        Self::reserve_event(&mut self.report.comparisons, &mut self.report.storage, exec)?;
        self.report.comparisons.push((
            location.clone(),
            ComparisonReport {
                comparison,
                operands: [Self::copy(left, exec)?, Self::copy(right, exec)?],
                result,
            },
        ));
        Ok(())
    }

    fn quantifier_stop(
        &mut self,
        location: &ExpressionLocation,
        source_location: Option<&ExpressionLocation>,
        index: usize,
        element: &Value,
        result: bool,
        exec: &EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        if !self.visible_claim_event(location) {
            return Ok(());
        }
        let Some(source) = source_location else {
            return Ok(());
        };
        let Some(quantifier) = self.occurrence(location) else {
            return Ok(());
        };
        let source_origin = self.source_origin(source);
        let mut indexed_source = source_origin;
        let mut original_index = index;
        let mut computed = false;
        while let Some(indices) = self.computed_origins.get(indexed_source) {
            let Some(mapped) = indices.get(original_index).copied() else {
                break;
            };
            original_index = mapped;
            let Some(parent) = self.computed_sources.get(indexed_source) else {
                break;
            };
            indexed_source = self.source_origin(parent);
            computed = true;
        }
        let source_occurrence = if computed {
            self.runtime_source_occurrence(indexed_source)
        } else if self.built_collection_sources.contains(indexed_source) {
            self.occurrence(indexed_source)
                .or_else(|| self.runtime_source_occurrence(indexed_source))
        } else if self.call_sources.contains_key(source) {
            // A transparent call's result keeps the built source occurrence
            // behind its argument. The argument can itself be a let-local,
            // so follow aliases before falling back to the call occurrence.
            self.runtime_source_occurrence(indexed_source)
                .or_else(|| self.occurrence(source))
        } else if self.local_sources.contains_key(source) {
            self.runtime_source_occurrence(source)
        } else {
            self.sequence_sources
                .get(source_origin)
                .and_then(|element| self.occurrence(element))
                .or_else(|| self.occurrence(source))
                .or_else(|| self.occurrence(source_origin))
        };
        let index = original_index;
        let index = u64::try_from(index).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?;
        let source_path = self
            .stored_collection_paths
            .get(indexed_source)
            .or_else(|| self.source_paths.get(indexed_source))
            .or_else(|| self.stored_collection_paths.get(source))
            .or_else(|| self.source_paths.get(source))
            .or_else(|| self.stored_collection_paths.get(source_origin))
            .or_else(|| self.source_paths.get(source_origin));
        let mut value_path = match (source_path, source_occurrence) {
            (Some(path), _) => Self::copy_path(&mut self.report.storage, path, exec)?,
            (None, Some(source_occurrence)) => RuntimeValuePath {
                observation: self.observation.clone(),
                subject: ValuePathSubject::Built(source_occurrence),
                steps: Vec::new(),
            },
            (None, None) => return Ok(()),
        };
        if matches!(value_path.subject, ValuePathSubject::Built(_)) {
            value_path.steps.push(ValuePathStep::Index(index));
        }
        Self::reserve_event(&mut self.report.stops, &mut self.report.storage, exec)?;
        self.report.stops.push((
            location.clone(),
            StopReport {
                quantifier,
                index,
                element: Self::copy(element, exec)?,
                value_path,
            },
        ));
        let _ = result;
        Ok(())
    }
}

/// The just-in-time backend (ADR-029 EB-1): it translates the entries inside
/// [`coverage`] and lists every other selected entry unsupported.
#[derive(Clone, Copy, Debug, Default)]
pub struct Jit;

/// One translated function.
struct Compiled {
    entry: Entry,
    /// The runtime representation of each parameter, or `None` when its
    /// checked type is outside the backend's value coverage.
    parameters: Vec<Option<RegisterKind>>,
    result_is_boolean: bool,
    result_is_integer: bool,
    /// Where an evaluation that stops before the body reports: the body root.
    site: ExpressionLocation,
    /// The function the root frame of a call records, or `None` for a state
    /// clause.
    callee: Option<NodeKey>,
}

/// What [`Jit`] prepared: the translated functions and the unsupported
/// entries, with the executable memory behind the former.
///
/// Workers can share this value. Each call uses its own execution context and
/// frame, and the published code is immutable.
///
/// A callable entry borrows the value that holds its code:
///
/// ```compile_fail,E0505
/// use fsl_foundation::QualifiedName;
/// use fsl_jit::PreparedJit;
/// fn held(prepared: PreparedJit<'_>, name: &QualifiedName) {
///     let entry = prepared.entry(name).expect("an entry");
///     drop(prepared);
///     let _ = entry.name();
/// }
/// ```
///
/// The control uses the entry within the borrow:
///
/// ```
/// use fsl_foundation::QualifiedName;
/// use fsl_jit::PreparedJit;
/// fn within(prepared: PreparedJit<'_>, name: &QualifiedName) {
///     let entry = prepared.entry(name).expect("an entry");
///     let _ = entry.name();
///     drop(prepared);
/// }
/// ```
///
/// The frame type is private to `exec`:
///
/// ```compile_fail
/// use fsl_jit::exec::EntryFrame;
/// ```
pub struct PreparedJit<'p> {
    package: &'p CheckedPackage,
    generated_code_bytes: u64,
    executable_allocation_request_bytes: u64,
    #[cfg(feature = "test-support")]
    call_checkpoint: Option<Box<dyn Fn(CallCheckpoint) + Send + Sync>>,
    compiled: BTreeMap<QualifiedName, Compiled>,
    compiled_clauses: BTreeMap<QualifiedName, Compiled>,
    clause_locations: BTreeMap<QualifiedName, ClauseLocations>,
    unsupported: Vec<(EntrySelection, UnsupportedEntry)>,
    // Keep executable memory before the operand pool in declaration order so
    // the machine is freed before embedded record addresses can be invalidated.
    _machine: Option<Mutex<Machine>>,
    pool: OperandPool<'p>,
}

/// Reached boundaries of one prepared invocation.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum CallCheckpoint {
    /// One native kernel operation succeeded.
    KernelOperation,
    /// The actual native result was copied.
    ResultCopied,
}

/// A callable entry of a [`PreparedJit`], valid while the value is borrowed.
pub struct CallableEntry<'a> {
    prepared: &'a PreparedJit<'a>,
    name: &'a QualifiedName,
}

impl<'a> CallableEntry<'a> {
    /// The entry's function name.
    #[must_use]
    pub fn name(&self) -> &QualifiedName {
        self.name
    }

    /// Call the entry as [`PreparedJit::call_with_exec`] does.
    ///
    /// # Errors
    /// As [`PreparedEntries::call`].
    #[implements("FR-294-AC-4", "FR-294-AC-9")]
    pub fn call(
        &self,
        arguments: &[Value],
        environment: &ObjectEnvironment,
        limits: &CallLimits,
        exec: &mut EvalContext<'_>,
        run: &mut SuppliedRun,
    ) -> Result<Evaluation, CallFailure> {
        // The route's own cancellation handle, which its bounds poll.
        let cancel = exec.bounds().cancel();
        self.prepared.call_with_exec(PreparedCall {
            entry: self.name,
            arguments,
            environment,
            limits,
            ctx: exec,
            run,
            cancel,
        })
    }
}

fn executable_memory_refusal(selection: &EntrySelection) -> (EntrySelection, UnsupportedEntry) {
    (
        selection.clone(),
        UnsupportedEntry {
            backend: ExecutionBackendChoice::Jit,
            cause: UnsupportedCause::EnvironmentRefused(
                EnvironmentRefusal::ExecutableMemoryRefused,
            ),
        },
    )
}

fn refused_prepared<'p>(
    package: &'p CheckedPackage,
    entries: &[EntrySelection],
) -> PreparedJit<'p> {
    PreparedJit {
        package,
        generated_code_bytes: 0,
        executable_allocation_request_bytes: 0,
        #[cfg(feature = "test-support")]
        call_checkpoint: None,
        compiled: BTreeMap::new(),
        compiled_clauses: BTreeMap::new(),
        clause_locations: BTreeMap::new(),
        pool: OperandPool::new(),
        unsupported: entries.iter().map(executable_memory_refusal).collect(),
        _machine: None,
    }
}

impl Jit {
    #[implements("FR-279-AC-6", "FR-294-AC-3", "FR-560-AC-3", "FR-1054-AC-2")]
    fn prepare_using<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
        executable_memory_permitted: impl FnOnce() -> bool,
    ) -> Result<PreparedJit<'p>, PrepareFailure> {
        if let Some(cause) = cancel.cause() {
            return Err(PrepareFailure::Cancelled(cause));
        }
        if !executable_memory_permitted() {
            return Ok(refused_prepared(package, entries));
        }
        if let Some(cause) = cancel.cause() {
            return Err(PrepareFailure::Cancelled(cause));
        }
        let mut meter = PrepareSteps::new(limits, cancel);
        // Executable-memory refusal applies to every selected entry: the JIT
        // has no callable code for any of them, but this is an environment
        // refusal rather than an invariant fault.
        let (mut machine, shim) = match Machine::new() {
            Ok(machine) => machine,
            Err(crate::exec::MachineError::ExecutableMemoryRefused) => {
                return Ok(refused_prepared(package, entries));
            }
            Err(crate::exec::MachineError::Unavailable) => {
                return Err(fault("jit-host-code-generator-unavailable"));
            }
        };
        let mut ops = Vec::new();
        let mut pool = OperandPool::new();
        let mut unsupported = Vec::new();
        let mut translated = Vec::new();
        let mut translated_clauses = Vec::new();
        let graph = package.checker_record();
        let indices: BTreeMap<_, _> = (0..)
            .map_while(|index| graph.function_identity_at(index).map(|key| (key, index)))
            .collect();
        let mut seen = std::collections::BTreeSet::new();
        let mut roots = Vec::new();
        let mut requests = Vec::new();
        for selection in entries {
            if selection.kind() == EntryKind::Expression {
                unsupported.push((
                    selection.clone(),
                    UnsupportedEntry {
                        backend: ExecutionBackendChoice::Jit,
                        cause: UnsupportedCause::Untranslatable {
                            construct: UntranslatableConstruct::ExpressionForm(
                                "standalone-expression-entry".into(),
                            ),
                            location: filament_eval::UntranslatableLocation::Expression(
                                ExpressionLocation::at(ExpressionOwner::Expression, &[]),
                            ),
                        },
                    },
                ));
                continue;
            }
            let Some(name) = selection.name() else {
                continue;
            };
            if !seen.insert((selection.kind() == EntryKind::Clause, name.clone())) {
                continue;
            }
            let name_string = name.render_double_colon();
            if selection.kind() == EntryKind::Clause {
                let Some(clause) = graph.checked().state_clause(&name_string) else {
                    continue;
                };
                let params = clause
                    .parameters()
                    .iter()
                    .enumerate()
                    .map(|(_, (_, ty))| fsl_plan::Rep::for_type(ty))
                    .collect();
                roots.push(fsl_plan::Root::Body {
                    params,
                    body: clause.body().root(),
                });
                requests.push((selection, name.clone(), None));
            } else {
                let Some(callable) = graph.checked().functions().callable(&name_string) else {
                    continue;
                };
                let index = *indices
                    .get(callable.identity())
                    .ok_or_else(|| fault("jit-callable-without-index"))?;
                roots.push(fsl_plan::Root::Function(index));
                requests.push((selection, name.clone(), Some(index)));
            }
        }
        let lowered = fsl_plan::lower(graph, &roots, coverage(), &mut meter)?;
        let mut functions = Vec::new();
        let mut requested = Vec::new();
        for ((selection, name, index), result) in requests.into_iter().zip(lowered.roots) {
            match result {
                Ok(id) => {
                    functions.push(id);
                    requested.push((name, index));
                }
                Err(outside) => {
                    unsupported.push((selection.clone(), untranslatable(outside, graph.checked())?))
                }
            }
        }
        let emitted = crate::emit_plan::emit(
            machine.module(),
            &shim,
            lowered.plan,
            &functions,
            &mut ops,
            &mut pool,
            &mut meter,
        )?;
        for ((name, index), entry) in requested.into_iter().zip(emitted) {
            if let Some(index) = index {
                translated.push((name, index, entry));
            } else {
                translated_clauses.push((name, entry));
            }
        }
        if let Some(cause) = cancel.cause() {
            return Err(PrepareFailure::Cancelled(cause));
        }
        match machine.finalize() {
            Ok(()) => {}
            Err(crate::exec::MachineError::ExecutableMemoryRefused) => {
                return Ok(refused_prepared(package, entries));
            }
            Err(crate::exec::MachineError::Unavailable) => {
                return Err(fault("jit-finalize-definitions"));
            }
        }
        let mut compiled = BTreeMap::new();
        let mut compiled_clauses = BTreeMap::new();
        let mut clause_locations = BTreeMap::new();
        for (name, index, entry) in translated {
            let (Some(function), Some(callable)) = (
                graph.checked().functions().function_state(index),
                graph
                    .checked()
                    .functions()
                    .callable(&name.render_double_colon()),
            ) else {
                return Err(fault("jit-callable-vanished"));
            };
            compiled.insert(
                name,
                Compiled {
                    entry: machine.entry(entry.id, callable.parameters().len(), entry.signature),
                    parameters: callable
                        .parameters()
                        .iter()
                        .map(|(_, ty)| register_kind(ty))
                        .collect(),
                    result_is_boolean: entry.result_is_boolean,
                    result_is_integer: entry.result_is_integer,
                    site: function.body().location().clone(),
                    callee: Some(callable.identity().clone()),
                },
            );
        }
        for (name, entry) in translated_clauses {
            let Some(clause) = graph.checked().state_clause(&name.render_double_colon()) else {
                return Err(fault("jit-clause-vanished"));
            };
            compiled_clauses.insert(
                name.clone(),
                Compiled {
                    entry: machine.entry(entry.id, clause.parameters().len(), entry.signature),
                    parameters: clause
                        .parameters()
                        .iter()
                        .enumerate()
                        .map(|(_, (_, value_type))| register_kind(value_type))
                        .collect(),
                    result_is_boolean: entry.result_is_boolean,
                    result_is_integer: entry.result_is_integer,
                    site: clause.body().root().location().clone(),
                    callee: None,
                },
            );
            clause_locations.insert(name, ClauseLocations::new(package, clause));
        }
        if let Some(cause) = cancel.cause() {
            return Err(PrepareFailure::Cancelled(cause));
        }
        Ok(PreparedJit {
            package,
            generated_code_bytes: meter.code_bytes(),
            executable_allocation_request_bytes: machine.executable_allocation_request_bytes(),
            #[cfg(feature = "test-support")]
            call_checkpoint: None,
            compiled,
            compiled_clauses,
            clause_locations,
            pool,
            unsupported,
            _machine: Some(Mutex::new(machine)),
        })
    }

    /// Prepare with a test-supplied executable-memory permission decision.
    /// A denied request follows FR-560's normal per-entry refusal path.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn prepare_with_executable_memory_provider_for_test<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
        provider: impl FnOnce() -> bool,
    ) -> Result<PreparedJit<'p>, PrepareFailure> {
        self.prepare_using(package, entries, limits, cancel, provider)
    }
}

impl ExecutionBackend for Jit {
    #[implements("FR-296-AC-6", "FR-279-AC-7")]
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = PreparedJit<'p>;

    fn prepare<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<PreparedJit<'p>, PrepareFailure> {
        self.prepare_using(package, entries, limits, cancel, || true)
    }
}

fn untranslatable(
    outside: Outside,
    graph: &filament_checked::CheckedGraph,
) -> Result<UnsupportedEntry, PrepareFailure> {
    Ok(UnsupportedEntry {
        backend: ExecutionBackendChoice::Jit,
        cause: UnsupportedCause::Untranslatable {
            construct: outside.construct,
            location: outside.location.into_untranslatable_location(graph)?,
        },
    })
}

/// The evaluation a stop gives, as the interpreter gives it: the kernel's stop
/// as the outcome, with the execution's record of where it arose. A cancel or
/// deadline stop is such an outcome too and is never a verdict; a checked
/// invariant is a fault.
fn stopped(
    stop: Stop,
    location: Option<ExpressionLocation>,
    record: Box<StopRecord>,
    peak_live_occurrences: u64,
) -> Result<Evaluation, CallFailure> {
    if let Stop::Semantic(SemanticStop::Refused(Refusal::CheckedInvariant { cause })) = stop {
        return Err(CallFailure::Fault(InternalFault::from_kernel(
            "S6a",
            "checked-program-invariant",
            cause,
        )));
    }
    Ok(Evaluation {
        outcome: FamilyOutcome::Evaluated(Outcome::Stopped(stop)),
        location,
        losses: Vec::new(),
        stop: Some(record),
        peak_live_occurrences,
    })
}

/// A stop that arises before the entry runs: cancellation observed there is
/// the call failure of a call that never began; anything else is the
/// evaluation's stop.
fn stopped_before_entry(
    stop: Stop,
    site: &ExpressionLocation,
    exec: &EvalContext<'_>,
    peak_live_occurrences: u64,
) -> Result<Evaluation, CallFailure> {
    if let Stop::Cancelled { cause } = stop {
        return Err(CallFailure::Cancelled(cause));
    }
    let record = Box::new(exec.stop_record(Some(&stop), None));
    stopped(stop, Some(site.clone()), record, peak_live_occurrences)
}

/// Check every authored clause population before generated evaluation, in the
/// same population-key and observation order as the interpreter's preflight.
/// Reaches may be short-circuited by a Boolean parent, but an over-bound
/// selected observation refuses the clause before any body node runs.
#[implements("FR-380-AC-7", "FR-560-AC-5")]
fn authored_population_preflight(
    clause: &filament_checked::model::state_clause::CheckedStateClause,
    observations: &AdmittedObservations,
) -> Result<Option<Refusal>, InternalFault> {
    let mut maxima = BTreeMap::new();
    for bound in clause.population_bounds() {
        maxima
            .entry(&bound.population)
            .and_modify(|maximum: &mut u64| *maximum = (*maximum).min(bound.maximum))
            .or_insert(bound.maximum);
    }
    let environments = [&observations.current, &observations.pre, &observations.post];
    for (population, maximum) in maxima {
        let key = fsl_semantics::model::key::PopulationKey::from_declaration(population);
        for observation in environments.into_iter().flatten() {
            let Some(count) = observation
                .environment
                .population_size(&key)
                .filter(|count| *count > maximum)
            else {
                continue;
            };
            let bound = CardinalityBound::new(0, maximum)
                .map_err(|_| InternalFault::new("S6a", "authored-population-bound-invalid"))?;
            return Ok(Some(Refusal::CardinalityOutOfBound {
                violation: BoundViolation::AboveMaximum,
                kind: CollectionKind::Set,
                bound,
                count,
            }));
        }
    }
    Ok(None)
}

impl PreparedEntries for PreparedJit<'_> {
    fn unsupported(&self) -> &[(EntrySelection, UnsupportedEntry)] {
        &self.unsupported
    }

    #[implements("NFR-130-AC-4", "NFR-130-AC-5")]
    fn call(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure> {
        self.call_with_exec(request)
    }

    #[implements("FR-568-AC-3", "FR-560-AC-5")]
    fn evaluate(
        &self,
        clause: &QualifiedName,
        input: &AdmittedObservations,
        limits: &CallLimits,
        exec: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        <Self as PreparedEntries>::evaluate_clause(self, clause, input, limits, exec, cancel)
            .map(|clause| clause.evaluation)
    }

    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        input: &AdmittedObservations,
        limits: &CallLimits,
        exec: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<ClauseEvaluation, CallFailure> {
        if let Some(cause) = cancel.cause() {
            return Err(CallFailure::Cancelled(cause));
        }
        if let Some((_, reason)) = self.unsupported.iter().find(|(selection, _)| {
            selection.kind() == EntryKind::Clause && selection.name() == Some(clause)
        }) {
            return Err(match reason.checked_copy(exec.bounds(), exec.builder()) {
                Ok(reason) => CallFailure::Unsupported(reason),
                Err(Stop::Cancelled { cause }) => CallFailure::Cancelled(cause),
                Err(stop) => CallFailure::Storage { parameter: 0, stop },
            });
        }
        let Some(compiled) = self.compiled_clauses.get(clause) else {
            return Err(InputRefusal::UnknownClause(clause.render_double_colon()).into());
        };
        let locations = self
            .clause_locations
            .get(clause)
            .ok_or_else(|| InputRefusal::UnknownClause(clause.render_double_colon()))?;
        let graph = self.package.checker_record().checked();
        let checked_clause = graph
            .state_clause(&clause.render_double_colon())
            .ok_or_else(|| InputRefusal::UnknownClause(clause.render_double_colon()))?;
        if input.clause != *checked_clause.identity() {
            return Err(InputRefusal::ObservationsMismatch.into());
        }
        let self_value = Value::Reference(input.self_object.clone());
        let mut owned_arguments = Vec::with_capacity(checked_clause.parameters().len());
        for (position, (name, _)) in checked_clause.parameters().iter().enumerate() {
            let value = match (position, name.as_str()) {
                (0, _) => &self_value,
                (_, "result") => input
                    .result
                    .as_ref()
                    .ok_or(InputRefusal::ObservationsMismatch)?,
                _ => input
                    .parameters
                    .iter()
                    .find(|(parameter, _)| parameter == name)
                    .map(|(_, value)| value)
                    .ok_or(InputRefusal::ObservationsMismatch)?,
            };
            owned_arguments.push(value);
        }
        let selected_observation = match checked_clause.observation() {
            filament_checked::model::observation::Observation::Current => input.current.as_ref(),
            filament_checked::model::observation::Observation::Pre => input.pre.as_ref(),
            filament_checked::model::observation::Observation::Post => input.post.as_ref(),
        }
        .ok_or(InputRefusal::ObservationsMismatch)?;
        let observation = ObservationIdentity {
            authority: selected_observation.identity.authority.clone(),
            identity: selected_observation.identity.identity.clone(),
        };
        let pre = input.pre.as_ref().map(|document| ObservationIdentity {
            authority: document.identity.authority.clone(),
            identity: document.identity.identity.clone(),
        });
        let receiver_subject =
            match input.self_kind {
                fsl_semantics::model::observation::SelfKind::Object => {
                    Some(ValuePathSubject::Object(input.self_object.clone()))
                }
                fsl_semantics::model::observation::SelfKind::Context => input
                    .invocation
                    .as_ref()
                    .map(|invocation| ValuePathSubject::Invocation {
                        invocation: InvocationIdentity::Observation(ObservationIdentity {
                            authority: invocation.authority.clone(),
                            identity: invocation.identity.clone(),
                        }),
                        binding: InvocationBinding::Receiver,
                    }),
            };
        let receiver_path = receiver_subject.map(|subject| RuntimeValuePath {
            observation: observation.clone(),
            subject,
            steps: Vec::new(),
        });
        let context_invocation =
            if input.self_kind == fsl_semantics::model::observation::SelfKind::Context {
                input.invocation.as_ref().map(|invocation| {
                    InvocationIdentity::Observation(ObservationIdentity {
                        authority: invocation.authority.clone(),
                        identity: invocation.identity.clone(),
                    })
                })
            } else {
                None
            };
        let arguments: Vec<&Value> = owned_arguments;
        let mut observer = JitClauseObserver::for_clause(
            &self.package,
            locations,
            observation.clone(),
            input.self_object.clone(),
            context_invocation,
            input.self_kind == fsl_semantics::model::observation::SelfKind::Context
                && input.invocation.is_none(),
        );
        let evaluation = self.run_entry(
            compiled,
            &arguments,
            Some(&selected_observation.environment),
            (limits.session.held, limits.session.live_occurrences),
            Some((checked_clause, input)),
            true,
            Some(&mut observer),
            exec,
        )?;
        let completed = matches!(
            &evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(_))
        );
        let stopped_call = (!completed)
            .then(|| observer.call_stack.last().cloned())
            .flatten();
        observer.report.stopped_call = stopped_call;
        Ok(ClauseEvaluation::from_native(
            evaluation,
            observation,
            pre,
            receiver_path,
            observer.report,
        ))
    }

    #[implements("FR-279-AC-6", "FR-294-AC-3")]
    fn evaluate_expression(
        &self,
        _expression: &filament_checked::model::expression::ExpressionRecord,
        _arguments: &[Value],
        _environment: &ObjectEnvironment,
        _limits: &CallLimits,
        exec: &mut EvalContext<'_>,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        if let Some(cause) = cancel.cause() {
            return Err(CallFailure::Cancelled(cause));
        }
        if let Some((_, reason)) = self
            .unsupported
            .iter()
            .find(|(selection, _)| selection.kind() == EntryKind::Expression)
        {
            return unsupported_copy(reason, exec);
        }
        Err(CallFailure::Unsupported(UnsupportedEntry {
            backend: ExecutionBackendChoice::Jit,
            cause: UnsupportedCause::Untranslatable {
                construct: UntranslatableConstruct::ExpressionForm(
                    "standalone-expression-entry".into(),
                ),
                location: filament_eval::UntranslatableLocation::Expression(
                    ExpressionLocation::at(ExpressionOwner::Expression, &[]),
                ),
            },
        }))
    }
}

impl<'p> PreparedJit<'p> {
    /// Generated code bytes admitted by the preparation limits.
    #[implements("FR-294-AC-6")]
    #[must_use]
    pub const fn generated_code_bytes(&self) -> u64 {
        self.generated_code_bytes
    }

    /// Bytes the system JIT provider requested for executable segments.
    #[must_use]
    pub const fn executable_allocation_request_bytes(&self) -> u64 {
        self.executable_allocation_request_bytes
    }

    /// Number of immutable operand records retained with this prepared value.
    pub fn retained_operand_records(&self) -> usize {
        self.pool.record_count()
    }

    /// Shallow sizes of retained operand records, excluding dynamic payloads
    /// and allocator metadata.
    pub const fn retained_operand_shallow_bytes(&self) -> u64 {
        self.pool.shallow_record_bytes()
    }

    /// Number of retained clause location and alias entries.
    pub fn retained_clause_metadata_entries(&self) -> usize {
        self.clause_locations
            .values()
            .fold(0usize, |total, locations| {
                total.saturating_add(locations.entry_count())
            })
    }

    /// Shallow byte sizes of retained clause-location entries, excluding
    /// allocator nodes, shared location-path allocations, and owner strings.
    pub fn retained_clause_metadata_shallow_bytes(&self) -> u64 {
        self.clause_locations
            .values()
            .fold(0u64, |total, locations| {
                total.saturating_add(u64::try_from(locations.shallow_bytes()).unwrap_or(u64::MAX))
            })
    }

    /// The callable entry of the translated function `name`, borrowed from
    /// this value: the code it enters is freed when the value drops.
    #[must_use]
    pub fn entry<'a>(&'a self, name: &'a QualifiedName) -> Option<CallableEntry<'a>>
    where
        'p: 'a,
    {
        // SAFETY-free: the borrow of `self` ties the entry to the memory.
        self.compiled.contains_key(name).then(|| CallableEntry {
            prepared: self.shrink(),
            name,
        })
    }

    fn shrink<'a>(&'a self) -> &'a PreparedJit<'a>
    where
        'p: 'a,
    {
        self
    }

    /// Record `parameters` and `returns_u32` as the signature of the entry
    /// `name` in place of the real one (a test hook for FR-568-AC-3): a call
    /// on it then returns `Fault` without entering the code.
    #[cfg(feature = "test-support")]
    pub fn record_signature_for_test(
        &mut self,
        name: &QualifiedName,
        parameters: u8,
        returns_u32: bool,
    ) {
        if let Some(compiled) = self.compiled.get_mut(name) {
            compiled.entry = compiled
                .entry
                .with_recorded_signature(crate::exec::Signature::for_test(parameters, returns_u32));
        }
    }

    /// Replace the entry `name` with one returning a status outside the
    /// closed status type (a test hook for FR-568-AC-3).
    #[cfg(feature = "test-support")]
    pub fn return_out_of_range_status_for_test(&mut self, name: &QualifiedName) {
        if let Some(compiled) = self.compiled.get_mut(name) {
            compiled.entry = compiled.entry.returning_out_of_range_status();
        }
    }

    /// The signature recorded at generation for the entry `name`, as its
    /// parameter count and whether it returns a `u32`.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn recorded_signature_for_test(&self, name: &QualifiedName) -> Option<(u8, bool)> {
        self.compiled
            .get(name)
            .map(|compiled| compiled.entry.recorded().shape())
    }

    /// [`PreparedEntries::call`] under a caller-owned execution context and
    /// supplied-value `run`, with the contract of
    /// `CheckedPackageEvaluation::call_supplied`. The context's one step
    /// counter advances at each kernel shim call and cancellation is polled
    /// there; no charge schedule is mirrored.
    ///
    /// # Errors
    /// As [`PreparedEntries::call`].
    #[implements("NFR-130-AC-4", "NFR-130-AC-5", "FR-294-AC-4")]
    #[implements("FR-568-AC-3")]
    pub fn call_with_exec(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure> {
        let PreparedCall {
            entry: function,
            arguments,
            environment,
            limits,
            ctx: exec,
            run,
            cancel,
        } = request;
        if let Some(cause) = cancel.cause() {
            return Err(CallFailure::Cancelled(cause));
        }
        if let Some((_, reason)) = self.unsupported.iter().find(|(selection, _)| {
            selection.kind() == EntryKind::Function && selection.name() == Some(function)
        }) {
            return unsupported_copy(reason, exec);
        }
        let graph = self.package.checker_record();
        let callable = graph
            .checked()
            .functions()
            .callable(&function.render_double_colon())
            .ok_or_else(|| InputRefusal::UnknownFunction(function.render_double_colon()))?;
        // A function the caller did not select at `prepare` has no generated
        // code, and this backend never runs what it did not translate
        // (FR-296): it is a caller condition, refused as an unknown entry of
        // this prepared value, not a backend fault.
        let Some(compiled) = self.compiled.get(function) else {
            return Err(InputRefusal::UnknownFunction(function.render_double_colon()).into());
        };
        admit_arguments(
            callable.parameters(),
            arguments,
            environment,
            graph.scope().types(),
            run,
            exec.bounds(),
            exec.builder(),
        )?;
        let arguments: Vec<&Value> = arguments.iter().collect();
        let initial_live_occurrences = match frame_occurrences(&arguments, exec) {
            Ok(count) => count,
            Err(stop) => return stopped_before_entry(stop, &compiled.site, exec, 0),
        };
        let live = match crate::kernel::admit_live_frame(
            limits.session.held,
            initial_live_occurrences,
            limits.session.live_occurrences,
        ) {
            Ok(live) => live,
            Err(stop) => {
                return stopped_before_entry(stop, &compiled.site, exec, limits.session.held)
            }
        };
        self.run_entry(
            compiled,
            &arguments,
            Some(environment),
            (live, limits.session.live_occurrences),
            None,
            false,
            None,
            exec,
        )
    }

    /// Run the translated `compiled` over `arguments` with the root frame
    /// recorded on the execution's frame stack, and release that frame when
    /// the run ends.
    fn run_entry<'call, 'e>(
        &'call self,
        compiled: &Compiled,
        arguments: &[&Value],
        environment: Option<&'call ObjectEnvironment>,
        (live, live_limit): (u64, u64),
        population_preflight: Option<(
            &filament_checked::model::state_clause::CheckedStateClause,
            &AdmittedObservations,
        )>,
        admit_root_after_binding: bool,
        observer: Option<&'call mut dyn fsl_plan::ExecutorObserver>,
        exec: &'call mut EvalContext<'e>,
    ) -> Result<Evaluation, CallFailure>
    where
        'p: 'call,
        'e: 'call,
    {
        let base = exec.frame_height();
        exec.push_frame(FrameRecord {
            callee: compiled.callee.clone(),
            site: None,
        });
        let mut frame = EntryFrame::new_observed(
            &mut *exec,
            self.package.checker_record(),
            environment,
            live,
            live_limit,
            observer,
        );
        frame.set_root_frame_base(base);
        #[cfg(feature = "test-support")]
        let frame = frame.with_checkpoint(self.call_checkpoint.as_deref());
        drive(
            compiled,
            arguments,
            frame,
            population_preflight,
            admit_root_after_binding,
            live_limit,
        )
    }
}

/// Enter the translated entry over `frame` and turn how it ended into the
/// evaluation the interpreter would give.
fn drive(
    compiled: &Compiled,
    arguments: &[&Value],
    mut frame: EntryFrame<'_, '_>,
    population_preflight: Option<(
        &filament_checked::model::state_clause::CheckedStateClause,
        &AdmittedObservations,
    )>,
    admit_root_after_binding: bool,
    live_limit: u64,
) -> Result<Evaluation, CallFailure> {
    let registers = registers(compiled, arguments, &mut frame, admit_root_after_binding)?;
    let population_refusal = population_preflight
        .map(|(clause, observations)| authored_population_preflight(clause, observations))
        .transpose()
        .map_err(CallFailure::Fault)?
        .flatten();
    if let Some(refusal) = population_refusal {
        return Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                SemanticStop::Refused(refusal),
            ))),
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: frame.peak_live_occurrences(),
        });
    }
    if admit_root_after_binding {
        let occurrences = match frame.argument_occurrences(arguments) {
            Ok(occurrences) => occurrences,
            Err(stop) => return stopped_from_frame(stop, &compiled.site, frame),
        };
        if let Err(stop) = frame.admit_initial_frame(occurrences, live_limit) {
            return stopped_from_frame(stop, &compiled.site, frame);
        }
    }
    let status = compiled.entry.call(&mut frame, &registers);
    let value = if matches!(&status, Ok(Status::Completed)) {
        result_value(compiled, &frame).map_err(|stop| {
            let record = frame.stop_record(Some(&stop));
            (stop, record)
        })
    } else {
        Ok(None)
    };
    let losses = frame.take_losses();
    let peak_live_occurrences = frame.peak_live_occurrences();
    let halt = frame.into_halt();
    finish_evaluation(
        value,
        losses,
        peak_live_occurrences,
        (status, halt),
        &compiled.site,
    )
}

fn stopped_from_frame(
    stop: Stop,
    site: &ExpressionLocation,
    frame: EntryFrame<'_, '_>,
) -> Result<Evaluation, CallFailure> {
    if let Stop::Cancelled { cause } = stop {
        return Err(CallFailure::Cancelled(cause));
    }
    let peak_live_occurrences = frame.peak_live_occurrences();
    let record = frame.stop_record(Some(&stop));
    stopped(stop, Some(site.clone()), record, peak_live_occurrences)
}

/// How an entry's run is told apart at its end: the status it returned and
/// the halt it recorded, with the value it computed (`Err` when copying it out
/// stopped, with the record of that stop).
#[implements("FR-568-AC-3")]
pub(super) fn finish_evaluation(
    value: Result<Option<Value>, (Stop, Box<StopRecord>)>,
    losses: Vec<LocatedLoss>,
    peak_live_occurrences: u64,
    (status, halt): (Result<Status, EntryRefusal>, Option<Halt>),
    site: &ExpressionLocation,
) -> Result<Evaluation, CallFailure> {
    let status = status.map_err(|refusal| {
        CallFailure::Fault(InternalFault::new(
            "FR-568",
            match refusal {
                EntryRefusal::Signature => "jit-entry-signature-mismatch",
                EntryRefusal::Status => "jit-entry-status-out-of-range",
                EntryRefusal::Arity => "jit-argument-count",
            },
        ))
    })?;
    match (status, halt) {
        (Status::Completed, None) => match value {
            Ok(value) => Ok(Evaluation {
                outcome: FamilyOutcome::Evaluated(Outcome::Completed(value.ok_or_else(|| {
                    CallFailure::Fault(InternalFault::new(
                        "FR-560",
                        "jit-result-integer-handle-is-valid",
                    ))
                })?)),
                location: None,
                losses,
                stop: None,
                peak_live_occurrences,
            }),
            Err((stop, record)) => stopped(stop, Some(site.clone()), record, peak_live_occurrences),
        },
        (Status::Stopped, Some(Halt::Stop(stop, location, record))) => {
            stopped(stop, Some(location), record, peak_live_occurrences)
        }
        (Status::Stopped, Some(Halt::FamilyRefused(cause, location, record))) => Ok(Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)),
            location: Some(location),
            losses: Vec::new(),
            stop: Some(record),
            peak_live_occurrences,
        }),
        (Status::Stopped, Some(Halt::FamilyUndefined(cause, location, record))) => Ok(Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)),
            location: Some(location),
            losses,
            stop: Some(record),
            peak_live_occurrences,
        }),
        (Status::Stopped, Some(Halt::FamilyIncomplete(cause, location, record))) => {
            Ok(Evaluation {
                outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)),
                location: Some(location),
                losses: Vec::new(),
                stop: Some(record),
                peak_live_occurrences,
            })
        }
        (_, Some(Halt::Fault(invariant))) => {
            // Keep the established JIT frame-accounting identifiers stable while
            // the shared executor owns their invariant checks.
            let invariant = match invariant {
                "executor-value-handle-overflow" => "jit-value-handle-overflow",
                "executor-live-occurrences-do-not-underflow" => {
                    "jit-live-occurrences-do-not-underflow"
                }
                "executor-call-frame-index" => "jit-call-frame-index",
                _ => invariant,
            };
            Err(CallFailure::Fault(InternalFault::new("FR-560", invariant)))
        }
        _ => Err(CallFailure::Fault(InternalFault::new(
            "FR-568",
            "jit-status-halt-disagree",
        ))),
    }
}

/// The 64-bit register image of `arguments` for `compiled`.
///
/// # Errors
/// A cancellation the copy observed is a call that never began; any other
/// stop of the copy is the call's storage failure for that parameter.
#[implements("FR-560-AC-2")]
fn registers(
    compiled: &Compiled,
    arguments: &[&Value],
    frame: &mut EntryFrame<'_, '_>,
    clause_receiver_is_admitted: bool,
) -> Result<Vec<i64>, CallFailure> {
    let broken = || CallFailure::Fault(InternalFault::new("FR-560", "jit-argument-kind"));
    compiled
        .parameters
        .iter()
        .zip(arguments)
        .enumerate()
        .map(|(parameter, (kind, argument))| match (kind, *argument) {
            (Some(RegisterKind::Boolean), Value::Boolean(value)) => Ok(i64::from(*value)),
            (Some(RegisterKind::Integer), Value::Integer(value)) => {
                analysis().to_i64(value).ok_or_else(broken)
            }
            (Some(RegisterKind::ExactValue), Value::Reference(reference))
                if clause_receiver_is_admitted && parameter == 0 =>
            {
                frame
                    .store_admitted_reference(reference)
                    .map_err(|stop| match stop {
                        Stop::Cancelled { cause } => CallFailure::Cancelled(cause),
                        stop => CallFailure::Storage { parameter, stop },
                    })
            }
            (Some(RegisterKind::ExactValue), value) => {
                frame.store_value(value).map_err(|stop| match stop {
                    Stop::Cancelled { cause } => CallFailure::Cancelled(cause),
                    stop => CallFailure::Storage { parameter, stop },
                })
            }
            // The translator binds no slot for a parameter without a register
            // kind, so no translated body reads this word.
            (None, _) => Ok(0),
            _ => Err(broken()),
        })
        .collect()
}

#[implements("FR-560-AC-2", "FR-294-AC-9")]
fn result_value(compiled: &Compiled, frame: &EntryFrame<'_, '_>) -> Result<Option<Value>, Stop> {
    copy_result(frame.cancel(), || {
        let value = if compiled.result_is_boolean {
            Some(Value::Boolean(frame.result() != 0))
        } else if compiled.result_is_integer {
            Some(Value::Integer(Integer::from(frame.result())))
        } else {
            frame.result_value()?
        };
        #[cfg(feature = "test-support")]
        frame.observe(CallCheckpoint::ResultCopied);
        Ok(value)
    })
}

fn copy_result<T>(cancel: &Cancel, copy: impl FnOnce() -> Result<T, Stop>) -> Result<T, Stop> {
    let poll = || {
        cancel
            .cause()
            .map_or(Ok(()), |cause| Err(Stop::Cancelled { cause }))
    };
    poll()?;
    let value = copy()?;
    poll()?;
    Ok(value)
}

#[cfg(feature = "test-support")]
impl PreparedJit<'_> {
    /// Observe reached work on this prepared value. The observer must not panic
    /// because native kernel checkpoints execute through the generated ABI.
    #[doc(hidden)]
    pub fn with_call_checkpoint(
        mut self,
        observe: impl Fn(CallCheckpoint) + Send + Sync + 'static,
    ) -> Self {
        self.call_checkpoint = Some(Box::new(observe));
        self
    }
}

/// Builds the fault returned while preparing executable entries.
pub(crate) fn fault(invariant: &'static str) -> PrepareFailure {
    PrepareFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
        "FR-560", invariant,
    ))
}

/// The listed unsupported cause of an entry, copied under the route's bounds
/// for the call that reports it. A stop copying it is the evaluation's stop,
/// or the call failure of a cancelled call, as before any entry runs.
fn unsupported_copy(
    reason: &UnsupportedEntry,
    ctx: &EvalContext<'_>,
) -> Result<Evaluation, CallFailure> {
    match reason.checked_copy(ctx.bounds(), ctx.builder()) {
        Ok(reason) => Err(CallFailure::Unsupported(reason)),
        Err(stop) => {
            if let Stop::Cancelled { cause } = stop {
                return Err(CallFailure::Cancelled(cause));
            }
            let site = match &reason.cause {
                UnsupportedCause::Untranslatable {
                    location: filament_eval::UntranslatableLocation::Expression(location),
                    ..
                } => Some(location.clone()),
                _ => None,
            };
            let record = Box::new(ctx.stop_record(Some(&stop), None));
            stopped(stop, site, record, 0)
        }
    }
}
