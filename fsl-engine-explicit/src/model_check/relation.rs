// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-179: explicit-state checking of a relation over reachable model
//! transitions. Each execution ranges over the reachable edges of its named
//! operation; the tuple product is enumerated in execution and edge order.

use crate::model_check::row_discovery::{
    DiscoveryError, ParentPublisher, PreparedProductCommit, ProductDiscoveryStore,
};
use filament_checked::model::hyper::CheckedModelRelation;
use filament_exact::Stop;
use filament_semantic_value::catalog::{Category, InternalFault};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_engine_kernel::model_check::graph::{
    ProductEdgeReservation, ProductGraph, ProductPositionReservation,
};
use fsl_engine_kernel::model_check::ordered_frontier::{self, OrderedProducer};
use fsl_engine_kernel::model_check::runtime_contract::RootOrdinal;
use fsl_engine_kernel::model_check::runtime_contract::{
    StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    check_model_bounds, ClauseOutcome, ModelEvaluator, ModelFinding, ModelRelationDescriptor,
    ModelRelationTransition as RelationTransition, ModelRelationTuple, ModelSimState, ModelSystem,
};
use fsl_eval::simulation::model::{AdmittedRoot, BorrowedRelation};
use fsl_eval::simulation::runtime_contract::{ExpansionEvent, ExpansionScratch, SuccessorSink};
use fsl_eval::simulation::{ExpansionFailure, StateKey, StateKeyError, SymmetryGroup};
use fsl_foundation::stop_record::{StopNeeded, StopRecord, StopUnit};
use fsl_package::CheckedPackage;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::model_check::fingerprint::{fingerprint_into, FingerprintOptions};
use fsl_replay_base::model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperStep, HyperTrace, HyperUndefined,
};
use fsl_replay_base::model_check::spill::SeenSetBackend;
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use std::cell::{RefCell, RefMut};

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use super::check::{not_simulated, product_store_error, stopped_refusal, BOUND_POSITIONS};
use crate::model_check::exec;
use crate::model_check::refusal::ModelCheckRefusal;

struct RelationGraph {
    payload: Option<RelationProductGraph>,
    ids: Vec<StoreProductStateId>,
    transitions: Vec<RelationTransition>,
    fingerprint_key_inputs: u64,
}

#[derive(Clone)]
struct RelationEdge {
    source: StoreProductStateId,
    target: StoreProductStateId,
    transition: RelationTransition,
}

impl RelationGraph {
    fn fingerprint_key_inputs(&self) -> u64 {
        self.fingerprint_key_inputs
    }
    fn state_count(&self) -> usize {
        self.ids.len()
    }

    fn edge_count(&self) -> usize {
        self.transitions.len()
    }

    fn depth(&self, id: StoreProductStateId) -> Option<usize> {
        self.payload.as_ref()?.state(id).map(|state| state.depth)
    }

    fn state_at(&self, id: StoreProductStateId) -> Option<&ModelSimState> {
        self.payload.as_ref()?.payload(id)
    }

    fn id_at(&self, index: usize) -> Option<StoreProductStateId> {
        self.ids.get(index).copied()
    }

    fn initial(&self) -> Vec<StoreProductStateId> {
        self.ids
            .iter()
            .copied()
            .filter(|id| self.depth(*id) == Some(0))
            .collect()
    }

    fn canonical_key(&self, id: StoreProductStateId) -> Option<&[u8]> {
        self.state(id).map(|state| state.reconstruction.as_slice())
    }

    fn transition(&self, edge: &RelationEdge) -> Option<&RelationTransition> {
        Some(&edge.transition)
    }

    fn edges(&self) -> Result<Vec<RelationEdge>, StoreError> {
        let mut edges = Vec::with_capacity(self.transitions.len());
        if let Some(payload) = &self.payload {
            for source in &self.ids {
                let outgoing = payload.outgoing(*source)?;
                for edge in outgoing {
                    if let Some(transition) = self.transitions.get(edge.transition) {
                        edges.push(RelationEdge {
                            source: edge.source,
                            target: edge.target,
                            transition: transition.clone(),
                        });
                    }
                }
            }
        }
        Ok(edges)
    }
}

type RelationKey = crate::model_check::row_discovery::CompositeRowKey<[u8; 0]>;
type RelationBackend = SeenSetBackend<RelationKey>;
type RelationDiscovery<'r, 's, 'm> =
    ProductDiscoveryStore<'r, 's, 'm, RelationBackend, RelationKey>;
type RelationParentPublisher<'p, 'r, 's, 'm> =
    ParentPublisher<'p, 'r, 's, 'm, RelationBackend, RelationKey>;
type RelationProductGraph = ProductGraph<ModelSimState, usize, ModelFinding, Vec<u8>>;

struct RelationProductPayload {
    graph: RelationProductGraph,
    transitions: Vec<RelationTransition>,
}

struct PreparedRelationCommit<'a> {
    payload: RefMut<'a, RelationProductPayload>,
    position: Option<ProductPositionReservation>,
    edge: Option<ProductEdgeReservation>,
    root: Option<RootOrdinal>,
    state: Option<ModelSimState>,
    reconstruction: Option<Vec<u8>>,
    transition: Option<RelationTransition>,
    transition_index: Option<usize>,
}

impl PreparedProductCommit for PreparedRelationCommit<'_> {
    type Output = ();

    fn commit(mut self, id: StoreProductStateId) {
        if let Some(position) = self.position.take() {
            self.payload.graph.commit_reserved_position(
                position,
                id,
                self.state
                    .take()
                    .expect("a reserved relation position has its state"),
                self.reconstruction
                    .take()
                    .expect("a reserved relation position has its key"),
            );
        }
        if let Some(root) = self.root.take() {
            self.payload
                .graph
                .commit_reserved_root_occurrence(root, id, ());
        }
        if let Some(edge) = self.edge.take() {
            self.payload.transitions.push(
                self.transition
                    .take()
                    .expect("a reserved relation edge has its transition"),
            );
            self.payload.graph.commit_reserved_edge(
                edge,
                id,
                self.transition_index
                    .take()
                    .expect("a reserved relation edge has its transition index"),
            );
        }
    }
}

impl Drop for PreparedRelationCommit<'_> {
    fn drop(&mut self) {
        if let Some(edge) = self.edge.take() {
            self.payload.graph.cancel_reserved_edge(edge);
        }
    }
}

enum RelationProductError {
    Store(StoreError),
    Expansion(ExpansionFailure),
    Key(StateKeyError),
    Fault(InternalFault),
    Bounded(ModelCheckLimit, u64),
    DepthBound(usize),
}

impl From<StoreError> for RelationProductError {
    fn from(error: StoreError) -> Self {
        Self::Store(error)
    }
}

impl From<ExpansionFailure> for RelationProductError {
    fn from(error: ExpansionFailure) -> Self {
        Self::Expansion(error)
    }
}

struct RelationProductProducer<'p, 's, 'm, 'sys> {
    system: &'sys ModelSystem<'m>,
    relation: &'p BorrowedRelation<'s, 'm>,
    store: RelationDiscovery<'p, 's, 'm>,
    payload: RefCell<RelationProductPayload>,
    roots: Option<Vec<ModelSimState>>,
    max_states: usize,
    max_depth: Option<usize>,
    max_transitions: usize,
    bounded: Option<(ModelCheckLimit, u64)>,
    depth_bound: Option<usize>,
    fingerprint: Option<FingerprintOptions>,
    fingerprint_key_inputs: u64,
}

impl RelationProductProducer<'_, '_, '_, '_> {
    fn state_key(
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, RelationProductError> {
        system
            .state_key(state, IdentityLimits::default(), ctx)
            .map(|(bytes, _)| bytes)
            .map_err(RelationProductError::Key)
    }

    fn remainder_fingerprint(options: Option<FingerprintOptions>, key: &[u8]) -> u64 {
        let Some(options) = options else {
            return 0;
        };
        let mut digest = [0; 16];
        fingerprint_into(options, key, &mut digest);
        u64::from_le_bytes(digest[..8].try_into().expect("eight digest bytes"))
    }

    fn root_commit<'a>(
        payload: &'a RefCell<RelationProductPayload>,
        ordinal: RootOrdinal,
        state: Option<ModelSimState>,
        key: Option<Vec<u8>>,
    ) -> Result<PreparedRelationCommit<'a>, StoreError> {
        let mut payload = payload.borrow_mut();
        payload.graph.reserve_root_occurrence()?;
        let position = if state.is_some() {
            Some(payload.graph.reserve_position(None)?)
        } else {
            None
        };
        Ok(PreparedRelationCommit {
            payload,
            position,
            edge: None,
            root: Some(ordinal),
            state,
            reconstruction: key,
            transition: None,
            transition_index: None,
        })
    }

    fn step_commit<'a>(
        payload: &'a RefCell<RelationProductPayload>,
        parent: StoreProductStateId,
        transition: RelationTransition,
        state: Option<ModelSimState>,
        key: Option<Vec<u8>>,
    ) -> Result<PreparedRelationCommit<'a>, StoreError> {
        let mut payload = payload.borrow_mut();
        payload
            .transitions
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<RelationTransition>()))?;
        let position = if state.is_some() {
            Some(payload.graph.reserve_position(Some(parent))?)
        } else {
            None
        };
        let edge = payload.graph.reserve_outgoing(parent)?;
        let transition_index = payload.transitions.len();
        Ok(PreparedRelationCommit {
            payload,
            position,
            edge: Some(edge),
            root: None,
            state,
            reconstruction: key,
            transition: Some(transition),
            transition_index: Some(transition_index),
        })
    }
}

struct RelationSuccessorSink<'a, 'p, 'r, 's, 'm> {
    system: &'a ModelSystem<'m>,
    relation: &'a BorrowedRelation<'s, 'm>,
    context: fsl_eval::simulation::runtime_contract::ObservationContext<'a>,
    parent: StoreProductStateId,
    parent_depth: usize,
    max_depth: Option<usize>,
    max_transitions: usize,
    payload: &'a RefCell<RelationProductPayload>,
    fingerprint: Option<FingerprintOptions>,
    fingerprint_key_inputs: &'a mut u64,
    publisher: &'a mut RelationParentPublisher<'p, 'r, 's, 'm>,
    findings: Vec<ModelFinding>,
}

impl SuccessorSink for RelationSuccessorSink<'_, '_, '_, '_, '_> {
    type Error = RelationProductError;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        match event {
            ExpansionEvent::Finding { finding, .. } => self.findings.push(finding.clone()),
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                if self
                    .max_depth
                    .is_some_and(|bound| self.parent_depth >= bound)
                {
                    return Err(RelationProductError::DepthBound(self.parent_depth));
                }
                let transitions = self.payload.borrow().transitions.len();
                if transitions >= self.max_transitions {
                    return Err(RelationProductError::Bounded(
                        ModelCheckLimit::MaxTransitions,
                        u64::try_from(self.max_transitions).unwrap_or(u64::MAX),
                    ));
                }
                let bound = self.relation.bind_product_step(
                    &self.context,
                    step,
                    &SymmetryGroup::default(),
                    eval,
                )?;
                let transition = RelationTransition {
                    transition: bound.transition().clone(),
                    result: bound.result().map(str::to_owned),
                };
                let state = bound.canonical_state().clone();
                let key = RelationProductProducer::state_key(self.system, &state, eval)?;
                let fingerprint =
                    RelationProductProducer::remainder_fingerprint(self.fingerprint, &key);
                let compare_key = key.clone();
                if self.fingerprint.is_some() {
                    *self.fingerprint_key_inputs = self.fingerprint_key_inputs.saturating_add(1);
                }
                let payload = self.payload;
                let parent = self.parent;
                let result = self
                    .publisher
                    .with_product_step(step, eval, |mut publisher, ctx| {
                        publisher.discover(
                            fingerprint,
                            |id| {
                                Ok::<_, RelationProductError>(
                                    payload.borrow().graph.state(id).is_some_and(|state| {
                                        state.reconstruction.as_slice() == compare_key.as_slice()
                                    }),
                                )
                            },
                            ctx,
                            |_, _| {
                                RelationProductProducer::step_commit(
                                    payload,
                                    parent,
                                    transition.clone(),
                                    None,
                                    None,
                                )
                                .map_err(RelationProductError::Store)
                            },
                            |_, _, _, _ctx| {
                                RelationProductProducer::step_commit(
                                    payload,
                                    parent,
                                    transition,
                                    Some(state),
                                    Some(key),
                                )
                                .map_err(RelationProductError::Store)
                            },
                        )
                    });
                result.map_err(map_discovery_error)?;
            }
            ExpansionEvent::Disabled { .. } => {}
        }
        Ok(())
    }
}

impl<'p, 's, 'm, 'sys> OrderedProducer<EvalContext<'_>>
    for RelationProductProducer<'p, 's, 'm, 'sys>
{
    type Frontier = RelationDiscovery<'p, 's, 'm>;
    type Error = RelationProductError;

    fn admit_roots(&mut self, ctx: &mut EvalContext<'_>) -> Result<bool, Self::Error> {
        let roots = self.roots.take().ok_or_else(|| {
            RelationProductError::Fault(InternalFault::new("S6a", "relation-roots-admitted-once"))
        })?;
        for state in roots {
            let state_for_miss = state.clone();
            let system = self.system;
            let payload = &self.payload;
            let relation = self.relation;
            let key = Self::state_key(system, &state_for_miss, ctx)?;
            let fingerprint = Self::remainder_fingerprint(self.fingerprint, &key);
            let compare_key = key.clone();
            if self.fingerprint.is_some() {
                self.fingerprint_key_inputs = self.fingerprint_key_inputs.saturating_add(1);
            }
            let store = &mut self.store;
            let result = relation.with_admitted_root(&state, ctx, |root, ctx| {
                store.with_product_root(root, ctx, |publisher, ctx| {
                    publisher.discover_branch(
                        fingerprint,
                        (),
                        |id| {
                            Ok::<_, RelationProductError>(
                                payload.borrow().graph.state(id).is_some_and(|state| {
                                    state.reconstruction.as_slice() == compare_key.as_slice()
                                }),
                            )
                        },
                        ctx,
                        |_id, _row, ordinal, _| {
                            Self::root_commit(payload, ordinal, None, None)
                                .map_err(RelationProductError::Store)
                        },
                        |_id, _row, ordinal, _root: &AdmittedRoot<'_>, _, _ctx| {
                            Self::root_commit(payload, ordinal, Some(state_for_miss), Some(key))
                                .map_err(RelationProductError::Store)
                        },
                    )
                })
            });
            match result {
                Ok(Ok(_)) => {}
                Ok(Err(error)) => match map_discovery_error(error) {
                    RelationProductError::Store(error) if error.code == StoreErrorCode::Bound => {
                        self.bounded = Some((
                            ModelCheckLimit::MaxStates,
                            u64::try_from(self.max_states).unwrap_or(u64::MAX),
                        ));
                        return Ok(false);
                    }
                    error => return Err(error),
                },
                Err(_) => {
                    return Err(RelationProductError::Fault(InternalFault::new(
                        "S6a",
                        "relation-root-loan",
                    )))
                }
            }
        }
        Ok(true)
    }

    fn frontier(&mut self) -> &mut Self::Frontier {
        &mut self.store
    }

    fn publish_parent(
        &mut self,
        parent: StoreProductStateId,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, Self::Error> {
        let parent_depth = self
            .payload
            .borrow()
            .graph
            .state(parent)
            .map(|state| state.depth)
            .ok_or_else(|| {
                RelationProductError::Fault(InternalFault::new(
                    "S6a",
                    "relation-parent-state-exists",
                ))
            })?;
        let relation = self.relation;
        let store = &mut self.store;
        let payload = &self.payload;
        let max_depth = self.max_depth;
        let max_transitions = self.max_transitions;
        let system = self.system;
        let fingerprint = self.fingerprint;
        let fingerprint_key_inputs = &mut self.fingerprint_key_inputs;
        let relation_result = store.with_parent(parent, |row, context, publisher| {
            let mut sink = RelationSuccessorSink {
                system,
                relation,
                context,
                parent,
                parent_depth,
                max_depth,
                max_transitions,
                payload,
                fingerprint,
                fingerprint_key_inputs,
                publisher,
                findings: Vec::new(),
            };
            let mut scratch = ExpansionScratch::new(&mut []);
            relation.expand_all_results(row, &context, ctx, &mut scratch, &mut sink)?;
            let findings = sink.findings;
            payload
                .borrow_mut()
                .graph
                .close_discovered_position(parent, findings)
                .map_err(RelationProductError::Store)?;
            Ok(())
        });
        match relation_result {
            Ok(Ok(())) => Ok(true),
            Ok(Err(RelationProductError::DepthBound(depth))) => {
                self.depth_bound = Some(depth);
                Ok(false)
            }
            Ok(Err(RelationProductError::Bounded(limit, value))) => {
                self.bounded = Some((limit, value));
                Ok(false)
            }
            Ok(Err(error)) => Err(error),
            Err(error) => match map_discovery_error(error) {
                RelationProductError::Store(error) if error.code == StoreErrorCode::Bound => {
                    self.bounded = Some((
                        ModelCheckLimit::MaxStates,
                        u64::try_from(self.max_states).unwrap_or(u64::MAX),
                    ));
                    Ok(false)
                }
                error => Err(error),
            },
        }
    }

    fn store_error(error: StoreError) -> Self::Error {
        RelationProductError::Store(error)
    }
}

fn map_discovery_error<E>(error: DiscoveryError<E>) -> RelationProductError
where
    E: Into<RelationProductError>,
{
    match error {
        DiscoveryError::Store(error) => RelationProductError::Store(error),
        DiscoveryError::Row(_) | DiscoveryError::Projection(_) => {
            RelationProductError::Fault(InternalFault::new("S6a", "relation-row-custody"))
        }
        DiscoveryError::Callback(error) => error.into(),
        DiscoveryError::RetainedBytes { .. } => {
            RelationProductError::Fault(InternalFault::new("S6a", "relation-retained-limit"))
        }
        DiscoveryError::Cancelled(stop) => {
            RelationProductError::Expansion(ExpansionFailure::Stopped(stop))
        }
    }
}

fn retain_relation_product<'p, 's, 'm, 'sys>(
    system: &'sys ModelSystem<'m>,
    relation: &'p BorrowedRelation<'s, 'm>,
    roots: Vec<ModelSimState>,
    max_states: usize,
    max_depth: Option<usize>,
    max_transitions: usize,
    fingerprint: Option<FingerprintOptions>,
    spill_memory_ceiling_bytes: Option<u64>,
    ctx: &mut EvalContext<'_>,
) -> Result<(RelationGraph, Option<(ModelCheckLimit, u64)>, Option<usize>), RelationProductError> {
    let store = ProductDiscoveryStore::with_backend(
        relation,
        max_states,
        SeenSetBackend::new(spill_memory_ceiling_bytes),
        spill_memory_ceiling_bytes,
    );
    let graph = ProductGraph::for_discovery(store.store());
    let mut producer = RelationProductProducer {
        system,
        relation,
        store,
        payload: RefCell::new(RelationProductPayload {
            graph,
            transitions: Vec::new(),
        }),
        roots: Some(roots),
        max_states,
        max_depth,
        max_transitions,
        bounded: None,
        depth_bound: None,
        fingerprint,
        fingerprint_key_inputs: 0,
    };
    ordered_frontier::explore(&mut producer, ctx)?;
    let fingerprint_key_inputs = producer.fingerprint_key_inputs;
    let count = producer.store.store().backend_len();
    let mut ids = Vec::with_capacity(count);
    for index in 0..count {
        ids.push(producer.store.store().id_at(index)?);
    }
    producer.store.close()?;
    let payload = producer.payload.into_inner();
    Ok((
        RelationGraph {
            payload: Some(payload.graph),
            ids,
            transitions: payload.transitions,
            fingerprint_key_inputs,
        },
        producer.bounded,
        producer.depth_bound,
    ))
}

fn relation_product_failure(
    error: RelationProductError,
    stats: ModelRelationStats,
    ctx: &EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    match error {
        RelationProductError::Store(error) => {
            Err(ModelRelationRefusal::Model(product_store_error(error)))
        }
        RelationProductError::Expansion(error) => {
            Fail::expansion(error, "relation-expansion").settle(stats, ctx)
        }
        RelationProductError::Key(error) => {
            Fail::key(error, "relation-state-key-encodes").settle(stats, ctx)
        }
        RelationProductError::Fault(fault) => Err(ModelRelationRefusal::Fault(fault)),
        RelationProductError::Bounded(limit, value) => Ok(ModelRelationOutcome::Stopped {
            stop: limit.stop_record(value, None),
            count: None,
            stats,
        }),
        RelationProductError::DepthBound(depth) => Ok(ModelRelationOutcome::BoundReached {
            depth: u64::try_from(depth).unwrap_or(u64::MAX),
            stats,
        }),
    }
}

#[implements("FR-621-AC-37")]
fn operation_name(
    operation: &filament_checked::model::operation::OperationKey,
) -> Result<String, ModelRelationRefusal> {
    fsl_semantics::model::operation::operation_text(operation).map_err(|_| {
        ModelRelationRefusal::Fault(InternalFault::new(
            "EN-1",
            "operation-identity-encoding-failed",
        ))
    })
}

/// Why reading a retained state or its key did not complete: a broken
/// invariant, or the route's kernel stop carried as it is.
enum Fail {
    Fault(InternalFault),
    Stop(StopRecord),
}

impl From<Stop> for Fail {
    fn from(stop: Stop) -> Self {
        match ExpansionFailure::from_stop(stop) {
            ExpansionFailure::Stopped(record) => Self::Stop(record),
            ExpansionFailure::Allocation { .. }
            | ExpansionFailure::Fault(_)
            | ExpansionFailure::NativePredicateProvider(_) => {
                Self::Fault(InternalFault::new("S6a", "relation-stop-is-a-stop"))
            }
        }
    }
}

impl From<StopRecord> for Fail {
    fn from(stop: StopRecord) -> Self {
        Self::Stop(stop)
    }
}

impl Fail {
    fn expansion(stop: ExpansionFailure, invariant: &'static str) -> Self {
        match stop {
            ExpansionFailure::Stopped(record) => Self::Stop(record),
            ExpansionFailure::Allocation { .. }
            | ExpansionFailure::Fault(_)
            | ExpansionFailure::NativePredicateProvider(_) => {
                Self::Fault(InternalFault::new("S6a", invariant))
            }
        }
    }

    fn key(error: StateKeyError, invariant: &'static str) -> Self {
        match error {
            StateKeyError::Stopped(stop) => Self::Stop(stop),
            StateKeyError::NotAStop(stop) => {
                Self::expansion(super::liveness::non_stop_expansion(stop), invariant)
            }
            StateKeyError::Encoding(_) => Self::Fault(InternalFault::new("S6a", invariant)),
        }
    }

    /// The outcome or refusal this failure settles: a bound or an
    /// interruption of the route is the check's stop, never a verdict.
    fn settle(
        self,
        stats: ModelRelationStats,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
        match self {
            Self::Fault(fault) => Err(ModelRelationRefusal::Fault(fault)),
            Self::Stop(record) => Ok(stopped(record, stats)),
        }
    }
}

/// The stopped outcome of a route stop record, naming the search limit it
/// reached when it reached one.
fn stopped(record: StopRecord, stats: ModelRelationStats) -> ModelRelationOutcome {
    ModelRelationOutcome::Stopped {
        count: None,
        stop: record,
        stats,
    }
}

/// Inputs to EN-1's explicit-state model-relation checker (FR-179).
pub struct ModelRelationCheckRequest<'a> {
    /// The checked relation.
    pub relation: &'a CheckedModelRelation,
    /// The checked package whose body the relation evaluates.
    pub package: &'a CheckedPackage,
    /// One subject per distinct used relation alias, in model declaration order.
    pub subjects: Vec<ModelSubject<'a>>,
    /// FR-126's graph budgets and FR-184's relation tuple budget.
    pub limits: fsl_replay_base::limits::model_check_limits::ModelCheckLimits,
    /// Opt-in inexact identity for each subject search (FR-126-AC-33).
    pub fingerprint: Option<super::FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// Optional per-subject breadth-first search horizon.
    pub max_depth: Option<usize>,
}

/// Source-free inputs to the same EN-1 relation engine.
pub struct ModelRelationInput<'a> {
    /// The admitted claim's execution facts.
    pub relation: &'a ModelRelationDescriptor,
    /// The evaluator that owns that claim occurrence.
    pub evaluator: &'a dyn ModelEvaluator,
    /// One subject for each alias in declaration order.
    pub subjects: Vec<ModelSubject<'a>>,
    /// Graph and tuple budgets.
    pub limits: fsl_replay_base::limits::model_check_limits::ModelCheckLimits,
    /// Opt-in inexact identity for each subject search (FR-126-AC-33).
    pub fingerprint: Option<super::FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// Optional per-subject breadth-first search horizon.
    pub max_depth: Option<usize>,
}

/// Counts for one relation check.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ModelRelationStats {
    /// The sum of states retained for the executions' subjects.
    pub states: u64,
    /// The sum of edges retained for the executions' subjects.
    pub transitions: u64,
    /// The number of transition tuples evaluated.
    pub relation_tuples: u64,
}

/// Result of FR-179's reachable-transition relation check.
#[derive(Debug, Eq, PartialEq)]
pub enum ModelRelationOutcome {
    /// Every tuple in the product of reachable transition sets satisfied the
    /// relation body.
    Holds {
        /// Independently checkable reachable subject closures.
        certificate: fsl_replay_base::model_check::outcome::ProductClosureCertificate,
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// Every reachable transition tuple satisfied the relation without a closure certificate.
    HoldsUnchecked {
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// Every tuple in a fingerprinted relation search closed without decisive
    /// evidence; FR-126 forbids settling this inexact result as a proof.
    FingerprintComplete {
        /// Selected fingerprint width in bits.
        fingerprint_bits: u8,
        /// Exact run seed.
        fingerprint_seed: [u8; 32],
        /// Canonical key input occurrences across all subject graphs.
        fingerprint_key_inputs: u64,
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// The first canonical tuple on which the relation body was false.
    Refuted {
        /// FR-183's replayable `step-tuple` evidence.
        counterexample: Box<HyperCounterexample>,
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// A subject reached its requested depth horizon before closure.
    BoundReached {
        /// The requested horizon.
        depth: u64,
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// A relation body evaluation did not yield a Boolean.
    Undecided {
        /// Search counts.
        stats: ModelRelationStats,
    },
    /// A graph or tuple budget, a value, storage or live-frame bound, or an
    /// interruption stopped the check: never a verdict.
    Stopped {
        /// Number of tuples at the tuple budget, when applicable.
        count: Option<u64>,
        /// The typed stop record.
        stop: StopRecord,
        /// Search counts.
        stats: ModelRelationStats,
    },
}

/// A relation request that cannot name a checked model for an execution.
#[derive(Debug, thiserror::Error)]
pub enum ModelRelationRefusal {
    /// EN-1 requires one subject per checked execution.
    #[error("the relation has {expected} executions and the request supplies {found} subjects")]
    SubjectCount {
        /// Number of checked executions.
        expected: usize,
        /// Number of supplied subjects.
        found: usize,
    },
    /// The subject's selected model differs from the checked execution alias.
    #[error(
        "execution `{execution}` requires model `{expected}`, but its subject selects `{found}`"
    )]
    SubjectAlias {
        /// Execution variable.
        execution: String,
        /// Checked alias.
        expected: String,
        /// Selected alias.
        found: String,
    },
    /// Subject admission or finite-domain classification failed.
    #[error(transparent)]
    Model(#[from] ModelCheckRefusal),
    /// The evaluator or trace builder encountered an impossible checked-data
    /// mismatch.
    #[error("model relation evaluation failed: {0:?}")]
    Fault(InternalFault),
}

/// Decide a checked model relation by enumerating reachable transition tuples
/// explicitly. No SMT encoding is used by this path.
///
/// # Errors
///
/// [`ModelRelationRefusal`] when the request does not supply each checked
/// execution's subject, or a subject cannot be admitted.
#[implements("FR-126-AC-33", "FR-126-AC-34")]
pub fn check_model_relation(
    request: ModelRelationCheckRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let relation = match ModelRelationDescriptor::of_source(
        request.package,
        request.relation,
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(relation) => relation,
        Err(fsl_semantics::model::observation::AdmissionFailure::Fault(fault)) => {
            return Err(ModelRelationRefusal::Fault(fault));
        }
        Err(failure) => {
            let refused = Err(ModelRelationRefusal::Model(ModelCheckRefusal::Admission(
                Box::new(failure),
            )));
            return settle_relation_stop(refused, ctx);
        }
    };
    check_model_relation_input(
        ModelRelationInput {
            fingerprint: request.fingerprint,
            spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
            relation: &relation,
            evaluator: request.package,
            subjects: request.subjects,
            limits: request.limits,
            max_depth: request.max_depth,
        },
        ctx,
    )
}

/// Decide an admitted relation through its route's evaluator.
///
/// # Errors
///
/// As [`check_model_relation`], without requiring a source package.
#[implements("FR-126-AC-33", "FR-126-AC-34")]
pub fn check_model_relation_input(
    request: ModelRelationInput<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    check_model_relation_input_with_accounting(
        request,
        fsl_foundation::evidence::EvidenceMode::Checked,
        None,
        ctx,
    )
}

/// Resolve and validate one alias before entering its graph. A rejected
/// subject has neither a spill reservation nor a fingerprint input.
fn relation_subject<'a>(
    relation: &ModelRelationDescriptor,
    subject: &ModelSubject<'a>,
    expected: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, ModelRelationRefusal> {
    let expected_package = relation.model_package_identity(expected).ok_or_else(|| {
        ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-alias-selected"))
    })?;
    let system = ModelSystem::for_model_identity(subject.simulation.clone(), expected_package, ctx)
        .map_err(|failure| {
            ModelRelationRefusal::Model(ModelCheckRefusal::Admission(Box::new(failure)))
        })?;
    let found = system.model().unwrap_or_default();
    if found != expected_package {
        return Err(ModelRelationRefusal::SubjectAlias {
            execution: relation
                .executions()
                .iter()
                .zip(relation.execution_aliases())
                .find(|(_, alias)| alias.as_str() == expected)
                .map(|((name, _), _)| name.clone())
                .unwrap_or_default(),
            expected: expected.to_owned(),
            found: found.to_owned(),
        });
    }
    check_model_bounds(&system, BOUND_POSITIONS, ctx)
        .map_err(|refusal| ModelRelationRefusal::Model(not_simulated(refusal)))?;
    Ok(system)
}

/// A stop is never a refusal: a refusal that carries a route stop settles as
/// the check's stopped outcome; every other refusal stays one.
fn settle_relation_stop(
    result: Result<ModelRelationOutcome, ModelRelationRefusal>,
    ctx: &EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    match result {
        Err(ModelRelationRefusal::Model(refusal)) => {
            match super::check::settle_stop::<ModelTransition>(Err(refusal), ctx) {
                Ok(fsl_replay_base::model_check::outcome::ModelCheckOutcome::Stopped {
                    stop,
                    ..
                }) => Ok(ModelRelationOutcome::Stopped {
                    count: None,
                    stop,
                    stats: ModelRelationStats::default(),
                }),
                Ok(_) => Err(ModelRelationRefusal::Fault(InternalFault::new(
                    "EN-1",
                    "a-settled-refusal-is-a-stop",
                ))),
                Err(refusal) => Err(ModelRelationRefusal::Model(refusal)),
            }
        }
        other => other,
    }
}

/// Retain each entered subject graph's metadata before relation settlement can discard it.
#[implements("FR-621-AC-37")]
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
#[doc(hidden)]
pub fn check_model_relation_input_with_accounting(
    request: ModelRelationInput<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let result = relation_run(request, evidence_mode, accounting, ctx);
    settle_relation_stop(result, ctx)
}

fn relation_run(
    request: ModelRelationInput<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    let executions = request.relation.executions();
    let aliases = request.relation.aliases();
    super::check::reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)
        .map_err(ModelRelationRefusal::Model)?;
    if request.subjects.len() != aliases.len() {
        return Err(ModelRelationRefusal::SubjectCount {
            expected: aliases.len(),
            found: request.subjects.len(),
        });
    }

    let mut systems = Vec::with_capacity(request.subjects.len());
    let mut graphs = Vec::with_capacity(request.subjects.len());
    let mut stats = ModelRelationStats::default();
    let mut bounded_depth = None;
    for (subject, expected) in request.subjects.iter().zip(aliases) {
        let system = relation_subject(request.relation, subject, expected, ctx)?;
        let mut initial = system.generated_initial();
        let mut roots = Vec::new();
        while let Some(root) = initial.next_with(ctx) {
            roots.push(root.map_err(|stop| {
                ModelRelationRefusal::Model(ModelCheckRefusal::StateUnobservable(stop))
            })?);
        }
        let graph = if let Some(first) = roots.first() {
            let relation = system
                .borrowed_product_relation(first, ctx)
                .map_err(|_| {
                    ModelRelationRefusal::Fault(InternalFault::new(
                        "EN-1",
                        "relation-borrowed-producer-prepares",
                    ))
                })?
                .ok_or_else(|| {
                    ModelRelationRefusal::Model(ModelCheckRefusal::StateUnobservable(
                        ExpansionFailure::fault(
                            filament_semantic_value::catalog::CatalogCode::new(
                                "runtime_invariant",
                                "relation-borrowed-producer-declined",
                            ),
                        ),
                    ))
                })?;
            match retain_relation_product(
                &system,
                &relation,
                roots,
                request.limits.limits.max_states,
                request.max_depth,
                request.limits.limits.max_transitions,
                request.fingerprint,
                request.spill_memory_ceiling_bytes,
                ctx,
            ) {
                Ok((graph, bounded, depth_bound)) => {
                    stats.states = stats
                        .states
                        .saturating_add(u64::try_from(graph.state_count()).unwrap_or(u64::MAX));
                    stats.transitions = stats
                        .transitions
                        .saturating_add(u64::try_from(graph.edge_count()).unwrap_or(u64::MAX));
                    if let Some((limit, value)) = bounded {
                        return Ok(ModelRelationOutcome::Stopped {
                            stop: limit.stop_record(value, None),
                            count: None,
                            stats,
                        });
                    }
                    if let Some(depth) = depth_bound {
                        bounded_depth = Some(u64::try_from(depth).unwrap_or(u64::MAX));
                    }
                    graph
                }
                Err(error) => return relation_product_failure(error, stats, ctx),
            }
        } else {
            RelationGraph {
                payload: None,
                ids: Vec::new(),
                transitions: Vec::new(),
                fingerprint_key_inputs: 0,
            }
        };
        systems.push(system);
        graphs.push(graph);
    }

    let alias_indices: BTreeMap<_, _> = aliases
        .iter()
        .enumerate()
        .map(|(index, alias)| (alias.as_str(), index))
        .collect();
    let execution_subjects: Vec<usize> = request
        .relation
        .execution_aliases()
        .iter()
        .map(|alias| {
            alias_indices
                .get(alias.as_str())
                .copied()
                .ok_or_else(|| InternalFault::new("EN-1", "relation-alias-has-a-subject"))
        })
        .collect::<Result<_, _>>()
        .map_err(ModelRelationRefusal::Fault)?;
    let operation_names: Vec<String> = executions
        .iter()
        .map(|(_, operation)| operation_name(operation))
        .collect::<Result<_, _>>()?;
    let retained_edges: Vec<Vec<RelationEdge>> = graphs
        .iter()
        .map(RelationGraph::edges)
        .collect::<Result<_, _>>()
        .map_err(|error| ModelRelationRefusal::Model(product_store_error(error)))?;
    let edges: Vec<Vec<usize>> = operation_names
        .iter()
        .enumerate()
        .map(|(execution_index, operation)| {
            let graph = &graphs[execution_subjects[execution_index]];
            retained_edges[execution_subjects[execution_index]]
                .iter()
                .enumerate()
                .filter_map(|(index, edge)| {
                    graph
                        .transition(edge)
                        .is_some_and(|transition| {
                            transition.transition.operation() == operation.as_str()
                        })
                        .then_some(index)
                })
                .collect()
        })
        .collect();

    if edges.iter().any(Vec::is_empty) {
        return Ok(if let Some(depth) = bounded_depth {
            ModelRelationOutcome::BoundReached { depth, stats }
        } else {
            closed_outcome(&request, &graphs, stats, evidence_mode)?
        });
    }

    let mut positions = vec![0usize; edges.len()];
    loop {
        if stats.relation_tuples >= request.limits.max_relation_tuples {
            let count = stats.relation_tuples.checked_add(1).ok_or_else(|| {
                ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-count-fits"))
            })?;
            return Ok(ModelRelationOutcome::Stopped {
                stop: ModelCheckLimit::MaxRelationTuples.stop_record(
                    request.limits.max_relation_tuples,
                    Some(StopNeeded {
                        amount: filament_exact::Needed::Exact(count),
                        unit: StopUnit::Count,
                    }),
                ),
                count: Some(count),
                stats,
            });
        }
        let chosen: Vec<&RelationEdge> = edges
            .iter()
            .zip(&positions)
            .enumerate()
            .map(|(index, (choices, position))| {
                &retained_edges[execution_subjects[index]][choices[*position]]
            })
            .collect();
        let observed = |pre: bool, ctx: &EvalContext<'_>| {
            chosen
                .iter()
                .enumerate()
                .map(|(index, edge)| {
                    let subject_index = execution_subjects[index];
                    let (id, replays, observes) = if pre {
                        (
                            edge.source,
                            "relation-pre-state-replays",
                            "relation-pre-state-observes",
                        )
                    } else {
                        (
                            edge.target,
                            "relation-post-state-replays",
                            "relation-post-state-observes",
                        )
                    };
                    let state = graphs[subject_index]
                        .state_at(id)
                        .ok_or_else(|| Fail::Fault(InternalFault::new("S6a", replays)))?;
                    systems[subject_index]
                        .observe(state, ctx)
                        .map_err(|stop| Fail::expansion(stop, observes))
                })
                .collect::<Result<Vec<fsl_eval::simulation::model::StateObservation>, Fail>>()
        };
        let pre_observations = match observed(true, ctx) {
            Ok(observations) => observations,
            Err(fail) => return fail.settle(stats, ctx),
        };
        let post_observations = match observed(false, ctx) {
            Ok(observations) => observations,
            Err(fail) => return fail.settle(stats, ctx),
        };
        let pre: Vec<_> = pre_observations
            .iter()
            .map(|observation| observation.environment())
            .collect();
        let post: Vec<_> = post_observations
            .iter()
            .map(|observation| observation.environment())
            .collect();
        let transitions: Vec<&ModelTransition> = chosen
            .iter()
            .enumerate()
            .map(|(index, edge)| {
                let graph = &graphs[execution_subjects[index]];
                graph
                    .transition(edge)
                    .map(|transition| &transition.transition)
                    .ok_or_else(|| {
                        ModelRelationRefusal::Fault(InternalFault::new(
                            "EN-1",
                            "relation-edge-transition",
                        ))
                    })
            })
            .collect::<Result<_, _>>()?;
        let results: Vec<Option<&str>> = chosen
            .iter()
            .enumerate()
            .map(|(index, edge)| {
                let graph = &graphs[execution_subjects[index]];
                graph
                    .transition(edge)
                    .map(|transition| transition.result.as_deref())
                    .ok_or_else(|| {
                        ModelRelationRefusal::Fault(InternalFault::new(
                            "EN-1",
                            "relation-edge-transition",
                        ))
                    })
            })
            .collect::<Result<_, _>>()?;
        stats.relation_tuples = stats.relation_tuples.checked_add(1).ok_or_else(|| {
            ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-count-fits"))
        })?;
        let evaluation = request
            .evaluator
            .evaluate_model_relation(
                request.relation,
                ModelRelationTuple {
                    transitions: &transitions,
                    results: &results,
                    pre: &pre,
                    post: &post,
                },
                ctx,
            )
            .map_err(ModelRelationRefusal::Fault)?;
        match evaluation {
            fsl_eval::value::ModelRelationEvaluation::Holds => {}
            fsl_eval::value::ModelRelationEvaluation::Refuted => {
                let traces = match relation_traces(
                    &graphs,
                    &systems,
                    &execution_subjects,
                    &chosen,
                    executions,
                    request.relation.execution_aliases(),
                    ctx,
                ) {
                    Ok(traces) => traces,
                    Err(fail) => return fail.settle(stats, ctx),
                };
                return Ok(ModelRelationOutcome::Refuted {
                    counterexample: Box::new(HyperCounterexample {
                        kind: HyperCounterexampleKind::StepTuple,
                        instance: Vec::new(),
                        traces,
                        trace_position: 0,
                    }),
                    stats,
                });
            }
            fsl_eval::value::ModelRelationEvaluation::Undefined(cause) => {
                let traces = match relation_traces(
                    &graphs,
                    &systems,
                    &execution_subjects,
                    &chosen,
                    executions,
                    request.relation.execution_aliases(),
                    ctx,
                ) {
                    Ok(traces) => traces,
                    Err(fail) => return fail.settle(stats, ctx),
                };
                let state_keys = match chosen
                    .iter()
                    .enumerate()
                    .map(|(index, edge)| {
                        exact_state_key(
                            &graphs[execution_subjects[index]],
                            &systems[execution_subjects[index]],
                            edge.target,
                            ctx,
                        )
                    })
                    .collect::<Result<_, _>>()
                {
                    Ok(keys) => keys,
                    Err(fail) => return fail.settle(stats, ctx),
                };
                let variables = executions
                    .iter()
                    .zip(request.relation.execution_aliases())
                    .map(|((variable, _), alias)| (variable.clone(), alias.clone()))
                    .collect();
                return Ok(ModelRelationOutcome::Refuted {
                    counterexample: Box::new(HyperCounterexample {
                        kind: HyperCounterexampleKind::Undefined(HyperUndefined {
                            position: 0,
                            state_keys,
                            variables,
                            locus: HyperLocus::RelationBody,
                            transition: None,
                            cause,
                        }),
                        instance: Vec::new(),
                        traces,
                        trace_position: 0,
                    }),
                    stats,
                });
            }
            fsl_eval::value::ModelRelationEvaluation::Undetermined(
                ClauseOutcome::KernelStopped(stop),
            ) => return Fail::from(stop).settle(stats, ctx),
            fsl_eval::value::ModelRelationEvaluation::Undetermined(_) => {
                return Ok(ModelRelationOutcome::Undecided { stats });
            }
        }
        if !advance_tuple(&mut positions, &edges) {
            break;
        }
    }
    Ok(if let Some(depth) = bounded_depth {
        ModelRelationOutcome::BoundReached { depth, stats }
    } else {
        closed_outcome(&request, &graphs, stats, evidence_mode)?
    })
}

#[implements("FR-126-AC-33")]
fn closed_outcome(
    request: &ModelRelationInput<'_>,
    graphs: &[RelationGraph],
    stats: ModelRelationStats,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> Result<ModelRelationOutcome, ModelRelationRefusal> {
    if let Some(fingerprint) = request.fingerprint {
        let fingerprint_key_inputs = graphs
            .iter()
            .map(RelationGraph::fingerprint_key_inputs)
            .fold(0_u64, u64::saturating_add);
        Ok(ModelRelationOutcome::FingerprintComplete {
            fingerprint_bits: fingerprint.bits.get(),
            fingerprint_seed: fingerprint.seed.bytes(),
            fingerprint_key_inputs,
            stats,
        })
    } else if evidence_mode.is_checked() {
        Ok(ModelRelationOutcome::Holds {
            certificate: certificate(request, graphs)?,
            stats,
        })
    } else {
        Ok(ModelRelationOutcome::HoldsUnchecked { stats })
    }
}

fn advance_tuple(positions: &mut [usize], choices: &[Vec<usize>]) -> bool {
    for index in (0..positions.len()).rev() {
        positions[index] += 1;
        if positions[index] < choices[index].len() {
            return true;
        }
        positions[index] = 0;
    }
    false
}

fn relation_traces(
    graphs: &[RelationGraph],
    systems: &[ModelSystem<'_>],
    execution_subjects: &[usize],
    chosen: &[&RelationEdge],
    executions: &[(String, filament_checked::model::operation::OperationKey)],
    aliases: &[String],
    ctx: &EvalContext<'_>,
) -> Result<Vec<HyperTrace>, Fail> {
    chosen
        .iter()
        .enumerate()
        .map(|(index, edge)| {
            trace_to_edge(
                &graphs[execution_subjects[index]],
                &systems[execution_subjects[index]],
                edge,
                &executions[index].0,
                &aliases[index],
                ctx,
            )
        })
        .collect()
}

#[implements("FR-126-AC-33", "FR-179-AC-2", "FR-179-AC-4")]
fn trace_to_edge(
    graph: &RelationGraph,
    system: &ModelSystem<'_>,
    last: &RelationEdge,
    variable: &str,
    alias: &str,
    ctx: &EvalContext<'_>,
) -> Result<HyperTrace, Fail> {
    let fault = |invariant| Fail::Fault(InternalFault::new("S6a", invariant));
    let mut current = last.source;
    let mut path = Vec::new();
    loop {
        exec::poll(ctx).map_err(Fail::from)?;
        if let Some((initial_index, _)) = graph
            .initial()
            .iter()
            .enumerate()
            .find(|(_, initial)| **initial == current)
        {
            let initial =
                u32::try_from(initial_index).map_err(|_| fault("relation-initial-index-fits"))?;
            path.reverse();
            path.push(last.clone());
            let mut results = Vec::with_capacity(path.len());
            let steps = path
                .into_iter()
                .map(|edge| {
                    let transition = graph
                        .transition(&edge)
                        .ok_or_else(|| fault("relation-edge-transition"))?;
                    results.push(transition.result.clone());
                    Ok(HyperStep::Model(ModelStep {
                        transition: transition.transition.clone(),
                        post_state: exact_state_key(graph, system, edge.target, ctx)?,
                        delay: None,
                    }))
                })
                .collect::<Result<_, Fail>>()?;
            return Ok(HyperTrace {
                variable: variable.to_owned(),
                alias: alias.to_owned(),
                initial,
                steps,
                results,
                marks: Vec::new(),
            });
        }
        let current_depth = graph
            .depth(current)
            .ok_or_else(|| fault("relation-trace-state-exists"))?;
        if current_depth == 0 {
            return Err(fault("relation-trace-reaches-initial"));
        }
        let retained_edges = graph
            .edges()
            .map_err(|_| fault("relation-trace-edges-closed"))?;
        let incoming = retained_edges.iter().find(|edge| {
            edge.target == current
                && graph
                    .depth(edge.source)
                    .is_some_and(|source| source.saturating_add(1) == current_depth)
        });
        let Some(incoming) = incoming else {
            return Err(fault("relation-trace-predecessor-exists"));
        };
        path.push(incoming.clone());
        current = incoming.source;
    }
}

#[implements("FR-126-AC-33", "FR-179-AC-2", "FR-179-AC-4")]
fn exact_state_key(
    graph: &RelationGraph,
    system: &ModelSystem<'_>,
    id: super::ProductStateId,
    ctx: &EvalContext<'_>,
) -> Result<StateKey, Fail> {
    let state = graph
        .state_at(id)
        .ok_or_else(|| Fail::Fault(InternalFault::new("S6a", "relation-state-reconstructs")))?;
    system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )
        .map(|(_, key)| key)
        .map_err(|error| Fail::key(error, "relation-state-key-encodes"))
}

/// Write only the retained evidence; the independent checker recomputes it.
fn certificate(
    request: &ModelRelationInput<'_>,
    graphs: &[RelationGraph],
) -> Result<fsl_replay_base::model_check::outcome::ProductClosureCertificate, ModelRelationRefusal>
{
    let mut subjects = Vec::new();
    for (alias, graph) in request.relation.aliases().iter().zip(graphs) {
        let mut states = Vec::new();
        states.try_reserve_exact(graph.state_count()).map_err(|_| {
            ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-state-key-allocation"))
        })?;
        for index in 0..graph.state_count() {
            let id = graph.id_at(index).ok_or_else(|| {
                ModelRelationRefusal::Fault(InternalFault::new("EN-1", "relation-state-id"))
            })?;
            let bytes = graph.canonical_key(id).ok_or_else(|| {
                ModelRelationRefusal::Fault(InternalFault::new(
                    "EN-1",
                    "relation-state-key-not-exact",
                ))
            })?;
            states.push(StateKey::from_canonical_bytes(bytes));
        }
        states.sort();
        let mut executions = Vec::new();
        for ((name, operation), owner) in request
            .relation
            .executions()
            .iter()
            .zip(request.relation.execution_aliases())
        {
            if owner != alias {
                continue;
            }
            let operation = operation_name(operation)?;
            let retained_edges = graph
                .edges()
                .map_err(|error| ModelRelationRefusal::Model(product_store_error(error)))?;
            let transitions = retained_edges
                .iter()
                .filter(|edge| {
                    graph
                        .transition(edge)
                        .is_some_and(|transition| transition.transition.operation() == operation)
                })
                .map(|edge| {
                    let transition = graph.transition(edge).ok_or_else(|| {
                        ModelRelationRefusal::Fault(InternalFault::new(
                            "EN-1",
                            "relation-edge-transition",
                        ))
                    })?;
                    let state_key = |id| {
                        graph
                            .canonical_key(id)
                            .map(StateKey::from_canonical_bytes)
                            .ok_or_else(|| {
                                ModelRelationRefusal::Fault(InternalFault::new(
                                    "EN-1",
                                    "relation-edge-state-key-not-exact",
                                ))
                            })
                    };
                    Ok(fsl_replay_base::model_check::outcome::HyperTransitionEdge {
                        pre_state: state_key(edge.source)?,
                        transition: transition.transition.clone(),
                        post_state: state_key(edge.target)?,
                        result: transition.result.clone(),
                    })
                })
                .collect::<Result<Vec<_>, ModelRelationRefusal>>()?;
            executions.push(fsl_replay_base::model_check::outcome::HyperExecutionEdges {
                execution: name.clone(),
                transitions,
            });
        }
        subjects.push(fsl_replay_base::model_check::outcome::HyperSubjectClosure {
            alias: alias.clone(),
            states,
            executions,
        });
    }
    Ok(
        fsl_replay_base::model_check::outcome::ProductClosureCertificate {
            form: filament_checked::model::hyper::HyperForm::StepRelation,
            instance: Vec::new(),
            reduction: None,
            closure: fsl_replay_base::model_check::outcome::ProductClosure::Relation(subjects),
            components: None,
        },
    )
}
