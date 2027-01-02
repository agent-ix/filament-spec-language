// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-167 (ADR-022 GE-1, GM-6): phase 1, one canonical breadth-first
//! exploration of the subject for every state-graph item.
//!
//! Initial states are taken in ascending state-key order, equal keys
//! coalescing into one node, and successors in transition-identity bytes,
//! then post-state key bytes, order (FR-101). A node is labelled when it is
//! taken from the frontier, then expanded. Edges are retained only when an
//! item needs graph analysis. A node is
//! open when the run did not learn all of its outgoing edges:
//!
//! - `MaxDepth`: it is at the horizon and has a successor, which the run does
//!   not follow;
//! - `ConstraintBoundary`: the selected state constraint is false at it, so it
//!   is not expanded (FR-158);
//! - `UndecidedSuccessor`: its expansion evaluated a contract conjunction
//!   undecided, the successors the expansion did return being retained and
//!   explored; the selected state constraint is undefined at it; or it has no
//!   successor and a refused `terminal when` leaves it undecided;
//! - `NotExpanded`: it was discovered and not expanded, or partly expanded,
//!   when a limit or a cancellation stopped the run.
//!
//! The first node in discovery order where one of the subject's own
//! expressions (a guard, the `terminal when` predicate, the selected state
//! constraint) is undefined is kept with the graph, and refutes every
//! state-graph item (FR-168 "Undefined evaluation").
//!
//! The deadlock-freedom item is decided on the same exploration, as FR-126
//! decides it: the first node in discovery order whose expansion evaluates a
//! contract conjunction undefined, or that is deadlocked, is its violation,
//! with the canonical breadth-first path to it.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{SafetyState, SafetyTranslation};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    guard_stop, BorrowedRelation, GuardSite, GuardStop, ModelFinding, ModelSimState, ModelSystem,
    TerminalClass, UndefinedContract,
};
use fsl_eval::simulation::{
    ConstraintValue, ExpansionFailure, InitialStateRefusal, NativeParentOrdinal, StateKey,
    SubjectSystem, SymmetryGroup,
};
use fsl_eval::simulation::model::native_ir::NativeIrExportError;
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ExpansionEvent, ExpansionScratch, ObservationContext, SuccessorSink,
};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, ModelStep, TemporalCounterexample, UndefinedEvaluation, UndefinedLocus,
    UndefinedSite,
};
use fsl_replay_base::model_check::item::ItemRefusal;
use fsl_replay_base::model_check::outcome::{
    ModelCheckOutcome, ReductionCause, RunStats, UndecidedCause,
};
use fsl_replay_base::model_check::state_graph::OpenCause;
use fsl_replay_base::proof_result::proof_certificate::{ClosureCertificate, ProductStateRef};
use fsl_replay_base::proof_result::state_graph_record::{GraphUndefined, RunEnd};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

use super::super::ample::Por;
use super::{
    cancelled, expansion_stop, kernel_halt, stopped, Budgets, ExploredStateGraph, GraphEdge,
    GraphNode, GraphStats, Halt, InstanceView, ParentLink, PredicateLabel, StateGraphNodeIndex,
};
use crate::model_check::check::{
    key_refusal, product_store_error, stopped_refusal, widen, EN1_STATE_OVERHEAD_BYTES,
};
use crate::model_check::graph::GraphIdentityStore;
use crate::model_check::initial::{admit_initial, Refused};
use fsl_eval_kernel::model_check::ordered_frontier::{self, OrderedProducer};
use crate::model_check::refusal::fault;
use crate::model_check::refusal::ModelCheckRefusal;
use crate::model_check::FingerprintOptions;
use fsl_engine_kernel::model_check::runtime_contract::{
    CheckedStepDiscovery, Insertion, StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::Setting;
use fsl_replay_base::model_check::fingerprint::fingerprint;
use fsl_replay_base::model_check::spill::SeenSetBackend;
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};

/// Read every successor's current freshness before ample-set selection.
/// This C3 preflight cannot admit or store candidates.
fn por_c3_freshness_preflight<'a>(
    store: &GraphIdentityStore,
    successors: impl IntoIterator<Item = (&'a ModelTransition, &'a [u8])>,
) -> Result<BTreeMap<ModelTransition, bool>, ModelCheckRefusal> {
    let mut freshness = BTreeMap::new();
    for (transition, identity) in successors {
        let fresh = store
            .lookup_bytes(identity)
            .map_err(product_store_error)?
            .is_none();
        freshness.insert(transition.clone(), fresh);
    }
    Ok(freshness)
}

/// Why keying one initial state failed.
enum Keying {
    /// Canonicalising it stopped.
    Stop(ExpansionFailure),
    /// Its key has no encoding.
    Refused(ModelCheckRefusal),
}

/// The admitted roots and the declaration-order mapping both phases use.
pub(super) struct Initial {
    nodes: Vec<(usize, (StateKey, ModelSimState))>,
    /// Final graph.initial slots. Equal declarations form a circular list
    /// until the sorted representative receives its discovery index.
    declarations: Vec<StateGraphNodeIndex>,
    pub(super) starts: Vec<ModelSimState>,
}

impl Initial {
    /// Admit before sampling or checking symmetry closure. Keep the concrete
    /// starts only when one of those steps needs them.
    #[implements("FR-101-AC-9", "FR-126-AC-26", "FR-126-AC-35")]
    pub(super) fn admit(
        system: &ModelSystem<'_>,
        symmetry: &SymmetryGroup,
        max_states: usize,
        ceiling: Option<u64>,
        retain_starts: bool,
        budgets: Budgets,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Self, Halt>, ModelCheckRefusal> {
        let mut declarations = Vec::new();
        let mut starts = Vec::new();
        let distinct = std::cell::Cell::new(0usize);
        let observed = ceiling.map(|_| &distinct);
        let mut stream = system.initial_for_search(max_states, Some(symmetry), None, observed);
        let nodes = admit_initial(
            |ctx| stream.next_with(ctx),
            max_states,
            ceiling,
            |_, start, ctx| {
                if retain_starts {
                    starts.push(start.clone());
                }
                let state = if symmetry.is_trivial() {
                    start
                } else {
                    system
                        .canonicalise(&start, symmetry, ctx.bounds(), ctx.builder())
                        .map_err(Keying::Stop)?
                        .0
                };
                let key = system
                    .canonical_state_key(&state, ctx)
                    .map_err(|refused| Keying::Refused(key_refusal(refused)))?;
                Ok((key.clone(), (key, state)))
            },
            |index, first| {
                if index == first && observed.is_some() {
                    distinct.set(distinct.get() + 1);
                }
                declarations.push(StateGraphNodeIndex(index));
                declarations.swap(index, first);
            },
            ctx,
        );
        match nodes {
            Ok(nodes) => Ok(Ok(Self {
                nodes,
                declarations,
                starts,
            })),
            Err(Refused::SpillLimit(bytes)) => {
                Ok(Err(stopped(ModelCheckLimit::SpillMemoryBytes, bytes)))
            }
            Err(Refused::Storage(error)) => Err(ModelCheckRefusal::SpillStorage(error)),
            Err(Refused::OverBudget) => {
                Ok(Err(stopped(ModelCheckLimit::MaxStates, widen(max_states))))
            }
            Err(Refused::Construction(InitialStateRefusal::OverBudget(_))) => {
                Ok(Err(stopped(ModelCheckLimit::MaxStates, widen(max_states))))
            }
            Err(Refused::Construction(InitialStateRefusal::Encoding(refusal))) => {
                Err(ModelCheckRefusal::Encoding(refusal))
            }
            Err(Refused::Construction(InitialStateRefusal::Expansion(stop))) => {
                Ok(Err(expansion_stop(stop, budgets, ctx)?))
            }
            Err(Refused::Construction(InitialStateRefusal::Construction(refusal))) => {
                Err(ModelCheckRefusal::Protocol(refusal))
            }
            Err(Refused::Keying(Keying::Stop(stop))) => {
                Ok(Err(expansion_stop(stop, budgets, ctx)?))
            }
            Err(Refused::Keying(Keying::Refused(refusal))) => Err(refusal),
        }
    }
}

/// The explored graph of a run that explored nothing.
pub(super) fn empty(end: RunEnd) -> ExploredStateGraph {
    ExploredStateGraph {
        nodes: Vec::new(),
        edges: Vec::new(),
        transitions: Vec::new(),
        open: BTreeMap::new(),
        end,
        stats: GraphStats::default(),
        outgoing: Vec::new(),
        parent: Vec::new(),
        root: Vec::new(),
        initial: Vec::new(),
        subject_undefined: None,
        fingerprint: None,
    }
}

/// What the deadlock-freedom item found at the first node that decided it.
enum DeadlockEvent {
    Violated(Box<CounterexampleKind>, usize),
    Undecided,
}

/// Phase 1's result: the graph and the deadlock-freedom item's outcome.
pub(super) struct Explored {
    pub(super) graph: ExploredStateGraph,
    pub(super) deadlock: Option<ModelCheckOutcome>,
    pub(super) reduced: bool,
    pub(super) partial_order_reduced: bool,
    pub(super) fingerprint_key_inputs: u64,
    pub(super) replay: Option<StateReplay>,
}

/// Compact roots retained only until fingerprint-mode decisions finish.
pub(super) struct StateReplay {
    roots: Vec<ModelSimState>,
    symmetry: SymmetryGroup,
    fingerprint: FingerprintOptions,
}

/// Phase 1 of one run.
pub(super) struct Exploration<'r, 'a, 'v> {
    pub(super) system: &'r ModelSystem<'a>,
    pub(super) evidence: EvidenceMode,
    pub(super) limits: &'r ModelCheckLimits,
    pub(super) horizon: Option<usize>,
    pub(super) budgets: Budgets,
    pub(super) views: &'r [Vec<InstanceView<'v>>],
    /// The selected state constraint, which the pre-check resolved.
    pub(super) constraint: Option<&'r str>,
    pub(super) deadlock_freedom: bool,
    pub(super) por: Option<&'r Por<'r, 'a>>,
    pub(super) declared_symmetry: &'r SymmetryGroup,
    pub(super) symmetry: &'r SymmetryGroup,
    /// The run's `analysis.retained_bytes` allowance (FR-255).
    pub(super) retained: &'r Budget,
    /// Inexact identity for subject-state coalescing (FR-126-AC-33).
    pub(super) fingerprint: Option<FingerprintOptions>,
    /// Resident frontier/seen-set ceiling; absent means no spill files.
    pub(super) spill_memory_ceiling_bytes: Option<u64>,
}

/// The run's working state.
struct Walk {
    graph: ExploredStateGraph,
    /// Packed payloads exist only until their node is expanded. The graph
    /// keeps canonical keys and parent metadata for later counterexample replay.
    states: Vec<Option<RetainedModelState>>,
    roots: Vec<ModelSimState>,
    /// Number of state-key inputs hashed during this exploration.
    fingerprint_key_inputs: u64,
    /// Path-only deadlock checks keep one count per source instead of an edge
    /// adjacency list.
    path_only: bool,
    /// Every admitted transition, including those omitted from a path-only
    /// graph.
    transitions: usize,
    /// Transition identities shared by retained edges and parent links.
    transition_ids: HashMap<Arc<[u8]>, Vec<usize>>,
    deadlock: Option<DeadlockEvent>,
    horizon_cut: bool,
    reduced: bool,
    partial_order_reduced: bool,
}

struct GraphProducer<'run, 'r, 'a, 'v> {
    exploration: &'run Exploration<'r, 'a, 'v>,
    store: GraphIdentityStore,
    initial: Option<Initial>,
    walk: Walk,
    accounting: Option<&'run mut Result<ItemAccounting, AccountingError>>,
}

struct PreparedNode {
    state: RetainedModelState,
    key: StateKey,
    identity: Option<Vec<u8>>,
    depth: usize,
    parent: Option<ParentLink>,
    root: usize,
}

enum RetainedModelState {
    /// The exact producer-packed canonical C1 row plus its checked model view.
    BoundC1 {
        row: fsl_eval::simulation::PackedModelState,
        state: Box<ModelSimState>,
    },
}

impl RetainedModelState {
    fn retain_bound_c1(
        state: ModelSimState,
        row: fsl_eval::simulation::PackedModelState,
    ) -> Self {
        Self::BoundC1 {
            row,
            state: Box::new(state),
        }
    }

    #[implements("FR-101-AC-21")]
    fn restore(self) -> (ModelSimState, fsl_eval::simulation::PackedModelState) {
        match self {
            Self::BoundC1 { row, state } => (*state, row),
        }
    }
}

struct GraphCandidate {
    order: Arc<[u8]>,
    key: StateKey,
    digest: Option<Vec<u8>>,
    transition: ModelTransition,
    state: ModelSimState,
    c1: fsl_eval::simulation::PackedModelState,
    permutation: fsl_eval::simulation::Permutation,
}

enum GraphC3Error {
    Expansion(ExpansionFailure),
    Refusal(ModelCheckRefusal),
}

impl From<ExpansionFailure> for GraphC3Error {
    fn from(error: ExpansionFailure) -> Self {
        Self::Expansion(error)
    }
}

struct GraphC3Sink<'e, 'r, 'a, 'v, 's, 'm, 'c, 'o, 'w> {
    exploration: &'e Exploration<'r, 'a, 'v>,
    relation: &'e BorrowedRelation<'s, 'm>,
    parent_context: &'c ObservationContext<'o>,
    walk: &'w mut Walk,
    accounting: Option<&'w mut Result<ItemAccounting, AccountingError>>,
    candidates: Vec<GraphCandidate>,
    findings: Vec<ModelFinding>,
    undecided_occurrence: bool,
}

impl SuccessorSink for GraphC3Sink<'_, '_, '_, '_, '_, '_, '_, '_, '_> {
    type Error = GraphC3Error;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        match event {
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                let bound = self.relation.bind_product_step(
                    self.parent_context,
                    step,
                    self.exploration.symmetry,
                    eval,
                )?;
                let state = bound.canonical_state().clone();
                let permutation = bound.permutation().clone();
                let transition = bound.transition().clone();
                let c1 = bound.into_c1();
                let order = self
                    .exploration
                    .system
                    .shared_transition_key(&transition)
                    .map_err(|error| {
                        GraphC3Error::Refusal(ModelCheckRefusal::Encoding(error))
                    })?;
                let key = self
                    .exploration
                    .system
                    .canonical_state_key(&state, eval)
                    .map_err(|error| GraphC3Error::Refusal(key_refusal(error)))?;
                let digest = self.exploration.record_fingerprint(
                    key.as_bytes(),
                    self.walk,
                    self.accounting.as_deref_mut(),
                );
                self.candidates.push(GraphCandidate {
                    order,
                    key,
                    digest,
                    transition,
                    state,
                    c1,
                    permutation,
                });
            }
            ExpansionEvent::Finding { finding, .. } => self.findings.push(finding.clone()),
            ExpansionEvent::Undefined { .. } | ExpansionEvent::Refused { .. } => {
                self.undecided_occurrence = true;
            }
            ExpansionEvent::Disabled { .. } => {}
        }
        Ok(())
    }
}

impl StateReplay {
    /// Reconstruct one exact key by replaying only its first-parent path.
    pub(super) fn key_at(
        &self,
        system: &ModelSystem<'_>,
        graph: &ExploredStateGraph,
        node: StateGraphNodeIndex,
        ctx: &mut EvalContext<'_>,
    ) -> Result<StateKey, ModelCheckRefusal> {
        let Some(_) = graph
            .nodes
            .get(node.0)
            .and_then(|node| node.identity.as_ref())
        else {
            return Err(fault("fingerprint-node-has-an-identity"));
        };
        let mut path = Vec::new();
        let mut cursor = node.0;
        while let Some(parent) = graph.parent.get(cursor).and_then(Option::as_ref) {
            let (source, transition) = match parent {
                ParentLink::Edge(edge) => {
                    let edge = graph
                        .edges
                        .get(*edge)
                        .ok_or_else(|| fault("fingerprint-parent-edge-exists"))?;
                    (edge.source, edge.transition)
                }
                ParentLink::Path { source, transition } => (*source, *transition),
            };
            path.push((cursor, transition));
            cursor = source.0;
        }
        // Roots occupy the first discovery slots. The declaration ordinal
        // kept in graph.root identifies the witness, not the replay payload.
        let mut state = self
            .roots
            .get(cursor)
            .cloned()
            .ok_or_else(|| fault("fingerprint-root-state-retained"))?;
        for (child, transition_index) in path.into_iter().rev() {
            let expected = graph
                .transitions
                .get(transition_index)
                .ok_or_else(|| fault("fingerprint-parent-transition-exists"))?;
            let expansion = system
                .successors_bounded(&state, ctx)
                .map_err(|stop| replay_refusal(stop, "fingerprint-parent-expansion-replays"))?
                .0;
            let mut successors = Vec::with_capacity(expansion.successors.len());
            for (transition, successor) in expansion.successors {
                let order = system.shared_transition_key(&transition)?;
                let (canonical, _) = if self.symmetry.is_trivial() {
                    (successor, fsl_eval::simulation::Permutation::identity())
                } else {
                    system
                        .canonicalise(&successor, &self.symmetry, ctx.bounds(), ctx.builder())
                        .map_err(|stop| replay_refusal(stop, "fingerprint-parent-canonicalises"))?
                };
                let key = system
                    .canonical_state_key(&canonical, ctx)
                    .map_err(key_refusal)?;
                successors.push((order, key, transition, canonical));
            }
            successors.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
            let target_identity = graph
                .nodes
                .get(child)
                .and_then(|node| node.identity.as_ref())
                .ok_or_else(|| fault("fingerprint-child-has-an-identity"))?;
            state = successors
                .into_iter()
                .find_map(|(_, key, candidate, canonical)| {
                    (candidate == *expected
                        && fingerprint(self.fingerprint, key.as_bytes()) == *target_identity)
                        .then_some(canonical)
                })
                .ok_or_else(|| fault("fingerprint-parent-transition-replays-to-identity"))?;
        }
        system.canonical_state_key(&state, ctx).map_err(key_refusal)
    }
}

/// The refusal of a replay step that stopped: a kernel stop is carried
/// unchanged, any other stop breaks the replay's `invariant`.
fn replay_refusal(stop: ExpansionFailure, invariant: &'static str) -> ModelCheckRefusal {
    if stop.stop_record().is_some() || stop.allocation_requested().is_some() {
        ModelCheckRefusal::StateUnobservable(stop)
    } else {
        fault(invariant)
    }
}

impl Walk {
    /// Mark `at` and every queued node `NotExpanded`.
    fn halt(&mut self, at: usize) {
        self.halt_queued();
        self.graph
            .open
            .insert(StateGraphNodeIndex(at), OpenCause::NotExpanded);
    }

    /// Mark every queued node `NotExpanded`.
    fn halt_queued(&mut self) {
        for node in 0..self.states.len() {
            if self.states[node].is_some() {
                self.graph
                    .open
                    .insert(StateGraphNodeIndex(node), OpenCause::NotExpanded);
            }
        }
    }

    /// Keep `at` as the node where one of the subject's expressions is
    /// undefined. Nodes are expanded in discovery order, so the first one
    /// kept is the earliest.
    fn subject_undefined(
        &mut self,
        at: usize,
        state_key: StateKey,
        locus: Option<ExpressionLocation>,
        transition: Option<ModelTransition>,
        cause: UndefinedCause,
    ) {
        self.graph.subject_undefined.get_or_insert_with(|| {
            (
                StateGraphNodeIndex(at),
                GraphUndefined {
                    predicate: None,
                    transition,
                    state_key: state_key.clone(),
                    locus,
                    cause,
                },
            )
        });
    }

    /// The deadlock-freedom item's violation by an undefined evaluation at
    /// node `at`.
    fn undefined_violation(
        &self,
        at: usize,
        state_key: StateKey,
        locus: UndefinedLocus,
        transition: Option<ModelTransition>,
        cause: UndefinedCause,
    ) -> DeadlockEvent {
        let node = &self.graph.nodes[at];
        DeadlockEvent::Violated(
            Box::new(CounterexampleKind::UndefinedEvaluation(
                UndefinedEvaluation {
                    site: UndefinedSite {
                        position: node.depth,
                        state_key: state_key.clone(),
                        locus,
                        transition,
                        time: None,
                    },
                    cause,
                },
            )),
            at,
        )
    }

    fn reserve_node(&mut self) -> Result<(), StoreError> {
        reserve_slot(&mut self.graph.nodes)?;
        reserve_slot(&mut self.graph.outgoing)?;
        reserve_slot(&mut self.graph.parent)?;
        reserve_slot(&mut self.graph.root)?;
        reserve_slot(&mut self.states)
    }

    fn publish_node(&mut self, id: StoreProductStateId, node: PreparedNode) {
        debug_assert_eq!(id.index(), self.graph.nodes.len());
        self.graph.nodes.push(GraphNode {
            key: node.identity.is_none().then_some(node.key),
            identity: node.identity,
            depth: widen(node.depth),
            labels: Vec::new(),
        });
        self.graph.outgoing.push(Vec::new());
        self.graph.parent.push(node.parent);
        self.graph.root.push(node.root);
        self.states.push(Some(node.state));
    }
}

impl OrderedProducer<EvalContext<'_>> for GraphProducer<'_, '_, '_, '_> {
    type Frontier = GraphIdentityStore;
    type Error = ModelCheckRefusal;

    fn admit_roots(&mut self, ctx: &mut EvalContext<'_>) -> Result<bool, Self::Error> {
        let Initial {
            nodes,
            mut declarations,
            ..
        } = self
            .initial
            .take()
            .ok_or_else(|| fault("state-graph-roots-are-admitted-once"))?;
        let exploration = self.exploration;
        let walk = &mut self.walk;
        for (index, (key, state)) in nodes {
            let digest = exploration
                .fingerprint
                .map(|options| fingerprint(options, key.as_bytes()));
            let identity = digest.as_deref().unwrap_or_else(|| key.as_bytes());
            let mut staged = None;
            let mut packing_stop = None;
            let discovery = self.store.discover_root_bytes(identity, || {
                walk.reserve_node()?;
                let root = if exploration.fingerprint.is_some() {
                    reserve_slot(&mut walk.roots)?;
                    Some(state.clone())
                } else {
                    None
                };
                let c1 = match exploration.system.pack_state(&state, ctx) {
                    Ok(Some(row)) => row,
                    Ok(None) => {
                        packing_stop = Some(ExpansionFailure::fault(CatalogCode::new(
                            "runtime_invariant",
                            "state-graph-root-c1-row-is-available",
                        )));
                        return Err(StoreError::new(StoreErrorCode::UnknownId));
                    }
                    Err(stop) => {
                        packing_stop = Some(stop);
                        return Err(StoreError::new(StoreErrorCode::UnknownId));
                    }
                };
                let state = RetainedModelState::retain_bound_c1(state, c1);
                let owned_identity = copy_key(identity)?;
                let digest = digest.as_ref().map(|digest| copy_key(digest)).transpose()?;
                staged = Some((
                    PreparedNode {
                        state,
                        key: key.clone(),
                        identity: digest,
                        depth: 0,
                        parent: None,
                        root: index,
                    },
                    root,
                ));
                Ok(owned_identity)
            });
            if let Some(stop) = packing_stop {
                let halt = expansion_stop(stop, exploration.budgets, ctx)?;
                super::capture_stop(self.accounting.as_deref_mut(), &halt);
                walk.halt_queued();
                walk.graph.end = halt.into_end(ctx)?;
                return Ok(false);
            }
            let id = match discovery.map_err(product_store_error)? {
                Insertion::Existing(id) => id,
                Insertion::New(id) => {
                    let (node, root) = staged.expect("a new C2 root has a prepared graph node");
                    walk.publish_node(id, node);
                    if let Some(root) = root {
                        walk.roots.push(root);
                    }
                    id
                }
            };
            let mut current = index;
            loop {
                let next = declarations[current].index();
                declarations[current] = StateGraphNodeIndex(id.index());
                if next == index {
                    break;
                }
                current = next;
            }
        }
        walk.graph.initial = declarations;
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
        match self.exploration.visit(
            &mut self.walk,
            parent,
            &mut self.store,
            self.accounting.as_deref_mut(),
            ctx,
        )? {
            Ok(()) => Ok(true),
            Err(halt) => {
                super::capture_stop(self.accounting.as_deref_mut(), &halt);
                self.walk.halt(parent.index());
                self.walk.graph.end = halt.into_end(ctx)?;
                Ok(false)
            }
        }
    }

    fn store_error(error: StoreError) -> Self::Error {
        product_store_error(error)
    }
}

impl Exploration<'_, '_, '_> {
    /// Explore the subject.
    #[implements("FR-167-AC-8", "FR-126-AC-33", "FR-126-AC-34", "FR-1097-AC-16")]
    #[implements("FR-621-AC-37")]
    pub(super) fn run(
        &self,
        initial: Initial,
        mut accounting: Option<
            &mut Result<
                fsl_replay_base::outcome::accounting::ItemAccounting,
                fsl_replay_base::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Explored, ModelCheckRefusal> {
        let walk = Walk {
            graph: empty(RunEnd::Completed),
            states: Vec::new(),
            roots: Vec::new(),
            // Every declaration is a logical input, including equal keys.
            // Resolving their node indices below is not another input.
            fingerprint_key_inputs: self
                .fingerprint
                .map_or(0, |_| widen(initial.declarations.len())),
            path_only: self.deadlock_freedom && self.views.iter().all(Vec::is_empty),
            transitions: 0,
            transition_ids: HashMap::new(),
            deadlock: None,
            horizon_cut: false,
            reduced: !self.symmetry.is_trivial(),
            partial_order_reduced: false,
        };
        super::capture_accounting(accounting.as_deref_mut(), |record| {
            record.set_limit(
                ModelCheckLimit::AnalysisRetainedBytes.as_str(),
                self.retained.held_bound(fsl_foundation::held_setting!(
                    fsl_foundation::Setting::AnalysisRetainedBytes
                )),
            )?;
            if let Some(options) = self.fingerprint {
                record.set_fingerprint(
                    options.bits.get(),
                    &options.seed.bytes(),
                    walk.fingerprint_key_inputs,
                )?;
            }
            Ok(())
        });
        let mut store = GraphIdentityStore::with_backend(
            self.limits.limits.max_states,
            SeenSetBackend::new(self.spill_memory_ceiling_bytes),
        );
        store.start_queue(self.spill_memory_ceiling_bytes);
        let mut producer = GraphProducer {
            exploration: self,
            store,
            initial: Some(initial),
            walk,
            accounting,
        };
        producer.walk.graph.fingerprint = self.fingerprint;
        let result = ordered_frontier::explore(&mut producer, ctx);
        let cleanup = producer.store.close().map_err(product_store_error);
        if !matches!(result, Err(ModelCheckRefusal::SpillStorage(_))) {
            cleanup?;
        }
        result?;
        self.finish(producer.walk, ctx)
    }

    /// Label and expand node `at`.
    #[implements(
        "FR-101-AC-1",
        "FR-126-AC-26",
        "FR-126-AC-32",
        "FR-167-AC-7",
        "FR-168-AC-11",
        "FR-168-AC-12",
        "FR-168-AC-13",
        "FR-168-AC-16"
    )]
    fn visit(
        &self,
        walk: &mut Walk,
        parent: StoreProductStateId,
        store: &mut GraphIdentityStore,
        mut accounting: Option<
            &mut Result<
                fsl_replay_base::outcome::accounting::ItemAccounting,
                fsl_replay_base::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), Halt>, ModelCheckRefusal> {
        let at = parent.index();
        if let Some(halt) = cancelled(ctx) {
            return Ok(Err(halt));
        }
        let state = walk.states[at]
            .take()
            .ok_or_else(|| fault("a-state-is-expanded-at-most-once"))?;
        let (state, retained_c1) = state.restore();
        let relation = match self.system.borrowed_product_relation(&state, ctx) {
            Ok(Some(relation)) => relation,
            Ok(None) => return Err(fault("state-graph-borrowed-relation-prepares")),
            Err(NativeIrExportError::Model(stop) | NativeIrExportError::Meter(stop)) => {
                return expansion_stop(stop, self.budgets, ctx).map(Err)
            }
            Err(NativeIrExportError::Admission(error)) => {
                return Err(ModelCheckRefusal::Admission(Box::new(error)))
            }
            Err(NativeIrExportError::Unsupported { .. } | NativeIrExportError::UnrepresentableLayout) => {
                return Err(fault("state-graph-borrowed-relation-covers-row"))
            }
        };
        let parent_ordinal = NativeParentOrdinal(
            store
                .discovery_ordinal(parent)
                .map_err(product_store_error)? as u128,
        );
        let same_row = match retained_c1.with_row_view(|source| {
            relation.root().with_row_view(|root| source == root)
        }) {
            Ok(Ok(same_row)) => same_row,
            Ok(Err(_)) | Err(_) => {
                return Err(fault("state-graph-retained-c1-row-is-readable"))
            }
        };
        if !same_row {
            return Err(fault("state-graph-retained-c1-row-matches-reopened-root"));
        }
        let context = retained_c1.with_row_view(|row| relation.context(parent_ordinal, row));
        let parent_context = match context {
            Ok(Ok(context)) => context,
            Ok(Err(stop)) => return expansion_stop(stop, self.budgets, ctx).map(Err),
            Err(_) => return Err(fault("state-graph-parent-row-is-readable")),
        };
        // The packed payload restores the state without its key memo. Exact
        // nodes already hold that key; fingerprint nodes hold only a digest.
        let state_key = match &walk.graph.nodes[at].key {
            Some(key) => key.clone(),
            None => self
                .system
                .canonical_state_key(&state, ctx)
                .map_err(key_refusal)?,
        };
        if let Err(halt) = self.label_node(walk, at, &relation, &parent_context, ctx)? {
            return Ok(Err(halt));
        }
        if let Some(name) = self.constraint {
            let value = relation.with_materialized_observation(
                &parent_context,
                ctx,
                |observed, eval| self.system.constraint_value(observed, name, eval),
            );
            match value {
                Ok(ConstraintValue::Holds) => {}
                // FR-158 "Boundary states": stored and labelled, never
                // expanded, and never a deadlock.
                Ok(ConstraintValue::Boundary) => {
                    walk.graph
                        .open
                        .insert(StateGraphNodeIndex(at), OpenCause::ConstraintBoundary);
                    return Ok(Ok(()));
                }
                Ok(ConstraintValue::Undefined { cause, .. }) => {
                    let locus = match self.system.state_clause_locus(name, ctx) {
                        Ok(locus) => locus,
                        Err(stop) => return Ok(Err(Halt::Stopped(stop))),
                    };
                    walk.graph
                        .open
                        .insert(StateGraphNodeIndex(at), OpenCause::UndecidedSuccessor);
                    walk.subject_undefined(at, state_key.clone(), locus, None, cause.clone());
                    if self.deadlock_freedom && walk.deadlock.is_none() {
                        let locus = UndefinedLocus::Constraint(name.to_owned());
                        walk.deadlock = Some(walk.undefined_violation(
                            at,
                            state_key.clone(),
                            locus,
                            None,
                            cause,
                        ));
                    }
                    return Ok(Ok(()));
                }
                Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                    return Ok(Err(Halt::Incomplete(
                        IncompleteCause::FamilySemanticIncomplete(cause),
                    )));
                }
                Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
            }
        }
        let parent_row = parent_context
            .pre_state()
            .ok_or_else(|| fault("state-graph-parent-context-has-a-row"))?;
        let (summary, mut successors, findings, undecided_occurrence) = {
            let mut scratch = ExpansionScratch::new(&mut []);
            let mut sink = GraphC3Sink {
                exploration: self,
                relation: &relation,
                parent_context: &parent_context,
                walk,
                accounting,
                candidates: Vec::new(),
                findings: Vec::new(),
                undecided_occurrence: false,
            };
            let summary = match relation.expand(
                parent_row,
                &parent_context,
                ctx,
                &mut scratch,
                &mut sink,
            ) {
                Ok(summary) => summary,
                Err(GraphC3Error::Expansion(stop)) => {
                    return expansion_stop(stop, self.budgets, ctx).map(Err)
                }
                Err(GraphC3Error::Refusal(error)) => return Err(error),
            };
            let successors = sink
                .candidates
                .into_iter()
                .map(|candidate| {
                    (
                        candidate.order,
                        candidate.key,
                        candidate.digest,
                        candidate.transition,
                        candidate.state,
                        candidate.c1,
                        candidate.permutation,
                    )
                })
                .collect::<Vec<_>>();
            (
                summary,
                successors,
                sink.findings,
                sink.undecided_occurrence,
            )
        };
        let (undefined, expansion_undecided) = match guard_stop(&findings) {
            Some(GuardStop::Undefined(GuardSite::Contract(contract))) => (Some(contract), false),
            Some(GuardStop::Undefined(GuardSite::Protocol { .. })) => {
                // A model expansion records no protocol finding.
                return Err(fault("a-model-expansion-has-no-protocol-finding"));
            }
            Some(GuardStop::Refused) => (None, true),
            None => (None, false),
        };
        let undecided = expansion_undecided || undecided_occurrence;
        if undefined.is_some() || undecided {
            walk.graph
                .open
                .insert(StateGraphNodeIndex(at), OpenCause::UndecidedSuccessor);
        }
        // An undefined conjunction, a guard or a postcondition, is no
        // disabled transition: it refutes (ADR-018 UE-6).
        if let Some(contract) = &undefined {
            let locus = match self.system.state_clause_locus(&contract.clause, ctx) {
                Ok(locus) => locus,
                Err(stop) => return Ok(Err(Halt::Stopped(stop))),
            };
            walk.subject_undefined(
                at,
                state_key.clone(),
                locus,
                contract.guard_of.clone(),
                contract.cause.clone(),
            );
        }
        let pending = self.deadlock_freedom && walk.deadlock.is_none();
        // FR-124: `terminal when` is read only where no transition is
        // enabled, which an undecided contract leaves unknown.
        let terminal = if !summary.enabled && undefined.is_none() && !undecided {
            match relation.with_materialized_observation(
                &parent_context,
                ctx,
                |observed, eval| self.system.terminal_class(observed, false, eval),
            ) {
                Ok(class) => Some(class),
                Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
            }
        } else {
            None
        };
        match &terminal {
            // A refused declaration may intend the state, so the node stays
            // undecided, whatever another reads (FR-124, FR-167).
            Some(TerminalClass::Undecided { .. }) => {
                walk.graph
                    .open
                    .insert(StateGraphNodeIndex(at), OpenCause::UndecidedSuccessor);
            }
            Some(TerminalClass::Undefined { model, cause }) => {
                let locus = self.system.terminal_locus(model);
                walk.subject_undefined(at, state_key.clone(), locus, None, cause.clone());
            }
            _ => {}
        }
        if pending {
            walk.deadlock = deadlock_event(walk, at, state_key, undefined, undecided, terminal);
        }
        let depth = self.depth_of(walk, at)?;
        if self.horizon.is_some_and(|horizon| depth >= horizon) {
            if summary.enabled {
                walk.horizon_cut = true;
                walk.graph
                    .open
                    .entry(StateGraphNodeIndex(at))
                    .or_insert(OpenCause::MaxDepth);
            }
            return Ok(Ok(()));
        }
        // C3 has already produced each sealed successor once. The producer
        // verified the canonical state against that exact step before this
        // graph candidate was constructed.
        successors.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        let root = walk.graph.root[at];
        let selected = if let Some(por) = self.por {
            let mut enabled: Vec<_> = successors
                .iter()
                .map(|(_, _, _, transition, _, _, _)| (*transition).clone())
                .collect();
            enabled.sort();
            let freshness = por_c3_freshness_preflight(
                store,
                successors.iter().map(|(_, key, digest, transition, _, _, _)| {
                    (
                        transition,
                        digest.as_deref().unwrap_or_else(|| key.as_bytes()),
                    )
                }),
            )?;
            let fresh =
                |transition: &ModelTransition| freshness.get(transition).copied().unwrap_or(false);
            match por.ample(&state, &enabled, &fresh, ctx) {
                Ok(selected) => Some(selected),
                Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
            }
        } else {
            None
        };
        if selected
            .as_ref()
            .is_some_and(|chosen| chosen.len() < successors.len())
        {
            walk.reduced = true;
            walk.partial_order_reduced = true;
        }
        for (order, key, digest, transition, state, c1, permutation) in successors {
            if selected
                .as_ref()
                .is_some_and(|chosen| !chosen.contains(&transition))
            {
                continue;
            }
            if walk.transitions >= self.limits.limits.max_transitions {
                return Ok(Err(stopped(
                    ModelCheckLimit::MaxTransitions,
                    widen(self.limits.limits.max_transitions),
                )));
            }
            let identity = digest.as_deref().unwrap_or_else(|| key.as_bytes());
            // Path-only deadlock runs need a transition only for a state's
            // first predecessor. A hit counts as an occurrence.
            if walk.path_only
                && store
                    .lookup_bytes(identity)
                    .map_err(product_store_error)?
                    .is_some()
            {
                walk.transitions += 1;
                continue;
            }
            let edge = walk.transitions;
            let transition = PreparedTransition::reserve(walk, transition, order)
                .map_err(product_store_error)?;
            let transition_id = transition.id;
            if !walk.path_only {
                reserve_slot(&mut walk.graph.edges).map_err(product_store_error)?;
                reserve_slot(&mut walk.graph.outgoing[at]).map_err(product_store_error)?;
            }
            let mut halted = None;
            let discovery =
                store.discover_successor_by(parent, Some(transition_id), identity, || {
                    match self.retain_successor(key.as_bytes().len(), ctx) {
                        Ok(None) => {}
                        Ok(Some(halt)) => {
                            halted = Some(Ok(halt));
                            return Err(StoreError::new(StoreErrorCode::UnknownId));
                        }
                        Err(refusal) => {
                            halted = Some(Err(refusal));
                            return Err(StoreError::new(StoreErrorCode::UnknownId));
                        }
                    }
                    let state = RetainedModelState::retain_bound_c1(state, c1);
                    let parent = if walk.path_only {
                        ParentLink::Path {
                            source: StateGraphNodeIndex(at),
                            transition: transition_id,
                        }
                    } else {
                        ParentLink::Edge(edge)
                    };
                    walk.reserve_node()?;
                    Ok((
                        copy_key(identity)?,
                        PreparedNode {
                            state,
                            key: key.clone(),
                            identity: digest.as_ref().map(|digest| copy_key(digest)).transpose()?,
                            depth: depth.saturating_add(1),
                            parent: Some(parent),
                            root,
                        },
                    ))
                });
            if let Some(halt) = halted {
                return halt.map(Err);
            }
            let target = match discovery {
                Ok(CheckedStepDiscovery::Existing(id)) => id,
                Ok(CheckedStepDiscovery::New(id, node)) => {
                    walk.publish_node(id, node);
                    id
                }
                Err(error) if error.code == StoreErrorCode::Bound => {
                    return Ok(Err(stopped(
                        ModelCheckLimit::MaxStates,
                        widen(self.limits.limits.max_states),
                    )));
                }
                Err(error) => return Err(product_store_error(error)),
            };
            transition.commit(walk);
            walk.transitions += 1;
            if !walk.path_only {
                walk.graph.edges.push(GraphEdge {
                    source: StateGraphNodeIndex(at),
                    transition: transition_id,
                    target: StateGraphNodeIndex(target.index()),
                    permutation: (!self.symmetry.is_trivial()).then_some(permutation),
                });
                walk.graph.outgoing[at].push(edge);
            }
        }
        Ok(Ok(()))
    }

    #[implements(
        "FR-167-AC-7",
        "FR-168-AC-11",
        "FR-168-AC-12",
        "FR-168-AC-13",
        "FR-168-AC-16"
    )]
    fn label_node(
        &self,
        walk: &mut Walk,
        at: usize,
        relation: &BorrowedRelation<'_, '_>,
        context: &ObservationContext<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), Halt>, ModelCheckRefusal> {
        let mut keys = Vec::new();
        let mut predicates = Vec::new();
        for view in self.views.iter().flatten() {
            for (role, claim) in &view.predicates {
                if let Some(claim) = claim {
                    keys.push((view.item, view.instance, *role));
                    predicates.push((*claim, *role, view.over.as_ref()));
                }
            }
        }
        let readings = match relation.with_materialized_observation(context, ctx, |state, eval| {
            self.system.state_graph_predicates(state, &predicates, eval)
        }) {
            Ok(readings) => readings,
            Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
        };
        walk.graph.nodes[at].labels = keys
            .into_iter()
            .zip(readings)
            .map(|((item, instance, role), reading)| PredicateLabel {
                item,
                instance,
                role,
                reading,
            })
            .collect();
        Ok(Ok(()))
    }

    /// Charge a successor the expansion returned to the run's
    /// `analysis.retained_bytes` allowance before C2 admits it (FR-255
    /// "Retained bytes"): the fixed entry overhead and its key.
    #[implements("FR-255-AC-44")]
    fn retain_successor(
        &self,
        key_len: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Halt>, ModelCheckRefusal> {
        let bytes = retained_successor_bytes(key_len);
        Ok(
            match self.retained.charge(Setting::AnalysisRetainedBytes, bytes) {
                Ok(()) => None,
                Err(BudgetStop::Limit(limit)) => Some(stopped(
                    ModelCheckLimit::AnalysisRetainedBytes,
                    limit.configured_bound(),
                )),
                Err(BudgetStop::Cancelled(source)) => {
                    Some(Halt::Incomplete(IncompleteCause::Stopped {
                        stop: Box::new(StopRecord::interruption(source)),
                    }))
                }
                Err(BudgetStop::Kernel(stop)) => Some(kernel_halt(stop, ctx)?),
                Err(BudgetStop::NotHeld(_)) => {
                    Some(Halt::Incomplete(IncompleteCause::ResourceExhausted))
                }
            },
        )
    }

    fn depth_of(&self, walk: &Walk, at: usize) -> Result<usize, ModelCheckRefusal> {
        usize::try_from(walk.graph.nodes[at].depth).map_err(|_| fault("node-depth-fits-usize"))
    }

    /// The graph's statistics and the deadlock-freedom item's outcome.
    #[implements("FR-126-AC-26")]
    fn finish(
        &self,
        mut walk: Walk,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Explored, ModelCheckRefusal> {
        walk.graph.stats = GraphStats {
            #[cfg(feature = "test-support")]
            generated_model_initial_states: self.system.generated_initial_count(),
            nodes: widen(walk.graph.nodes.len()),
            edges: widen(walk.transitions),
            depth: walk
                .graph
                .nodes
                .iter()
                .map(|node| node.depth)
                .max()
                .unwrap_or(0),
        };
        let replay = self.fingerprint.map(|fingerprint| StateReplay {
            roots: std::mem::take(&mut walk.roots),
            symmetry: self.symmetry.clone(),
            fingerprint,
        });
        let deadlock = if self.deadlock_freedom {
            let event = walk.deadlock.take();
            Some(self.deadlock(&walk, event, replay.as_ref(), ctx)?)
        } else {
            None
        };
        Ok(Explored {
            graph: walk.graph,
            deadlock,
            reduced: walk.reduced,
            partial_order_reduced: walk.partial_order_reduced,
            fingerprint_key_inputs: walk.fingerprint_key_inputs,
            replay,
        })
    }

    #[implements("FR-126-AC-33")]
    #[implements("FR-621-AC-37")]
    fn record_fingerprint(
        &self,
        key: &[u8],
        walk: &mut Walk,
        accounting: Option<
            &mut Result<
                fsl_replay_base::outcome::accounting::ItemAccounting,
                fsl_replay_base::outcome::accounting::AccountingError,
            >,
        >,
    ) -> Option<Vec<u8>> {
        let options = self.fingerprint?;
        walk.fingerprint_key_inputs = walk.fingerprint_key_inputs.saturating_add(1);
        super::capture_accounting(accounting, |record| {
            record.set_fingerprint(
                options.bits.get(),
                &options.seed.bytes(),
                walk.fingerprint_key_inputs,
            )
        });
        Some(fingerprint(options, key))
    }

    /// The deadlock-freedom item's outcome, as FR-126 decides it.
    #[implements("FR-126-AC-26")]
    fn deadlock(
        &self,
        walk: &Walk,
        event: Option<DeadlockEvent>,
        replay: Option<&StateReplay>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
        let graph = &walk.graph;
        #[allow(
            clippy::needless_update,
            reason = "fsl-replay may be built with its test-support counts while this crate is not"
        )]
        let stats = RunStats {
            #[cfg(feature = "test-support")]
            generated_model_initial_states: graph.stats.generated_model_initial_states,
            #[cfg(feature = "test-support")]
            constructed_protocol_initial_states: 0,
            product_states: graph.stats.nodes,
            product_edges: graph.stats.edges,
            stutter_edges: 0,
            automaton_states: 0,
            depth: graph.stats.depth,
            bound_limited: 0,
            message_bound_limited: 0,
            instance_limited: 0,
            ..RunStats::default()
        };
        Ok((match event {
            Some(DeadlockEvent::Violated(kind, at)) => ModelCheckOutcome::Violated {
                counterexample: Box::new(TemporalCounterexample {
                    initial_state: graph.root[at],
                    prefix: graph.path_to_with(StateGraphNodeIndex(at), |node| {
                        if let Some(replay) = replay {
                            replay.key_at(self.system, graph, node, ctx)
                        } else {
                            Ok(graph.nodes[node.0].represented_key())
                        }
                    })?,
                    over_binding: None,
                    fairness: Vec::new(),
                    kind: *kind,
                    lasso: None,
                    blocked: Vec::new(),
                    refinement: None,
                    final_delay: None,
                    closure_stutters: Vec::new(),
                }),
                stats,
            },
            Some(DeadlockEvent::Undecided) => ModelCheckOutcome::Undecided {
                cause: UndecidedCause::UndecidedSuccessor,
                stats,
            },
            None => match &graph.end {
                RunEnd::StoppedShared { stop } => ModelCheckOutcome::StoppedShared {
                    stop: std::sync::Arc::clone(stop),
                    stats,
                },
                RunEnd::Incomplete(cause) => ModelCheckOutcome::Incomplete {
                    cause: super::copy_incomplete(cause)
                        .ok_or_else(|| fault("unshared-family-incomplete-is-not-settled"))?,
                    stats,
                },
                RunEnd::IncompleteShared { cause } => ModelCheckOutcome::Incomplete {
                    cause: super::copy_incomplete(cause.as_ref().as_ref())
                        .ok_or_else(|| fault("shared-family-incomplete-is-not-settled"))?,
                    stats,
                },
                RunEnd::Stopped(_) => {
                    return Err(fault(
                        "state-graph-stop-is-retained-before-deadlock-settlement",
                    ))
                }
                // FR-158: a boundary state settles before any bound.
                RunEnd::Completed if graph.boundary_states() > 0 => ModelCheckOutcome::Reduction {
                    cause: ReductionCause::ConstraintReached {
                        boundary_states: graph.boundary_states(),
                    },
                    stats,
                },
                RunEnd::Completed if walk.horizon_cut => ModelCheckOutcome::BoundReached {
                    depth: widen(self.horizon.unwrap_or(0)),
                    stats,
                },
                RunEnd::Completed if walk.reduced => ModelCheckOutcome::HoldsReduced {
                    reductions: super::applied_reductions(
                        walk.partial_order_reduced,
                        self.declared_symmetry,
                        self.symmetry,
                        &[],
                    ),
                    stats,
                },
                RunEnd::Completed if !self.evidence.is_checked() => {
                    ModelCheckOutcome::HoldsUnchecked { stats }
                }
                RunEnd::Completed => ModelCheckOutcome::Holds {
                    certificate:
                        fsl_replay_base::proof_result::proof_certificate::ProofCertificate::Closure(
                            deadlock_certificate(graph)?,
                        ),
                    stats,
                },
            },
        })
        .with_evidence_mode(self.evidence))
    }
}

struct PreparedTransition {
    id: usize,
    new: Option<NewTransition>,
}

struct NewTransition {
    transition: ModelTransition,
    key: Arc<[u8]>,
    new_bucket: Option<Vec<usize>>,
}

impl PreparedTransition {
    fn reserve(
        walk: &mut Walk,
        transition: ModelTransition,
        key: Arc<[u8]>,
    ) -> Result<Self, StoreError> {
        let id = walk.graph.transitions.len();
        let new_bucket = if let Some(candidates) = walk.transition_ids.get_mut(key.as_ref()) {
            if let Some(existing) = candidates
                .iter()
                .copied()
                .find(|&candidate| walk.graph.transitions[candidate] == transition)
            {
                return Ok(Self {
                    id: existing,
                    new: None,
                });
            }
            reserve_slot(candidates)?;
            None
        } else {
            walk.transition_ids.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(Arc<[u8]>, Vec<usize>)>())
            })?;
            let mut bucket = Vec::new();
            reserve_slot(&mut bucket)?;
            bucket.push(id);
            Some(bucket)
        };
        reserve_slot(&mut walk.graph.transitions)?;
        Ok(Self {
            id,
            new: Some(NewTransition {
                transition,
                key,
                new_bucket,
            }),
        })
    }

    /// Publish the staged action only after its occurrence was admitted.
    fn commit(self, walk: &mut Walk) {
        let Some(NewTransition {
            transition,
            key,
            new_bucket,
        }) = self.new
        else {
            return;
        };
        walk.graph.transitions.push(transition);
        match new_bucket {
            Some(bucket) => {
                walk.transition_ids.insert(key, bucket);
            }
            None => walk
                .transition_ids
                .get_mut(&key)
                .expect("the prepared transition bucket is retained")
                .push(self.id),
        }
    }
}

fn reserve_slot<T>(storage: &mut Vec<T>) -> Result<(), StoreError> {
    storage
        .try_reserve(1)
        .map_err(|_| StoreError::allocation(std::mem::size_of::<T>()))
}

fn copy_key(key: &[u8]) -> Result<Vec<u8>, StoreError> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(key.len())
        .map_err(|_| StoreError::allocation(key.len()))?;
    copy.extend_from_slice(key);
    Ok(copy)
}

fn retained_successor_bytes(key_len: usize) -> u64 {
    widen(key_len).saturating_add(EN1_STATE_OVERHEAD_BYTES)
}

/// The deadlock-freedom item's event at node `at`, if `at` decides it: an
/// undefined contract conjunction, then a refused one, then the node's
/// FR-124 class when it is terminal (ADR-018 DL-7, UE-6, V-6).
#[implements("FR-168-AC-16")]
fn deadlock_event(
    walk: &Walk,
    at: usize,
    state_key: StateKey,
    undefined: Option<UndefinedContract>,
    undecided: bool,
    terminal: Option<TerminalClass>,
) -> Option<DeadlockEvent> {
    if let Some(contract) = undefined {
        let locus = UndefinedLocus::Contract(contract.clause);
        return Some(walk.undefined_violation(
            at,
            state_key.clone(),
            locus,
            contract.guard_of,
            contract.cause,
        ));
    }
    if undecided {
        return Some(DeadlockEvent::Undecided);
    }
    match terminal? {
        TerminalClass::NotTerminal | TerminalClass::Intended => None,
        TerminalClass::Deadlocked => Some(DeadlockEvent::Violated(
            Box::new(CounterexampleKind::Deadlock),
            at,
        )),
        TerminalClass::Undefined { model, cause } => Some(walk.undefined_violation(
            at,
            state_key,
            UndefinedLocus::Terminal(model),
            None,
            cause,
        )),
        TerminalClass::Undecided { .. } => Some(DeadlockEvent::Undecided),
    }
}

/// FR-126's closure certificate of a deadlock-freedom proof: every explored
/// model state under the item's carried root, sorted.
fn deadlock_certificate(
    graph: &ExploredStateGraph,
) -> Result<ClosureCertificate, ModelCheckRefusal> {
    if graph.fingerprint.is_some() {
        return Ok(ClosureCertificate { states: Vec::new() });
    }
    let key = SafetyTranslation::deadlock_freedom()
        .map_err(|_| ModelCheckRefusal::Item(ItemRefusal::DeadlockContext))?
        .key(SafetyState::Carried)?;
    let mut states: Vec<ProductStateRef> = graph
        .nodes
        .iter()
        .map(|node| ProductStateRef {
            model_state: node.represented_key(),
            automaton_state: key.clone(),
        })
        .collect();
    states.sort();
    states.dedup();
    Ok(ClosureCertificate { states })
}

impl ExploredStateGraph {
    /// The canonical breadth-first path's steps to `node`.
    #[implements(
        "FR-167-AC-3",
        "FR-168-AC-1",
        "FR-168-AC-2",
        "FR-168-AC-5",
        "FR-168-AC-11",
        "FR-168-AC-12",
        "FR-168-AC-13"
    )]
    pub(super) fn path_to_with(
        &self,
        node: StateGraphNodeIndex,
        mut key_at: impl FnMut(StateGraphNodeIndex) -> Result<StateKey, ModelCheckRefusal>,
    ) -> Result<Vec<ModelStep>, ModelCheckRefusal> {
        let mut steps = Vec::new();
        let mut cursor = node.0;
        while let Some(parent) = self.parent.get(cursor).and_then(Option::as_ref) {
            let (source, transition) = match parent {
                ParentLink::Edge(edge) => {
                    let Some(edge) = self.edges.get(*edge) else {
                        break;
                    };
                    (
                        edge.source,
                        self.transition(edge)
                            .expect("retained edge has an interned transition")
                            .clone(),
                    )
                }
                ParentLink::Path { source, transition } => {
                    (*source, self.transitions[*transition].clone())
                }
            };
            steps.push(ModelStep {
                transition,
                post_state: key_at(StateGraphNodeIndex(cursor))?,
                delay: None,
            });
            cursor = source.0;
        }
        steps.reverse();
        Ok(steps)
    }

    /// The boundary states of the selected state constraint the run stored
    /// (FR-158).
    pub(super) fn boundary_states(&self) -> u64 {
        widen(
            self.open
                .values()
                .filter(|cause| **cause == OpenCause::ConstraintBoundary)
                .count(),
        )
    }

    /// The initial-state index of `node`'s breadth-first tree root.
    pub(super) fn root_of(&self, node: StateGraphNodeIndex) -> usize {
        self.root.get(node.0).copied().unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::retained_successor_bytes;
    use crate::model_check::check::EN1_STATE_OVERHEAD_BYTES;

    #[test]
    #[trace("FR-255-AC-44")]
    fn retained_successor_charge_counts_shared_key_bytes_once() {
        let key_len = 1024;
        assert_eq!(
            retained_successor_bytes(key_len),
            EN1_STATE_OVERHEAD_BYTES + key_len as u64
        );
    }
}
