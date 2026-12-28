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
use std::collections::BTreeMap;

use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{SafetyState, SafetyTranslation};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    guard_stop, GuardSite, GuardStop, ModelSimState, ModelSystem, TerminalClass, UndefinedContract,
};
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError, ModelStateProvenance};
use fsl_eval::simulation::{
    ConstraintValue, ExpansionFailure, InitialStateRefusal, StateKey, SubjectSystem, SymmetryGroup,
    TransitionSystem,
};
use fsl_eval::simulation::{NativeExpansionCandidate, NativeExpansionParent};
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
use crate::model_check::check::{key_refusal, stopped_refusal, widen, EN1_STATE_OVERHEAD_BYTES};
use crate::model_check::graph::{admit_candidate, drive_fifo, CandidateAdmission};
use crate::model_check::initial::{admit_initial, Refused};
use crate::model_check::refusal::fault;
use crate::model_check::refusal::ModelCheckRefusal;
use crate::model_check::FingerprintOptions;
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::Setting;
use fsl_replay_base::model_check::fingerprint::fingerprint;
use fsl_replay_base::model_check::spill::{Frontier, Scratch, SeenSet, SpillStorageError};

/// Lookup-only access to the seen set for the POR C3 freshness preflight.
/// This interface deliberately has no insertion operation.
trait PorFreshnessLookup {
    fn is_fresh(&mut self, identity: &[u8]) -> Result<bool, SpillStorageError>;
}

impl PorFreshnessLookup for SeenSet {
    fn is_fresh(&mut self, identity: &[u8]) -> Result<bool, SpillStorageError> {
        Ok(self.get(identity)?.is_none())
    }
}

/// Read every successor's current freshness before ample-set selection.
/// This C3 preflight cannot admit or store candidates.
fn por_c3_freshness_preflight<'a>(
    known: &mut impl PorFreshnessLookup,
    successors: impl IntoIterator<Item = (&'a ModelTransition, &'a [u8])>,
) -> Result<BTreeMap<ModelTransition, bool>, ModelCheckRefusal> {
    let mut freshness = BTreeMap::new();
    for (transition, identity) in successors {
        let fresh = known
            .is_fresh(identity)
            .map_err(ModelCheckRefusal::SpillStorage)?;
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
    nodes: Vec<(usize, ModelSimState)>,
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
                Ok((key, state))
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
    pub(super) limits: &'r ModelCheckLimits,
    pub(super) horizon: Option<usize>,
    pub(super) budgets: Budgets,
    pub(super) workers: usize,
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
    transition_ids: BTreeMap<Vec<u8>, Vec<usize>>,
    queue: Frontier,
    scratch: Option<Scratch>,
    deadlock: Option<DeadlockEvent>,
    horizon_cut: bool,
    reduced: bool,
    partial_order_reduced: bool,
}

enum RetainedModelState {
    Packed(fsl_eval::simulation::PackedPayload),
    NativePacked {
        bytes: Vec<u8>,
        provenance: ModelStateProvenance,
    },
    Original(Box<ModelSimState>),
}

impl RetainedModelState {
    #[implements("FR-101-AC-21")]
    fn retain(
        system: &ModelSystem<'_>,
        state: ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        Ok(match TransitionSystem::packed_state(system, &state, ctx)? {
            Some(packed) => Self::Packed(packed),
            None => Self::Original(Box::new(state)),
        })
    }

    #[implements("FR-101-AC-21")]
    fn restore(
        self,
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelSimState, ExpansionFailure> {
        match self {
            Self::Packed(payload) => TransitionSystem::restore_packed_state(system, &payload, ctx)
                .unwrap_or_else(|| {
                    Err(ExpansionFailure::fault(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    )))
                }),
            Self::NativePacked { bytes, provenance } => {
                system.restore_native_packed_state(bytes, provenance, ctx)
            }
            Self::Original(state) => Ok(*state),
        }
    }
}

struct NativePackedSuccessor {
    ordinal: u64,
    transition_order: std::sync::Arc<[u8]>,
    key: StateKey,
    identity: Vec<u8>,
    transition: ModelTransition,
    post_state: Vec<u8>,
}

fn without_effect(provenance: &ModelStateProvenance) -> ModelStateProvenance {
    match provenance {
        ModelStateProvenance::Anchored { anchor, .. } => ModelStateProvenance::Anchored {
            anchor: anchor.clone(),
            effect: None,
        },
        ModelStateProvenance::RestoredFromKey { .. } => {
            ModelStateProvenance::RestoredFromKey { effect: None }
        }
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

    fn insert(
        &mut self,
        state: RetainedModelState,
        key: fsl_eval::simulation::StateKey,
        identity: Option<Vec<u8>>,
        depth: usize,
        parent: Option<ParentLink>,
        root: usize,
    ) -> Result<usize, SpillStorageError> {
        let node = self.graph.nodes.len();
        self.graph.nodes.push(GraphNode {
            key: identity.is_none().then_some(key),
            identity: identity.clone(),
            depth: widen(depth),
            labels: Vec::new(),
        });
        self.graph.outgoing.push(Vec::new());
        self.graph.parent.push(parent);
        self.graph.root.push(root);
        self.states.push(Some(state));
        self.queue.push_back(node, &mut self.scratch)?;
        Ok(node)
    }
}

impl Exploration<'_, '_, '_> {
    /// Explore the subject.
    #[implements("FR-167-AC-8", "FR-126-AC-33", "FR-126-AC-34")]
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
        let mut walk = Walk {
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
            transition_ids: BTreeMap::new(),
            queue: Frontier::new(self.spill_memory_ceiling_bytes),
            scratch: None,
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
        walk.graph.fingerprint = self.fingerprint;
        let Initial {
            nodes,
            mut declarations,
            ..
        } = initial;
        let mut known = SeenSet::new();
        let result = (|| -> Result<(), ModelCheckRefusal> {
            for (index, state) in nodes {
                let key = self
                    .system
                    .canonical_state_key(&state, ctx)
                    .map_err(key_refusal)?;
                let digest = self
                    .fingerprint
                    .map(|options| fingerprint(options, key.as_bytes()));
                let identity = digest.as_deref().unwrap_or_else(|| key.as_bytes());
                let node = if let Some(existing) = known
                    .get(identity)
                    .map_err(ModelCheckRefusal::SpillStorage)?
                {
                    existing
                } else {
                    if self.fingerprint.is_some() {
                        walk.roots.push(state.clone());
                    }
                    let retained = match RetainedModelState::retain(self.system, state, ctx) {
                        Ok(retained) => retained,
                        // Packing a root stopped: the run stops before any
                        // node is expanded.
                        Err(stop) => {
                            let halt = expansion_stop(stop, self.budgets, ctx)?;
                            super::capture_stop(accounting.as_deref_mut(), &halt);
                            walk.halt_queued();
                            walk.graph.end = halt.into_end(ctx)?;
                            return Ok(());
                        }
                    };
                    let node = walk
                        .insert(retained, key.clone(), digest.clone(), 0, None, index)
                        .map_err(ModelCheckRefusal::SpillStorage)?;
                    known
                        .insert(
                            identity,
                            node,
                            self.spill_memory_ceiling_bytes,
                            &mut walk.scratch,
                        )
                        .map_err(ModelCheckRefusal::SpillStorage)?;
                    node
                };
                let mut current = index;
                loop {
                    let next = declarations[current].index();
                    declarations[current] = StateGraphNodeIndex(node);
                    if next == index {
                        break;
                    }
                    current = next;
                }
            }
            walk.graph.initial = declarations;
            drive_fifo(|| -> Result<bool, ModelCheckRefusal> {
                let Some(at) = walk
                    .queue
                    .pop_front()
                    .map_err(ModelCheckRefusal::SpillStorage)?
                else {
                    return Ok(false);
                };
                match self.visit(&mut walk, at, &mut known, accounting.as_deref_mut(), ctx)? {
                    Ok(()) => Ok(true),
                    Err(halt) => {
                        super::capture_stop(accounting.as_deref_mut(), &halt);
                        walk.halt(at);
                        walk.graph.end = halt.into_end(ctx)?;
                        Ok(false)
                    }
                }
            })?;
            Ok(())
        })();
        let cleanup = known
            .close()
            .and(walk.queue.close())
            .and(walk.scratch.as_mut().map_or(Ok(()), Scratch::remove));
        if !matches!(result, Err(ModelCheckRefusal::SpillStorage(_))) {
            cleanup.map_err(ModelCheckRefusal::SpillStorage)?;
        }
        result?;
        self.finish(walk, ctx)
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
        at: usize,
        known: &mut SeenSet,
        mut accounting: Option<
            &mut Result<
                fsl_replay_base::outcome::accounting::ItemAccounting,
                fsl_replay_base::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), Halt>, ModelCheckRefusal> {
        if let Some(halt) = cancelled(ctx) {
            return Ok(Err(halt));
        }
        let state = walk.states[at]
            .take()
            .ok_or_else(|| fault("a-state-is-expanded-at-most-once"))?;
        let state = match state.restore(self.system, ctx) {
            Ok(state) => state,
            Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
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
        if let Err(halt) = self.label_node(walk, at, &state, ctx)? {
            return Ok(Err(halt));
        }
        if let Some(name) = self.constraint {
            match self.system.constraint_value(&state, name, ctx) {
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
        if self.symmetry.is_trivial() && self.por.is_none() && !state.has_origin_custody() {
            if let Some(result) = self.visit_native_packed_parent(
                walk,
                at,
                known,
                accounting.as_deref_mut(),
                &state,
                &state_key,
                ctx,
            )? {
                return Ok(result);
            }
        }
        let expansion = match self.system.successors(&state, ctx) {
            Ok(expansion) => expansion,
            Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
        };
        let (undefined, undecided) = match guard_stop(&expansion.findings) {
            Some(GuardStop::Undefined(GuardSite::Contract(contract))) => (Some(contract), false),
            Some(GuardStop::Undefined(GuardSite::Protocol { .. })) => {
                // A model expansion records no protocol finding.
                return Err(fault("a-model-expansion-has-no-protocol-finding"));
            }
            Some(GuardStop::Refused) => (None, true),
            None => (None, false),
        };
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
        let terminal = if expansion.successors.is_empty() && undefined.is_none() && !undecided {
            match self.system.terminal_class(&state, false, ctx) {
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
            if !expansion.successors.is_empty() {
                walk.horizon_cut = true;
                walk.graph
                    .open
                    .entry(StateGraphNodeIndex(at))
                    .or_insert(OpenCause::MaxDepth);
            }
            return Ok(Ok(()));
        }
        let staged = self.stage_successor_keys(&expansion.successors, ctx);
        #[cfg(feature = "test-support")]
        if let Some(batches) = &staged {
            walk.graph.stats.successor_key_workers =
                walk.graph.stats.successor_key_workers.max(batches.len());
        }
        let mut staged = staged.into_iter().flatten().flatten();
        // Consume identities in the original expansion order. A rejected
        // stage leaves the caller to report the first original refusal.
        let mut successors = Vec::with_capacity(expansion.successors.len());
        for (transition, state) in expansion.successors {
            let order = self.system.shared_transition_key(&transition)?;
            let (state, permutation) = if self.symmetry.is_trivial() {
                (state, fsl_eval::simulation::Permutation::identity())
            } else {
                match self
                    .system
                    .canonicalise(&state, self.symmetry, ctx.bounds(), ctx.builder())
                {
                    Ok(canonical) => canonical,
                    Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
                }
            };
            let key = match staged.next() {
                Some(key) => key,
                None => self
                    .system
                    .canonical_state_key(&state, ctx)
                    .map_err(key_refusal)?,
            };
            let identity = self.record_identity(key.as_bytes(), walk, accounting.as_deref_mut());
            successors.push((order, key, identity, transition, state, permutation));
        }
        successors.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        let root = walk.graph.root[at];
        let selected = if let Some(por) = self.por {
            let mut enabled: Vec<_> = successors
                .iter()
                .map(|(_, _, _, transition, _, _)| (*transition).clone())
                .collect();
            enabled.sort();
            let freshness = por_c3_freshness_preflight(
                known,
                successors
                    .iter()
                    .map(|(_, _, identity, transition, _, _)| (transition, identity.as_slice())),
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
        for (order, key, identity, transition, state, permutation) in successors {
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
            let edge = walk.transitions;
            let admission = admit_candidate(
                known,
                &identity,
                walk.graph.nodes.len(),
                self.limits.limits.max_states,
                false,
                || state,
            )
            .map_err(ModelCheckRefusal::SpillStorage)?;
            let existing_target = match &admission {
                CandidateAdmission::Existing(node) => Some(*node),
                CandidateAdmission::New(_)
                | CandidateAdmission::ExistingAndNew(_, _)
                | CandidateAdmission::OverLimit => None,
            };
            // Path-only deadlock runs need a transition only for a state's
            // first-discovery parent link. Do not retain distinct identities
            // for back, self, or other non-tree edges.
            let transition_id = if !walk.path_only || existing_target.is_none() {
                Some(intern_transition(&mut *walk, &transition, &order))
            } else {
                None
            };
            let target = match admission {
                CandidateAdmission::Existing(node) => node,
                CandidateAdmission::OverLimit => {
                    return Ok(Err(stopped(
                        ModelCheckLimit::MaxStates,
                        widen(self.limits.limits.max_states),
                    )));
                }
                CandidateAdmission::New(state) => {
                    if let Some(halt) = self.retain_successor(key.as_bytes().len(), 0, ctx)? {
                        return Ok(Err(halt));
                    }
                    let retained = match RetainedModelState::retain(self.system, state, ctx) {
                        Ok(retained) => retained,
                        Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
                    };
                    let parent = if walk.path_only {
                        ParentLink::Path {
                            source: StateGraphNodeIndex(at),
                            transition: transition_id.expect("new path node has a transition"),
                        }
                    } else {
                        ParentLink::Edge(edge)
                    };
                    let node = walk
                        .insert(
                            retained,
                            key.clone(),
                            self.fingerprint.map(|_| identity.clone()),
                            depth.saturating_add(1),
                            Some(parent),
                            root,
                        )
                        .map_err(ModelCheckRefusal::SpillStorage)?;
                    known
                        .insert(
                            &identity,
                            node,
                            self.spill_memory_ceiling_bytes,
                            &mut walk.scratch,
                        )
                        .map_err(ModelCheckRefusal::SpillStorage)?;
                    node
                }
                CandidateAdmission::ExistingAndNew(_, _) => {
                    return Err(fault("state-graph-does-not-retain-existing-candidates"));
                }
            };
            walk.transitions += 1;
            if !walk.path_only {
                walk.graph.edges.push(GraphEdge {
                    source: StateGraphNodeIndex(at),
                    transition: transition_id.expect("retained edge has a transition"),
                    target: StateGraphNodeIndex(target),
                    permutation: (!self.symmetry.is_trivial()).then_some(permutation),
                });
                walk.graph.outgoing[at].push(edge);
            }
        }
        Ok(Ok(()))
    }

    /// Consume one provider-owned packed parent stream without constructing a
    /// `ModelSimState` for every candidate. The finite request candidate bound
    /// bounds this parent's temporary rows; only new graph nodes are retained.
    #[implements("FR-101-AC-21", "FR-1070-AC-1")]
    fn visit_native_packed_parent(
        &self,
        walk: &mut Walk,
        at: usize,
        known: &mut SeenSet,
        mut accounting: Option<
            &mut Result<
                fsl_replay_base::outcome::accounting::ItemAccounting,
                fsl_replay_base::outcome::accounting::AccountingError,
            >,
        >,
        state: &ModelSimState,
        state_key: &StateKey,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Result<(), Halt>>, ModelCheckRefusal> {
        let mut rows = Vec::new();
        let mut identity_error = None;
        let mut transition_error = None;
        let mut visitor = |candidate: NativeExpansionCandidate<'_>, ctx: &mut EvalContext<'_>| {
            let operation = candidate
                .model
                .operations
                .get(candidate.operation as usize)
                .ok_or_else(|| {
                    ExpansionFailure::fault(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    ))
                })?;
            let (transition, _) = self.system.native_transition_for_candidate(
                operation,
                &candidate.model.layout,
                candidate.receiver,
                candidate.argument_ranks,
                ctx,
            )?;
            let transition_order = match self.system.shared_transition_key(&transition) {
                Ok(order) => order,
                Err(error) => {
                    transition_error = Some(error);
                    return Err(ExpansionFailure::fault(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    )));
                }
            };
            let key = match self.system.native_packed_order_key(
                &candidate.post_state,
                self.system.identity_limits(),
                ctx,
            ) {
                Ok(key) => key,
                Err(error) => {
                    identity_error = Some(error);
                    return Err(ExpansionFailure::fault(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    )));
                }
            };
            rows.try_reserve(1).map_err(|_| {
                ExpansionFailure::allocation(std::mem::size_of::<NativePackedSuccessor>())
            })?;
            let identity = self.record_identity(key.as_bytes(), walk, accounting.as_deref_mut());
            rows.push(NativePackedSuccessor {
                ordinal: candidate.ordinal.0,
                transition_order,
                key,
                identity,
                transition,
                post_state: candidate.post_state,
            });
            Ok(())
        };
        let Some(expanded) =
            self.system
                .native_expand_live(NativeExpansionParent::State(state), ctx, &mut visitor)
        else {
            return Ok(None);
        };
        if let Some(error) = transition_error {
            return Err(ModelCheckRefusal::Encoding(error));
        }
        if let Some(error) = identity_error {
            return match error {
                ModelKeyExpansionError::Key(ModelKeyError::Encoding(error)) => {
                    Err(ModelCheckRefusal::Encoding(error))
                }
                ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => {
                    expansion_stop(ExpansionFailure::Stopped(stop), self.budgets, ctx)
                        .map(|halt| Some(Err(halt)))
                }
                ModelKeyExpansionError::Expansion(stop) => {
                    expansion_stop(stop, self.budgets, ctx).map(|halt| Some(Err(halt)))
                }
                ModelKeyExpansionError::Key(other) => {
                    Err(ModelCheckRefusal::KeyConstruction(other))
                }
            };
        }
        if let Err(stop) = expanded {
            return expansion_stop(stop.failure, self.budgets, ctx).map(|halt| Some(Err(halt)));
        }
        rows.sort_unstable_by(|left, right| {
            left.transition_order
                .cmp(&right.transition_order)
                .then_with(|| left.key.as_bytes().cmp(right.key.as_bytes()))
                .then_with(|| left.ordinal.cmp(&right.ordinal))
        });

        let pending = self.deadlock_freedom && walk.deadlock.is_none();
        if rows.is_empty() {
            let terminal = match self.system.terminal_class(state, false, ctx) {
                Ok(class) => Some(class),
                Err(stop) => {
                    return expansion_stop(stop, self.budgets, ctx).map(|halt| Some(Err(halt)))
                }
            };
            match &terminal {
                Some(TerminalClass::Undecided { .. }) => {
                    walk.graph
                        .open
                        .insert(StateGraphNodeIndex(at), OpenCause::UndecidedSuccessor);
                }
                Some(TerminalClass::Undefined { model, cause }) => {
                    walk.subject_undefined(
                        at,
                        state_key.clone(),
                        self.system.terminal_locus(model),
                        None,
                        cause.clone(),
                    );
                }
                _ => {}
            }
            if pending {
                walk.deadlock = deadlock_event(walk, at, state_key.clone(), None, false, terminal);
            }
            return Ok(Some(Ok(())));
        }

        let depth = self.depth_of(walk, at)?;
        if self.horizon.is_some_and(|horizon| depth >= horizon) {
            walk.horizon_cut = true;
            walk.graph
                .open
                .entry(StateGraphNodeIndex(at))
                .or_insert(OpenCause::MaxDepth);
            return Ok(Some(Ok(())));
        }
        let root = walk.graph.root[at];
        let provenance = without_effect(state.provenance());
        for successor in rows {
            if walk.transitions >= self.limits.limits.max_transitions {
                return Ok(Some(Err(stopped(
                    ModelCheckLimit::MaxTransitions,
                    widen(self.limits.limits.max_transitions),
                ))));
            }
            let edge = walk.transitions;
            let admission = admit_candidate(
                known,
                &successor.identity,
                walk.graph.nodes.len(),
                self.limits.limits.max_states,
                false,
                || successor.key.clone(),
            )
            .map_err(ModelCheckRefusal::SpillStorage)?;
            let existing_target = match &admission {
                CandidateAdmission::Existing(node) => Some(*node),
                CandidateAdmission::New(_)
                | CandidateAdmission::ExistingAndNew(_, _)
                | CandidateAdmission::OverLimit => None,
            };
            let transition_id = if !walk.path_only || existing_target.is_none() {
                Some(intern_transition(
                    walk,
                    &successor.transition,
                    &successor.transition_order,
                ))
            } else {
                None
            };
            let target = match admission {
                CandidateAdmission::Existing(node) => node,
                CandidateAdmission::OverLimit => {
                    return Ok(Some(Err(stopped(
                        ModelCheckLimit::MaxStates,
                        widen(self.limits.limits.max_states),
                    ))));
                }
                CandidateAdmission::New(key) => {
                    if let Some(halt) = self.retain_successor(
                        key.as_bytes().len(),
                        successor.post_state.len(),
                        ctx,
                    )? {
                        return Ok(Some(Err(halt)));
                    }
                    let retained = RetainedModelState::NativePacked {
                        bytes: successor.post_state,
                        provenance: provenance.clone(),
                    };
                    let parent = if walk.path_only {
                        ParentLink::Path {
                            source: StateGraphNodeIndex(at),
                            transition: transition_id.expect("new path node has a transition"),
                        }
                    } else {
                        ParentLink::Edge(edge)
                    };
                    let node = walk
                        .insert(
                            retained,
                            key.clone(),
                            self.fingerprint.map(|_| successor.identity.clone()),
                            depth.saturating_add(1),
                            Some(parent),
                            root,
                        )
                        .map_err(ModelCheckRefusal::SpillStorage)?;
                    known
                        .insert(
                            &successor.identity,
                            node,
                            self.spill_memory_ceiling_bytes,
                            &mut walk.scratch,
                        )
                        .map_err(ModelCheckRefusal::SpillStorage)?;
                    node
                }
                CandidateAdmission::ExistingAndNew(_, _) => {
                    return Err(fault("state-graph-does-not-retain-existing-candidates"));
                }
            };
            walk.transitions += 1;
            if !walk.path_only {
                walk.graph.edges.push(GraphEdge {
                    source: StateGraphNodeIndex(at),
                    transition: transition_id.expect("retained edge has a transition"),
                    target: StateGraphNodeIndex(target),
                    permutation: None,
                });
                walk.graph.outgoing[at].push(edge);
            }
        }
        Ok(Some(Ok(())))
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
        state: &ModelSimState,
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
        let readings = match self.system.state_graph_predicates(state, &predicates, ctx) {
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
    /// `analysis.retained_bytes` allowance before the graph stores it (FR-255
    /// "Retained bytes"): the fixed entry overhead, its key, and any additional
    /// retained payload. The node and index share the key's immutable bytes.
    #[implements("FR-255-AC-44")]
    fn retain_successor(
        &self,
        key_len: usize,
        payload_len: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Halt>, ModelCheckRefusal> {
        let bytes = retained_successor_bytes(key_len, payload_len);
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

    /// The finite-state encoder has no dispatch effects. Give each worker a
    /// disjoint part of the caller's free scratch, withholding all results if
    /// any part cannot encode its assigned rows under that smaller budget.
    /// Symmetry, fingerprint attribution and spill keep their serial route.
    #[implements("FR-167-AC-8")]
    fn stage_successor_keys(
        &self,
        successors: &[(ModelTransition, ModelSimState)],
        ctx: &EvalContext<'_>,
    ) -> Option<Vec<Vec<StateKey>>> {
        let available = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        let workers = self.workers.min(available).min(successors.len());
        if workers < 2
            || !self.symmetry.is_trivial()
            || self.fingerprint.is_some()
            || self.spill_memory_ceiling_bytes.is_some()
        {
            return None;
        }
        let builder = ctx.builder();
        let per_worker = builder.bound().saturating_sub(builder.live()) / workers as u64;
        let _reserved = builder.reserve(per_worker * workers as u64).ok()?;
        let bounds = ctx.bounds();
        let system = self.system;
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            let mut remaining = successors;
            for worker in 0..workers {
                let len =
                    successors.len() / workers + usize::from(worker < successors.len() % workers);
                let (batch, rest) = remaining.split_at(len);
                remaining = rest;
                handles.push(scope.spawn(move || {
                    let scratch = filament_exact::StorageBudget::new(
                        filament_exact::StorageClass::Builder,
                        per_worker,
                    );
                    batch
                        .iter()
                        .map(|(_, state)| system.stage_state_key(state, bounds, &scratch).ok())
                        .collect::<Option<Vec<_>>>()
                }));
            }
            let keys = handles
                .into_iter()
                .map(|handle| handle.join().expect("state key worker"))
                .collect::<Option<Vec<_>>>()?;
            bounds.poll().ok()?;
            Some(keys)
        })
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
            #[cfg(feature = "test-support")]
            successor_key_workers: walk.graph.stats.successor_key_workers,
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
    fn identity(&self, key: &[u8]) -> Vec<u8> {
        self.fingerprint
            .map_or_else(|| key.to_vec(), |options| fingerprint(options, key))
    }

    #[implements("FR-126-AC-33")]
    #[implements("FR-621-AC-37")]
    fn record_identity(
        &self,
        key: &[u8],
        walk: &mut Walk,
        accounting: Option<
            &mut Result<
                fsl_replay_base::outcome::accounting::ItemAccounting,
                fsl_replay_base::outcome::accounting::AccountingError,
            >,
        >,
    ) -> Vec<u8> {
        if let Some(options) = self.fingerprint {
            walk.fingerprint_key_inputs = walk.fingerprint_key_inputs.saturating_add(1);
            super::capture_accounting(accounting, |record| {
                record.set_fingerprint(
                    options.bits.get(),
                    &options.seed.bytes(),
                    walk.fingerprint_key_inputs,
                )
            });
        }
        self.identity(key)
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
        Ok(match event {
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
                RunEnd::Completed => ModelCheckOutcome::Holds {
                    certificate:
                        fsl_replay_base::proof_result::proof_certificate::ProofCertificate::Closure(
                            deadlock_certificate(graph)?,
                        ),
                    stats,
                },
            },
        })
    }
}

fn intern_transition(walk: &mut Walk, transition: &ModelTransition, key: &[u8]) -> usize {
    if let Some(candidates) = walk.transition_ids.get(key) {
        if let Some(id) = candidates
            .iter()
            .copied()
            .find(|id| walk.graph.transitions[*id] == *transition)
        {
            return id;
        }
    }
    let id = walk.graph.transitions.len();
    walk.graph.transitions.push(transition.clone());
    walk.transition_ids
        .entry(key.to_vec())
        .or_default()
        .push(id);
    id
}

fn retained_successor_bytes(key_len: usize, payload_len: usize) -> u64 {
    widen(key_len)
        .saturating_add(widen(payload_len))
        .saturating_add(EN1_STATE_OVERHEAD_BYTES)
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
            retained_successor_bytes(key_len, 0),
            EN1_STATE_OVERHEAD_BYTES + key_len as u64
        );
    }

    #[test]
    #[trace("FR-255-AC-44")]
    fn retained_successor_charge_includes_native_packed_payload_bytes() {
        let key_len = 1024;
        let payload_len = 256;
        assert_eq!(
            retained_successor_bytes(key_len, payload_len),
            EN1_STATE_OVERHEAD_BYTES + key_len as u64 + payload_len as u64
        );
    }
}
