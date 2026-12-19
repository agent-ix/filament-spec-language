// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-166, FR-167 and FR-168 (ADR-022 GE-1, GE-2): [`check_state_graph`]
//! decides a subject's state-graph items and its deadlock-freedom item.
//!
//! A run has three phases:
//!
//! 1. **Phase 0** ([`sample`], FR-166): for each `possible` item instance and
//!    each initial state, seeded FR-101 walks look for a witness before any
//!    exploration. A walk only finds a witness sooner; it settles nothing.
//! 2. **Phase 1** ([`explore`], FR-167): one canonical breadth-first
//!    exploration of the subject's `ModelSystem`, with no property
//!    automaton, retains every edge when an item needs graph analysis. A
//!    deadlock-only run retains the discovery-tree transitions as parent
//!    links and counts, but does not store adjacency edges. The exploration
//!    labels each node with each predicate and marks every node it did not
//!    fully expand open, with the reason.
//! 3. **Decision** ([`decide`], FR-168): one linear pass over the explored
//!    graph per item instance, returning evidence only where open nodes
//!    cannot change it.
//!
//! A `Witnessed` or `Holds` outcome carries the run's FR-169 certificate,
//! which `fsl-replay-certificate-check`'s `check_state_graph` checks. The settlement of the
//! outcomes (FR-169) and the replay of the evidence (FR-170) are not part of
//! this module.

mod decide;
mod explore;
mod sample;

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::CheckedStatePredicate;
use filament_checked::model::state_graph::{StateGraphForm, StateGraphFormView};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::state_graph::PredicateRole;
use filament_exact::{Cancel, ObjectReference, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::selection::DefinitionRef;
use fsl_engine_kernel::execution_plan::{
    ExecutionBackendChoice, ExecutionPlan, ExecutionPlanRequest, ExplorationMode,
    ModelEvaluationRequirement, PlanExecutionContext, PlanSelectionFailure, PlanSelectionRefusal,
    PlannedRunOutcome, WorkerCohort, WorkerPlanRefusal, WorkerPlanStop, WorkerRunFailure,
};
use fsl_eval::execution::EntrySelection;
use fsl_eval::execution::{PrepareFailure, PrepareLimits, SuppliedBackends};
use fsl_eval::execution::SessionLimits;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    check_model_bounds, BoundModelSystem, ModelSystem, NoClaimInstances,
    PredicateReading,
};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop, Permutation, StateKey, SymmetryGroup};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::limits::DEFAULT_WITNESS_SEED;
use fsl_replay_base::model_check::outcome::ModelCheckOutcome;
use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
use fsl_replay_base::model_check::state_graph::{
    OpenCause, StateGraphInstanceOutcome, StateGraphOutcome,
};
use fsl_replay_base::outcome::accounting::{AccountingError, AccountingMethod, ItemAccounting};
use fsl_replay_base::proof_result::state_graph_record::{GraphUndefined, RunEnd};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};
use fsl_route::reductions::Reductions;
use fsl_semantics::model::footprint::SymbolicLocation;

use super::check::BOUND_POSITIONS;
use crate::model_check::refusal::fault;
use crate::model_check::refusal::ModelCheckRefusal;
use fsl_engine_kernel::engine_kernel::subject::published_item_budget;
use fsl_foundation::budget::{Budget, OutputAdmission};
use super::worker_expansion::ModelExpansionWorkers;
use std::num::NonZeroUsize;
use std::sync::Mutex;

#[implements("FR-621-AC-37")]
pub(super) fn capture_accounting(
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    apply: impl FnOnce(&mut ItemAccounting) -> Result<(), AccountingError>,
) {
    if let Some(accounting) = accounting {
        fsl_engine_kernel::analyze::accounting::update(accounting, apply);
    }
}

#[implements("FR-621-AC-37")]
fn capture_stop(accounting: Option<&mut Result<ItemAccounting, AccountingError>>, halt: &Halt) {
    capture_accounting(accounting, |record| {
        fsl_engine_kernel::analyze::accounting::reached(record, halt.limit)
    });
}

#[implements("FR-126-AC-35", "FR-621-AC-37")]
fn capture_initial_limits(
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    budgets: Budgets,
    ceiling: Option<u64>,
    fingerprint: Option<super::FingerprintOptions>,
) {
    capture_accounting(accounting, |record| {
        if let Some(bytes) = ceiling {
            record.set_spill_memory_ceiling(bytes)?;
            if let Some(options) = fingerprint {
                record.set_fingerprint(options.bits.get(), &options.seed.bytes(), 0)?;
            }
        }
        record.set_limit(
            ModelCheckLimit::MaxCandidates.as_str(),
            budgets.max_candidates,
        )
    });
}

/// One state-graph item of a request: a checked claim. Its instances are
/// derived from the subject's universes (FR-125 Instancing): one per key of
/// each population that admits its `over` type, in canonical order; a claim
/// with no `over` parameter has the one instance with no binding.
pub struct StateGraphItem<'a> {
    /// The checked claim.
    pub claim: &'a CheckedStateGraphClaim,
    /// An optional `over` binding to decide for this request item. When
    /// absent, FR-125 instancing supplies every compatible key in canonical
    /// order. When present, the request runs just that binding while keeping
    /// the subject's full state space.
    pub binding: Option<ModelInstance>,
}

impl<'a> StateGraphItem<'a> {
    /// Decide every instance of `claim` selected by the subject's universes.
    pub fn new(claim: &'a CheckedStateGraphClaim) -> Self {
        Self {
            claim,
            binding: None,
        }
    }

    /// Decide only `binding` of an `over` claim, retaining the full subject
    /// and its transitions for state-graph exploration.
    pub fn for_binding(claim: &'a CheckedStateGraphClaim, binding: ModelInstance) -> Self {
        Self {
            claim,
            binding: Some(binding),
        }
    }
}

/// One EN-1 run over a model subject's state-graph items (FR-166, FR-167).
pub struct StateGraphRequest<'a> {
    /// The model subject.
    pub subject: ModelSubject<'a>,
    /// Explicit clock configuration for every configured temporal clause in
    /// the checked package, keyed by exact source and declaration locus.
    pub temporal_clock_selections: Vec<fsl_package_base::TemporalClockSelection>,
    /// The subject's state-graph items.
    pub items: Vec<StateGraphItem<'a>>,
    /// State-space reductions selected by the request (FR-159, ADR-022 GR-1).
    pub reductions: Reductions,
    /// Whether the run also decides the subject's derived deadlock-freedom
    /// item (FR-124).
    pub deadlock_freedom: bool,
    /// The search horizon; `None` sets none. A method parameter, never a
    /// limit.
    pub max_depth: Option<usize>,
    /// The run's caller-raisable budgets.
    pub limits: ModelCheckLimits,
    /// The resolved per-call session limits supplied with this request.
    pub session_limits: SessionLimits,
    /// The maximum number of workers used for one breadth-first level.
    /// `1` expands on the calling thread. Zero is refused.
    pub workers: usize,
    /// Opt-in inexact identity for every subject search (FR-126-AC-33).
    pub fingerprint: Option<super::FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// Phase 0's seed; `None` runs under [`DEFAULT_WITNESS_SEED`].
    pub seed: Option<u64>,
    /// The item's `analysis.retained_bytes` allowance (FR-255 "Retained
    /// bytes"); `None` runs on the published default.
    pub retained: Option<&'a Budget>,
}

/// Derive exactly the model roots used by the state-graph request: all
/// subject transition/invariant clauses and the selected predicates.
#[implements("FR-166-AC-7", "FR-167-AC-7")]
pub fn state_graph_evaluation_requirement<'a>(
    request: &StateGraphRequest<'a>,
) -> Result<ModelEvaluationRequirement<'a>, InternalFault> {
    let mut entries = Vec::new();
    for item in &request.items {
        let (from, target) = item.claim.form().node_predicates();
        for predicate in from.into_iter().chain(std::iter::once(target)) {
            let entry = if let Some(package) = predicate.package() {
                EntrySelection::expression(Some(package.node().clone()))
            } else if predicate.predicate_body().is_some() {
                EntrySelection::expression(None)
            } else {
                continue;
            };
            if !entries.contains(&entry) {
                entries.push(entry);
            }
        }
    }
    super::execution::model_evaluation_requirement_for_subject(&request.subject, entries)
}

/// A node handle of an [`ExploredStateGraph`], in discovery order.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StateGraphNodeIndex(usize);

impl StateGraphNodeIndex {
    /// The zero-based discovery index.
    pub const fn index(self) -> usize {
        self.0
    }
}

/// How one predicate of one item instance read at a node.
#[derive(Clone, Debug)]
pub struct PredicateLabel {
    /// The item's index in the request.
    pub item: usize,
    /// The instance's index in the item.
    pub instance: usize,
    /// The predicate.
    pub role: PredicateRole,
    /// Its reading at the node.
    pub reading: PredicateReading,
}

/// One explored node.
#[derive(Clone, Debug)]
pub struct GraphNode {
    /// The full canonical state key in exact mode. Fingerprint mode stores
    /// only `identity` and reconstructs a key when a violation path is read.
    pub key: Option<StateKey>,
    /// Fixed-width coalescing identity in fingerprint mode.
    pub identity: Option<Vec<u8>>,
    /// Its breadth-first depth.
    pub depth: u64,
    /// Every predicate's reading, by item, instance and predicate; empty for
    /// a node the run discovered and never took from its frontier.
    pub labels: Vec<PredicateLabel>,
}

impl GraphNode {
    /// Exact key in exact mode, compact identity as a temporary placeholder
    /// while a fingerprint violation path is reconstructed.
    pub(super) fn represented_key(&self) -> StateKey {
        self.key
            .clone()
            .or_else(|| self.identity.clone().map(StateKey::from_canonical_bytes))
            .expect("each state-graph node has an identity")
    }
}

/// One retained edge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphEdge {
    /// The source node.
    pub source: StateGraphNodeIndex,
    /// The FR-120 transition identity.
    pub transition: usize,
    /// The post-state's node.
    pub target: StateGraphNodeIndex,
    /// The permutation that maps the concrete successor to its canonical
    /// target; the identity when symmetry is not selected.
    pub permutation: Option<Permutation>,
}

/// How the breadth-first tree reached one node. Deadlock-only runs retain the
/// transition on the tree link and omit non-tree adjacency edges.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ParentLink {
    /// The path can read its transition from the retained graph edge.
    Edge(usize),
    /// A path-only run keeps just the canonical discovery-tree step.
    Path {
        source: StateGraphNodeIndex,
        transition: usize,
    },
}

/// The counts of one exploration.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[implements("FR-126-AC-26")]
pub struct GraphStats {
    /// Model initial states generated during this exploration (test-support attribution).
    #[cfg(feature = "test-support")]
    pub generated_model_initial_states: u64,
    /// Distinct nodes discovered.
    pub nodes: u64,
    /// Edges retained.
    pub edges: u64,
    /// The greatest depth of a discovered node.
    pub depth: u64,
}

/// FR-167 Outputs: the explored state graph.
#[derive(Debug)]
pub struct ExploredStateGraph {
    /// The nodes, in FR-101 canonical discovery order.
    pub nodes: Vec<GraphNode>,
    /// The retained edges, each node's in canonical order. Empty for a
    /// deadlock-only path run, whose transition count remains in `stats`.
    pub edges: Vec<GraphEdge>,
    /// Distinct transition identities referenced by retained edges or
    /// path-only parent links.
    transitions: Vec<ModelTransition>,
    /// The nodes the run did not fully expand, with the reason.
    pub open: BTreeMap<StateGraphNodeIndex, OpenCause>,
    /// How the run ended.
    pub end: RunEnd,
    /// The run's counts.
    pub stats: GraphStats,
    /// Each node's outgoing edges, by index into `edges`, in canonical order.
    outgoing: Vec<Vec<usize>>,
    /// The edge that first reached each node: its breadth-first tree.
    parent: Vec<Option<ParentLink>>,
    /// Each node's initial-state index; for a node that is no initial state,
    /// its tree root's.
    root: Vec<usize>,
    /// The node of each initial state of the subject, by its index in the
    /// subject's initial list.
    initial: Vec<StateGraphNodeIndex>,
    /// The first node in discovery order where one of the subject's own
    /// expressions is undefined (FR-168), with where and why.
    subject_undefined: Option<(StateGraphNodeIndex, GraphUndefined)>,
    /// The identity mode used to explore this graph.
    pub fingerprint: Option<super::FingerprintOptions>,
}

impl ExploredStateGraph {
    /// The interned transition identity of a retained edge.
    ///
    /// Returns `None` when `edge` has an invalid transition index.
    pub fn transition(&self, edge: &GraphEdge) -> Option<&ModelTransition> {
        self.transitions.get(edge.transition)
    }

    /// The number of distinct transition identities held by retained edges
    /// or path-only parent links.
    pub fn transition_count(&self) -> usize {
        self.transitions.len()
    }

    /// Distinct transition identities referenced by retained edges or parent
    /// links.
    pub fn transitions(&self) -> &[ModelTransition] {
        &self.transitions
    }

    /// The target permutation, or identity when symmetry is trivial.
    pub fn permutation(&self, edge: &GraphEdge) -> Permutation {
        edge.permutation
            .clone()
            .unwrap_or_else(Permutation::identity)
    }

    /// The retained edges out of `node`, in canonical order.
    pub fn outgoing(&self, node: StateGraphNodeIndex) -> impl Iterator<Item = &GraphEdge> {
        self.outgoing
            .get(node.0)
            .into_iter()
            .flatten()
            .filter_map(|edge| self.edges.get(*edge))
    }

    /// The node of each initial state of the subject, in the subject's order.
    pub fn initial(&self) -> &[StateGraphNodeIndex] {
        &self.initial
    }

    /// The reading of `role` for `item`'s `instance` at `node`; `None` for a
    /// node with no labels.
    pub fn reading(
        &self,
        node: StateGraphNodeIndex,
        item: usize,
        instance: usize,
        role: PredicateRole,
    ) -> Option<&PredicateReading> {
        self.nodes.get(node.0)?.labels.iter().find_map(|label| {
            (label.item == item && label.instance == instance && label.role == role)
                .then_some(&label.reading)
        })
    }
}

/// What one state-graph run returns.
#[derive(Debug)]
pub struct StateGraphRun {
    /// The explored graph; empty when the run stopped before exploring or
    /// every requested claim had no instances and deadlock freedom was not
    /// requested.
    pub graph: ExploredStateGraph,
    /// Each item's decisions in request order. Instances have one decision
    /// each. Over a subject with no initial state every item has one
    /// item-level `NoInitialState` marker; otherwise an item with no
    /// instances has one item-level `NoInstance` marker. Neither marker is a
    /// per-instance decision (FR-125).
    pub items: Vec<Vec<StateGraphInstanceOutcome>>,
    /// The deadlock-freedom item's outcome, when the request asked for it.
    pub deadlock: Option<ModelCheckOutcome>,
    /// The seed phase 0 ran under.
    pub seed: u64,
    /// Whether phase 0 entered an actual seeded witness walk.
    pub phase_zero_started: bool,
    /// Whether the native breadth-first exploration was entered.
    pub exploration_started: bool,
    /// The original measured key count, only for a fingerprint exploration.
    pub fingerprint_key_inputs: Option<u64>,
}

/// A state-graph result paired with the model system used to produce it.
#[implements("FR-169-AC-8", "FR-621-AC-37")]
pub struct StateGraphRunWithSystem<'a> {
    /// The route's ordinary state-graph result.
    pub run: StateGraphRun,
    /// The shared structural model metadata used during exploration.
    pub system: std::sync::Arc<ModelSystem<'a>>,
}

fn retained_run<'a, System: super::check::ModelRunSystem<'a>>(
    run: StateGraphRun,
    system: System,
) -> StateGraphRunWithSystem<'a> {
    StateGraphRunWithSystem {
        run,
        system: system.into_shared_model_system(),
    }
}

struct ExpansionWorkersStopGuard(std::sync::Arc<ModelExpansionWorkers>);

impl Drop for ExpansionWorkersStopGuard {
    fn drop(&mut self) {
        self.0.stop();
    }
}

/// The predicates of a checked form, each with its role; the constant
/// `true` an omitted `from` stands for has no body and is read as true.
fn predicates(form: &StateGraphForm) -> Vec<(PredicateRole, &CheckedStatePredicate)> {
    match form.view() {
        StateGraphFormView::Possible { target } => vec![(PredicateRole::Target, target)],
        StateGraphFormView::AlwaysPossible { from, target } => {
            vec![(PredicateRole::From, from), (PredicateRole::Target, target)]
        }
        StateGraphFormView::UniquePath { from, to } => {
            vec![(PredicateRole::From, from), (PredicateRole::Target, to)]
        }
    }
}

/// One instance of one item as the run reads it.
struct InstanceView<'a> {
    item: usize,
    instance: usize,
    over: Option<ObjectReference>,
    model_instance: Option<ModelInstance>,
    /// The instance's orbit under the declared symmetry group.
    orbit: Vec<String>,
    /// Each predicate role, with the claim when the role is a written
    /// predicate of it (the constant `true` has none).
    predicates: Vec<(PredicateRole, Option<&'a CheckedStateGraphClaim>)>,
}

/// The instances of `items`, item by item, derived from `system`'s
/// universes (FR-125 Instancing).
#[implements("FR-125-AC-13", "FR-125-AC-23")]
fn instances<'a>(
    items: &[StateGraphItem<'a>],
    system: &ModelSystem<'_>,
) -> Result<Vec<Vec<InstanceView<'a>>>, ModelCheckRefusal> {
    items
        .iter()
        .enumerate()
        .map(|(item, entry)| {
            let bodies: Vec<_> = predicates(entry.claim.form())
                .into_iter()
                .map(|(role, predicate)| (role, predicate.is_written().then_some(entry.claim)))
                .collect();
            let mut bindings: Vec<(Option<ObjectReference>, Option<ModelInstance>)> =
                match entry.claim.over() {
                    None => vec![(None, None)],
                    Some(over) => {
                        match system.claim_instances(&ValueType::Reference(over.object().clone())) {
                            Ok(instances) => instances
                                .as_slice()
                                .iter()
                                .map(|instance| {
                                    system
                                        .written_reference(over.object().clone(), instance)
                                        .map(|reference| (Some(reference), Some(instance.clone())))
                                        .map_err(|_| fault("state-graph-instance-references"))
                                })
                                .collect::<Result<_, _>>()?,
                            Err(NoClaimInstances::NotSimulated(refusal)) => {
                                return Err(super::check::not_simulated(refusal));
                            }
                            Err(
                                NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance,
                            ) => Vec::new(),
                        }
                    }
                };
            if let Some(selected) = &entry.binding {
                bindings.retain(|(_, binding)| binding.as_ref() == Some(selected));
            }
            Ok(bindings
                .into_iter()
                .enumerate()
                .map(|(instance, (over, model_instance))| InstanceView {
                    item,
                    instance,
                    over,
                    model_instance,
                    orbit: Vec::new(),
                    predicates: bodies.clone(),
                })
                .collect())
        })
        .collect()
}

/// Collapse symmetry-equivalent claim instances to their least binding.
#[implements("FR-151-AC-5")]
fn symmetry_instances<'a>(
    views: Vec<Vec<InstanceView<'a>>>,
    declared: &SymmetryGroup,
) -> Result<Vec<Vec<InstanceView<'a>>>, ModelCheckRefusal> {
    views
        .into_iter()
        .map(|instances| {
            let bound: BTreeSet<_> = instances
                .iter()
                .filter_map(|view| view.model_instance.as_ref())
                .map(|binding| (binding.population.clone(), binding.key.clone()))
                .collect();
            let mut result = Vec::new();
            for view in instances {
                let Some(binding) = view.model_instance.clone() else {
                    let mut view = view;
                    view.instance = result.len();
                    result.push(view);
                    continue;
                };
                let mut orbit = declared
                    .class_of(&binding.population, &binding.key)
                    .map_or_else(|| vec![binding.key.clone()], |class| class.keys.clone());
                // A key that is no instance here is in no orbit (FR-151
                // "Instances").
                orbit.retain(|key| bound.contains(&(binding.population.clone(), key.clone())));
                orbit.sort();
                let representative = orbit
                    .first()
                    .cloned()
                    .ok_or_else(|| fault("a-symmetry-orbit-has-a-representative"))?;
                if binding.key != representative {
                    continue;
                }
                let mut view = view;
                view.instance = result.len();
                view.orbit = orbit;
                result.push(view);
            }
            Ok(result)
        })
        .collect()
}

/// The common subgroup that preserves every retained instance label.
fn common_stabiliser(views: &[Vec<InstanceView<'_>>], declared: &SymmetryGroup) -> SymmetryGroup {
    let fixed: BTreeSet<_> = views
        .iter()
        .flatten()
        .filter_map(|view| {
            view.model_instance
                .as_ref()
                .map(|binding| (binding.population.clone(), binding.key.clone()))
        })
        .collect();
    SymmetryGroup {
        classes: declared
            .classes
            .iter()
            .filter_map(|class| {
                let mut class = class.clone();
                class
                    .keys
                    .retain(|key| !fixed.contains(&(class.population.clone(), key.clone())));
                (class.keys.len() >= 2).then_some(class)
            })
            .collect(),
    }
}

/// A stop that ended a run before its frontier emptied: a named limit, a
/// cancellation, or a stop no named limit caused.
#[derive(Debug)]
pub(super) struct Halt {
    pub(super) cause: IncompleteCause,
    pub(super) limit: Option<ReachedLimit>,
}

impl Halt {
    #[implements("FSpec-FR-331-AC-87")]
    pub(super) fn into_end(self, owner: &mut OutputAdmission) -> Result<RunEnd, ModelCheckRefusal> {
        RunEnd::Stopped {
            cause: self.cause,
            limit: self.limit,
        }
        .try_into_shared(owner)
        .map_err(
            |(original, failure)| ModelCheckRefusal::GraphStopRetention {
                original: Box::new(original),
                failure,
            },
        )
    }
}

/// Retain an already admitted end without copying its native cause.
#[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
pub(super) fn retained_end(end: &RunEnd) -> Result<RunEnd, ModelCheckRefusal> {
    match end {
        RunEnd::Completed => Ok(RunEnd::Completed),
        RunEnd::StoppedShared { cause, limit } => Ok(RunEnd::StoppedShared {
            cause: std::sync::Arc::clone(cause),
            limit: *limit,
        }),
        RunEnd::Stopped { .. } => Err(fault("state-graph-stop-is-retained-before-decision")),
    }
}

/// The stop at the limit `limit`, set to `value`.
pub(super) fn stopped(limit: ModelCheckLimit, value: u64) -> Halt {
    Halt {
        cause: IncompleteCause::ResourceExhausted,
        limit: Some(ReachedLimit { limit, value }),
    }
}

/// The one generator phase 0 samples with (FR-101).
pub(super) fn sampler() -> Result<DefinitionRef, ModelCheckRefusal> {
    DefinitionRef::new("filament", "filament.simulation.sampler/v1")
        .map_err(|_| fault("sampler-ref"))
}

/// Whether the greatest trace index of phase 0, `(count - 1) × samples +
/// samples - 1` for `count` initial states, fits `u64` (FR-166), computed
/// with checked arithmetic.
pub(super) fn trace_indices_fit(count: usize, samples: u64) -> bool {
    u64::try_from(count.saturating_sub(1))
        .ok()
        .and_then(|initial| initial.checked_mul(samples))
        .and_then(|base| base.checked_add(samples - 1))
        .is_some()
}

/// The trace index of walk `walk` from initial state `initial`: `initial ×
/// samples + walk` (FR-166). `trace_indices_fit` has held for the run.
pub(super) fn trace_index(
    initial: usize,
    samples: u64,
    walk: u64,
) -> Result<u64, ModelCheckRefusal> {
    u64::try_from(initial)
        .ok()
        .and_then(|initial| initial.checked_mul(samples))
        .and_then(|base| base.checked_add(walk))
        .ok_or_else(|| fault("trace-index-fits"))
}

/// The steps one phase 0 walk takes at most: the lesser of `max_walk_steps`
/// and the horizon (FR-166).
pub(super) fn step_ceiling(limits: &ModelCheckLimits, horizon: Option<usize>) -> usize {
    let budget = usize::try_from(limits.max_walk_steps).unwrap_or(usize::MAX);
    horizon.map_or(budget, |horizon| budget.min(horizon))
}

/// Whether `max_walk_steps`, not the horizon, is the walk's ceiling: only a
/// walk it stopped is counted (FR-166).
pub(super) fn budget_is_ceiling(limits: &ModelCheckLimits, horizon: Option<usize>) -> bool {
    let budget = usize::try_from(limits.max_walk_steps).unwrap_or(usize::MAX);
    horizon.is_none_or(|horizon| budget <= horizon)
}

/// The budgets the run's stops name.
#[derive(Clone, Copy)]
pub(super) struct Budgets {
    pub(super) meter: filament_exact::ScalarLimits,
    pub(super) max_candidates: u64,
}

/// The stop for an expansion or predicate stop: a named budget stops the
/// run naming the budget, a broken invariant refuses, any other stop stops
/// it with no named limit.
pub(super) fn expansion_stop(
    stop: &ExpansionStop,
    budgets: Budgets,
) -> Result<Halt, ModelCheckRefusal> {
    if let Some(requested) = stop.allocation_requested {
        return Err(fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested }.into());
    }
    match stop.limit {
        Some(ExpansionLimit::EvaluationMeter(counter)) => Ok(stopped(
            ModelCheckLimit::EvaluationMeter { counter },
            fsl_replay_base::model_check::limits::meter_bound(&budgets.meter, counter),
        )),
        Some(ExpansionLimit::MaxCandidates) => Ok(stopped(
            ModelCheckLimit::MaxCandidates,
            budgets.max_candidates,
        )),
        None if stop.is_internal_failure() => Err(fault("state-graph-expansion-invariant")),
        None => Ok(Halt {
            cause: IncompleteCause::ResourceExhausted,
            limit: None,
        }),
    }
}

/// The stop of a run `cancel` stopped, when it is cancelled.
pub(super) fn cancelled(cancel: &Cancel) -> Option<Halt> {
    if cancel.poll() {
        return cancel.cause().map(|source| Halt {
            cause: IncompleteCause::Cancelled { source },
            limit: None,
        });
    }
    None
}

/// FR-166 to FR-168: run phase 0, explore the subject once and decide each
/// item instance, polling `cancel` before every walk, at every state a walk
/// visits and before every node is labelled and expanded.
///
/// # Errors
///
/// [`ModelCheckRefusal`] when the subject does not admit, a root is
/// unbounded, or an identity cannot be encoded; nothing is decided then.
#[implements("FR-167-AC-7", "FR-167-AC-8", "FR-126-AC-33", "FR-126-AC-35")]
#[implements("FR-621-AC-37")]
pub fn check_state_graph(
    request: StateGraphRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<StateGraphRun, ModelCheckRefusal> {
    check_state_graph_with_accounting(request, output_owner, cancel, None)
}

/// Run a state graph under one whole-run evaluator and explorer plan.
#[implements(
    "FR-167-AC-7",
    "FR-167-AC-8",
    "FR-126-AC-33",
    "FR-126-AC-35",
    "FR-621-AC-37"
)]
pub fn check_state_graph_with_execution<'a>(
    request: StateGraphRequest<'a>,
    output_owner: &mut OutputAdmission,
    context: PlanExecutionContext<'a, ExecutionBackendChoice>,
    requirements: &[ModelEvaluationRequirement<'a>],
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> Result<
    PlannedRunOutcome<
        'a,
        ExecutionBackendChoice,
        WorkerCohort<Option<StateGraphRunWithSystem<'a>>, ModelCheckRefusal>,
        WorkerPlanRefusal<PlanSelectionRefusal>,
    >,
    PlanSelectionFailure<
        ExecutionBackendChoice,
        WorkerPlanRefusal<PlanSelectionRefusal>,
        WorkerPlanStop<PrepareFailure>,
    >,
> {
    let plan_request = context.request;
    let cancel = context.cancel;
    let call_limits = fsl_eval::execution::CallLimits {
        session: request.session_limits,
    };
    if requirements.len() != 1 {
        return Err(PlanSelectionFailure::TerminalRefusal {
            request: plan_request,
            attempts: Vec::new(),
        });
    }
    let workers = NonZeroUsize::new(request.workers).ok_or_else(|| {
        PlanSelectionFailure::TerminalRefusal {
            request: plan_request,
            attempts: Vec::new(),
        }
    })?;
    let bare_source = matches!(requirements, [requirement] if matches!(&requirement.source, fsl_eval::simulation::model::ModelEvaluationSource::Bare(_)));
    let dispatcher = std::sync::Arc::new(ModelExpansionWorkers::new(request.workers));
    let _shutdown = ExpansionWorkersStopGuard(dispatcher.clone());
    let output_owner = Mutex::new(output_owner);
    let accounting = Mutex::new(accounting);
    super::execution::with_model_execution_workers(
        context,
        requirements,
        workers,
        |plan, worker, mut bindings| {
            let Some(binding) = bindings.pop() else {
                dispatcher.stop();
                return Err(fault("state-graph-evaluator-binding-missing"));
            };
            if !bindings.is_empty() || (binding.is_none() && !(bare_source && plan.evaluator == ExecutionBackendChoice::Interpreter)) {
                dispatcher.stop();
                return Err(fault("state-graph-evaluator-binding-missing"));
            }
            // Bare package interpretation has no prepared binding or a
            // worker-local evaluator cohort. Its ordinary model expansion
            // owns the worker scheduling for the run.
            if binding.is_none() && worker != 0 {
                return Ok(None);
            }
            let _worker_shutdown = ExpansionWorkersStopGuard(dispatcher.clone());
            let system = match ModelSystem::new(request.subject.simulation.clone()) {
                Ok(system) => system,
                Err(failure) => {
                    dispatcher.stop();
                    return Err(ModelCheckRefusal::Admission(Box::new(failure)));
                }
            };
            if worker != 0 {
                let binding = binding.ok_or_else(|| fault("state-graph-evaluator-binding-missing"))?;
                let system = BoundModelSystem::from_admitted(system, binding)
                    .map_err(|_| fault("state-graph-model-evaluator-binding"))?;
                dispatcher.serve(&system);
                return Ok(None);
            }
            let result = {
                let mut output_owner = output_owner
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let mut accounting = accounting
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                match binding {
                    Some(binding) => {
                        let system = BoundModelSystem::from_admitted(system, binding)
                            .map_err(|_| fault("state-graph-model-evaluator-binding"))?;
                        check_state_graph_with_system(&request, &mut output_owner, cancel, accounting.as_deref_mut(), system, &call_limits, &dispatcher)
                    }
                    None => check_state_graph_with_system(&request, &mut output_owner, cancel, accounting.as_deref_mut(), system, &call_limits, &dispatcher),
                }
            };
            dispatcher.stop();
            result.map(Some)
        },
    )
}

/// Whether the item's claim is a `possible` claim.
fn is_possible(item: &StateGraphItem<'_>) -> bool {
    matches!(
        item.claim.form().view(),
        StateGraphFormView::Possible { .. }
    )
}

/// Check the selected graph while retaining the caller's item-accounting owner.
#[implements("FR-126-AC-26", "FR-126-AC-35", "FR-169-AC-8", "FR-621-AC-37")]
pub fn check_state_graph_with_accounting(
    request: StateGraphRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> Result<StateGraphRun, ModelCheckRefusal> {
    let requirement = state_graph_evaluation_requirement(&request)
        .map_err(|_| fault("state-graph-evaluation-requirement-is-derived"))?;
    let backends = SuppliedBackends::default();
    let prepare_limits = PrepareLimits::default();
    let call_limits = fsl_eval::execution::CallLimits {
        session: request.session_limits,
    };
    let context = PlanExecutionContext {
        request: ExecutionPlanRequest::new(
            ExecutionPlan::new(ExecutionBackendChoice::Interpreter, Some(ExplorationMode::Standard)),
            None,
        ),
        backends: &backends,
        prepare_limits: &prepare_limits,
        call_limits: &call_limits,
        cancel,
    };
    let planned = check_state_graph_with_execution(
        request,
        output_owner,
        context,
        &[requirement],
        accounting,
    )
    .map_err(|_| fault("interpreter-state-graph-plan-selection"))?;
    let mut run = None;
    for result in planned.outcome.results {
        match result.result {
            Ok(Some(output)) if result.worker == 0 => run = Some(output.run),
            Ok(Some(_)) => return Err(fault("state-graph-non-coordinator-produced-result")),
            Ok(None) => {}
            Err(WorkerRunFailure::Failed(refusal)) => return Err(refusal),
            Err(WorkerRunFailure::Panicked) => return Err(ModelCheckRefusal::Workers),
        }
    }
    run.ok_or_else(|| fault("state-graph-coordinator-result-missing"))
}

fn check_state_graph_with_system<'a, System: super::check::ModelRunSystem<'a>>(
    request: &StateGraphRequest<'a>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    system: System,
    call_limits: &fsl_eval::execution::CallLimits,
    expansion_workers: &ModelExpansionWorkers,
) -> Result<StateGraphRunWithSystem<'a>, ModelCheckRefusal> {
    if request.workers == 0 {
        return Err(ModelCheckRefusal::Workers);
    }
    super::check::reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let seed = request.seed.unwrap_or(DEFAULT_WITNESS_SEED);
    let budgets = Budgets {
        meter: request.subject.simulation.limits.meter,
        max_candidates: request.subject.simulation.limits.expansion.max_candidates,
    };
    let no_initial = request.subject.simulation.initial.is_empty();
    let metadata = system.model_system();
    check_model_bounds(metadata, BOUND_POSITIONS).map_err(super::check::not_simulated)?;
    // FR-158 "Resolution": before any expansion.
    if let Some(name) = &request.reductions.constraint {
        if !metadata.has_constraint(name) {
            return Err(ModelCheckRefusal::UnknownConstraint { name: name.clone() });
        }
    }
    let views = instances(&request.items, metadata)?;
    capture_accounting(accounting.as_deref_mut(), |record| {
        let max_depth = request
            .max_depth
            .map(u64::try_from)
            .transpose()
            .map_err(|_| AccountingError::UnsafeCount)?;
        record.set_method(AccountingMethod::Exploration, max_depth)?;
        for (limit, value) in request.limits.used() {
            record.set_limit(limit.as_str(), value)?;
        }
        if request.items.iter().any(is_possible) {
            record.set_sampling(seed, Some(request.limits.witness_samples))?;
            record.set_limit(
                ModelCheckLimit::MaxWalkSteps.as_str(),
                request.limits.max_walk_steps,
            )?;
        }
        Ok(())
    });

    // FR-125 Instancing orders the outcomes `requires-bound` (both checks
    // above), `no-initial-state`, then `no-instance`: a subject with no
    // initial state admits no key either.
    if no_initial {
        let run = StateGraphRun {
            graph: explore::empty(RunEnd::Completed),
            items: request
                .items
                .iter()
                .map(|_| vec![no_initial_state()])
                .collect(),
            deadlock: request
                .deadlock_freedom
                .then_some(ModelCheckOutcome::Undecided {
                    cause: fsl_replay_base::model_check::outcome::UndecidedCause::NoInitialState,
                    stats: fsl_replay_base::model_check::outcome::RunStats::default(),
                }),
            seed,
            phase_zero_started: false,
            exploration_started: false,
            fingerprint_key_inputs: None,
        };
        return Ok(retained_run(run, system));
    }
    if views.iter().all(Vec::is_empty) && !request.deadlock_freedom {
        let run = StateGraphRun {
            graph: explore::empty(RunEnd::Completed),
            items: views.iter().map(|_| vec![no_instance()]).collect(),
            deadlock: None,
            seed,
            phase_zero_started: false,
            exploration_started: false,
            fingerprint_key_inputs: None,
        };
        return Ok(retained_run(run, system));
    }
    let reductions = request
        .items
        .iter()
        .map(|item| non_preserving(&request.reductions, item.claim.form()))
        .collect::<Vec<_>>();
    if !request.deadlock_freedom
        && reductions.iter().all(Option::is_some)
        && views.iter().all(|instances| !instances.is_empty())
    {
        let run = StateGraphRun {
            graph: explore::empty(RunEnd::Completed),
            items: views
                .iter()
                .zip(&request.items)
                .zip(reductions)
                .map(|((instances, item), reduction)| {
                    let reduction = reduction.expect("all populated items reject a reduction");
                    instances
                        .iter()
                        .map(|view| StateGraphInstanceOutcome {
                            over: view.over.clone(),
                            outcome: StateGraphOutcome::ReductionNotPreserving {
                                reduction,
                                form: item.claim.form().into(),
                            },
                            sampled: Vec::new(),
                            walks_stopped: 0,
                            boundary_states: 0,
                        })
                        .collect()
                })
                .collect(),
            deadlock: None,
            seed,
            phase_zero_started: false,
            exploration_started: false,
            fingerprint_key_inputs: None,
        };
        return Ok(retained_run(run, system));
    }
    let declared_symmetry = super::reduce::admit(metadata, &request.reductions.symmetry)
        .map_err(ModelCheckRefusal::Symmetry)?;
    let views = symmetry_instances(views, &declared_symmetry)?;
    let symmetry_group = common_stabiliser(&views, &declared_symmetry);
    let possible: Vec<&InstanceView<'_>> = views
        .iter()
        .zip(&request.items)
        .filter(|(_, item)| is_possible(item))
        .flat_map(|(item, _)| item.iter())
        .collect();
    let check_closure = !declared_symmetry.is_trivial();
    let sample = request.limits.witness_samples != 0 && !possible.is_empty();
    let ceiling = request.spill_memory_ceiling_bytes;
    let fingerprint = request.fingerprint;
    capture_initial_limits(accounting.as_deref_mut(), budgets, ceiling, fingerprint);
    let initial = match explore::Initial::admit(
        metadata,
        &symmetry_group,
        request.limits.limits.max_states,
        ceiling,
        check_closure || sample,
        budgets,
    )? {
        Ok(initial) => initial,
        Err(halt) => {
            capture_stop(accounting.as_deref_mut(), &halt);
            let run = stopped_before_exploring(
                metadata,
                &views,
                request.deadlock_freedom,
                halt,
                seed,
                (false, None),
                output_owner,
            )?;
            return Ok(retained_run(run, system));
        }
    };
    if check_closure {
        let closed =
            super::reduce::closure_of_initial(metadata, &declared_symmetry, &initial.starts)
                .map_err(|refusal| match refusal {
                    super::reduce::ClosureRefusal::Encoding(refusal) => {
                        ModelCheckRefusal::Encoding(refusal)
                    }
                    _ => fault("a-permuted-collection-is-ordered"),
                })?;
        if closed.is_some() {
            return Err(fault("state-graph-symmetry-initial-closure"));
        }
    }
    let phase_zero = sample::Phase {
        system: &system,
        limits: &request.limits,
        horizon: request.max_depth,
        seed,
        cancel,
        call_limits,
        budgets,
    };
    let mut phase_zero_started = false;
    let (sampled, halt) = phase_zero.run(
        &possible,
        &initial.starts,
        &mut phase_zero_started,
        accounting.as_deref_mut(),
    )?;
    if let Some(halt) = halt {
        capture_stop(accounting.as_deref_mut(), &halt);
        let run = stopped_before_exploring(
            metadata,
            &views,
            request.deadlock_freedom,
            halt,
            seed,
            (phase_zero_started, Some(&sampled)),
            output_owner,
        )?;
        return Ok(retained_run(run, system));
    }
    let por_instances: Vec<ModelInstance> = views
        .iter()
        .flatten()
        .filter_map(|view| view.model_instance.clone())
        .collect();
    let por = if request.reductions.partial_order {
        let mut reads = BTreeSet::<SymbolicLocation>::new();
        for item in &request.items {
            for (role, _) in predicates(item.claim.form()) {
                reads.extend(
                    metadata
                        .state_graph_reads(item.claim, role)
                        .map_err(|refusal| ModelCheckRefusal::Footprint(refusal.into()))?,
                );
            }
        }
        Some(super::ample::Por::with_atom_reads(
            metadata,
            reads,
            &por_instances,
            &[],
            request.reductions.constraint.as_deref(),
        )?)
    } else {
        None
    };
    let retained = request
        .retained
        .cloned()
        .unwrap_or_else(|| published_item_budget(budgets.meter, cancel));
    let explored = explore::Exploration {
        system: &system,
        limits: &request.limits,
        horizon: request.max_depth,
        cancel,
        budgets,
        views: &views,
        constraint: request.reductions.constraint.as_deref(),
        deadlock_freedom: request.deadlock_freedom,
        por: por.as_ref(),
        declared_symmetry: &declared_symmetry,
        symmetry: &symmetry_group,
        retained: &retained,
        workers: request.workers,
        call_limits,
        expansion_workers,
        fingerprint,
        spill_memory_ceiling_bytes: ceiling,
    }
    .run(initial, output_owner, accounting)?;
    let items = views
        .iter()
        .zip(&request.items)
        .enumerate()
        .map(|(index, (item, entry))| {
            if item.is_empty() {
                return Ok(vec![no_instance()]);
            }
            if let Some(reduction) = reductions[index] {
                return Ok(item
                    .iter()
                    .map(|view| StateGraphInstanceOutcome {
                        over: view.over.clone(),
                        outcome: StateGraphOutcome::ReductionNotPreserving {
                            reduction,
                            form: entry.claim.form().into(),
                        },
                        sampled: Vec::new(),
                        walks_stopped: 0,
                        boundary_states: 0,
                    })
                    .collect());
            }
            item.iter()
                .map(|view| {
                    let outcome = decide::decide_with_replay(
                        &explored.graph,
                        fsl_route::StateGraphFormKind::of(entry.claim.form()),
                        view,
                        sampled.witnesses(view),
                        Some(metadata),
                        explored.replay.as_ref(),
                    )?;
                    let outcome = if explored.reduced {
                        let reductions = applied_reductions(
                            explored.partial_order_reduced,
                            &declared_symmetry,
                            &symmetry_group,
                            &view.orbit,
                        );
                        match outcome {
                            StateGraphOutcome::Holds { .. } => StateGraphOutcome::HoldsReduced {
                                reductions,
                                witnesses: None,
                            },
                            StateGraphOutcome::Witnessed { paths, .. } => {
                                StateGraphOutcome::HoldsReduced {
                                    reductions,
                                    witnesses: Some(paths),
                                }
                            }
                            other => other,
                        }
                    } else {
                        outcome
                    };
                    let outcome = fingerprint_clean_outcome(
                        outcome,
                        request.fingerprint,
                        explored.fingerprint_key_inputs,
                    );
                    Ok(StateGraphInstanceOutcome {
                        over: view.over.clone(),
                        outcome,
                        sampled: sampled.witnesses(view).to_vec(),
                        walks_stopped: sampled.stopped(view),
                        boundary_states: explored.graph.boundary_states(),
                    })
                })
                .collect::<Result<Vec<_>, ModelCheckRefusal>>()
        })
        .collect::<Result<Vec<_>, ModelCheckRefusal>>()?;
    let mut run = StateGraphRun {
        graph: explored.graph,
        items,
        deadlock: explored.deadlock.map(|outcome| {
            fingerprint_clean_model_outcome(
                outcome,
                request.fingerprint,
                explored.fingerprint_key_inputs,
            )
        }),
        seed,
        phase_zero_started,
        exploration_started: true,
        fingerprint_key_inputs: request.fingerprint.map(|_| explored.fingerprint_key_inputs),
    };
    preserve_native_stop_shape(&mut run);
    Ok(retained_run(run, system))
}

pub(super) fn applied_reductions(
    partial_order: bool,
    declared: &SymmetryGroup,
    applied: &SymmetryGroup,
    orbit: &[String],
) -> Vec<AppliedReduction> {
    let mut reductions = Vec::new();
    if !applied.is_trivial() {
        reductions.push(AppliedReduction::Symmetry {
            groups: declared.classes.clone(),
            orbit: orbit.to_vec(),
            stabiliser: reported_stabiliser(declared, applied),
        });
    }
    if partial_order {
        reductions.push(AppliedReduction::PartialOrder {
            proviso: Proviso::BreadthFirstRevisit,
        });
    }
    reductions
}

/// Preserve fixed keys as singleton blocks in the reported stabilizer
/// partition, while the execution group contains only non-trivial blocks.
fn reported_stabiliser(
    declared: &SymmetryGroup,
    applied: &SymmetryGroup,
) -> Vec<fsl_eval::simulation::SymmetryClass> {
    let mut result = Vec::new();
    for group in &declared.classes {
        let start = result.len();
        let moving = applied
            .classes
            .iter()
            .find(|class| class.population == group.population)
            .map(|class| class.keys.as_slice())
            .unwrap_or_default();
        for key in group.keys.iter().filter(|key| !moving.contains(key)) {
            result.push(fsl_eval::simulation::SymmetryClass {
                population: group.population.clone(),
                keys: vec![key.clone()],
            });
        }
        if !moving.is_empty() {
            result.push(fsl_eval::simulation::SymmetryClass {
                population: group.population.clone(),
                keys: moving.to_vec(),
            });
        }
        result[start..].sort_by(|left, right| left.keys[0].cmp(&right.keys[0]));
    }
    result
}

/// ADR-022 GR-1: selected state-space reductions are rejected by the form's
/// preservation row before any expansion.
fn non_preserving(
    reductions: &Reductions,
    form: &StateGraphForm,
) -> Option<fsl_foundation::ReductionKind> {
    reductions
        .selected()
        .into_iter()
        .find(|reduction| match reduction {
            fsl_foundation::ReductionKind::Symmetry => {
                matches!(form.view(), StateGraphFormView::UniquePath { .. })
            }
            fsl_foundation::ReductionKind::PartialOrder => {
                !matches!(form.view(), StateGraphFormView::Possible { .. })
            }
            fsl_foundation::ReductionKind::StateConstraint => false,
        })
}

/// A clean proof from fingerprint coalescing is only a collision-risk bound,
/// not an exhaustive exact-key proof (FR-126-AC-33).
#[implements("FR-126-AC-33")]
fn fingerprint_clean_outcome(
    outcome: StateGraphOutcome,
    options: Option<super::FingerprintOptions>,
    fingerprint_key_inputs: u64,
) -> StateGraphOutcome {
    let Some(options) = options else {
        return outcome;
    };
    match outcome {
        StateGraphOutcome::Holds { .. } | StateGraphOutcome::HoldsReduced { .. } => {
            StateGraphOutcome::FingerprintComplete {
                fingerprint_bits: options.bits.get(),
                fingerprint_seed: options.seed.bytes(),
                fingerprint_key_inputs,
            }
        }
        outcome => outcome,
    }
}

/// A clean deadlock-freedom proof from fingerprint coalescing is likewise
/// inconclusive (FR-126-AC-33).
#[implements("FR-126-AC-33")]
fn fingerprint_clean_model_outcome(
    outcome: ModelCheckOutcome,
    options: Option<super::FingerprintOptions>,
    fingerprint_key_inputs: u64,
) -> ModelCheckOutcome {
    let Some(options) = options else {
        return outcome;
    };
    let stats = outcome.stats();
    match outcome {
        ModelCheckOutcome::Holds { .. } | ModelCheckOutcome::HoldsReduced { .. } => {
            ModelCheckOutcome::FingerprintComplete {
                fingerprint_bits: options.bits.get(),
                fingerprint_seed: options.seed.bytes(),
                fingerprint_key_inputs,
                stats,
            }
        }
        outcome => outcome,
    }
}

/// The run phase 0 stopped before any exploration: every instance and the
/// deadlock-freedom item decide nothing.
#[implements("FR-126-AC-26")]
#[implements("FR-621-AC-37")]
#[allow(
    clippy::too_many_arguments,
    reason = "this stop path forwards the independent inputs needed to preserve native stop shape"
)]
fn stopped_before_exploring(
    system: &ModelSystem<'_>,
    views: &[Vec<InstanceView<'_>>],
    deadlock_freedom: bool,
    halt: Halt,
    seed: u64,
    (phase_zero_started, sampled): (bool, Option<&sample::Sampled>),
    output_owner: &mut OutputAdmission,
) -> Result<StateGraphRun, ModelCheckRefusal> {
    let end = halt.into_end(output_owner)?;
    let mut graph = explore::empty(retained_end(&end)?);
    #[cfg(feature = "test-support")]
    let graph_generated = system.generated_initial_count();
    #[cfg(feature = "test-support")]
    {
        graph.stats.generated_model_initial_states = graph_generated;
    }
    #[cfg(not(feature = "test-support"))]
    let _ = (system, &mut graph);
    let mut run = StateGraphRun {
        items: views
            .iter()
            .map(|item| {
                if item.is_empty() {
                    return Ok(vec![no_instance()]);
                }
                item.iter()
                    .map(|view| {
                        Ok(StateGraphInstanceOutcome {
                            over: view.over.clone(),
                            outcome: StateGraphOutcome::NoDecision {
                                end: retained_end(&end)?,
                                open: std::collections::BTreeSet::new(),
                            },
                            sampled: Vec::new(),
                            walks_stopped: sampled.map_or(0, |sampled| sampled.stopped(view)),
                            boundary_states: 0,
                        })
                    })
                    .collect::<Result<Vec<_>, ModelCheckRefusal>>()
            })
            .collect::<Result<Vec<_>, ModelCheckRefusal>>()?,
        graph,
        deadlock: if deadlock_freedom {
            let RunEnd::StoppedShared { cause, limit } = retained_end(&end)? else {
                return Err(fault("a-phase-zero-stop-has-an-admitted-cause"));
            };
            Some(ModelCheckOutcome::StoppedShared {
                cause,
                limit,
                stats: fsl_replay_base::model_check::outcome::RunStats {
                    #[cfg(feature = "test-support")]
                    generated_model_initial_states: graph_generated,
                    ..fsl_replay_base::model_check::outcome::RunStats::default()
                },
            })
        } else {
            None
        },
        seed,
        phase_zero_started,
        exploration_started: false,
        fingerprint_key_inputs: None,
    };
    preserve_native_stop_shape(&mut run);
    Ok(run)
}

/// Keep the graph and deadlock's native stop shape when the cause is the
/// payload-free resource stop. Per-item rows retain the admitted Arc for
/// settlement, and all owned native causes keep their shared identity.
#[implements("FR-126-AC-26", "FR-169-AC-8")]
fn preserve_native_stop_shape(run: &mut StateGraphRun) {
    fn end(end: &mut RunEnd) {
        let RunEnd::StoppedShared { cause, limit } = end else {
            return;
        };
        if matches!(cause.as_ref(), IncompleteCause::ResourceExhausted) {
            *end = RunEnd::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit: *limit,
            };
        }
    }

    end(&mut run.graph.end);
    run.deadlock = run.deadlock.take().map(|outcome| match outcome {
        ModelCheckOutcome::StoppedShared {
            cause,
            limit,
            stats,
        } if matches!(cause.as_ref(), IncompleteCause::ResourceExhausted) => {
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit,
                stats,
            }
        }
        other => other,
    });
}

/// The item-level FR-125 outcome over a subject with no initial state.
fn no_initial_state() -> StateGraphInstanceOutcome {
    StateGraphInstanceOutcome {
        over: None,
        outcome: StateGraphOutcome::NoInitialState,
        sampled: Vec::new(),
        walks_stopped: 0,
        boundary_states: 0,
    }
}

/// An item-level FR-125 outcome when no universe key instantiates its claim.
fn no_instance() -> StateGraphInstanceOutcome {
    StateGraphInstanceOutcome {
        over: None,
        outcome: StateGraphOutcome::NoInstance,
        sampled: Vec::new(),
        walks_stopped: 0,
        boundary_states: 0,
    }
}

#[cfg(test)]
mod fingerprint_tests {
    use fsl_replay_base::model_check::state_graph_certificate::StateGraphCertificate;
    use ix_trace_rs::trace;

    use super::{fingerprint_clean_outcome, StateGraphOutcome};
    use crate::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};

    #[test]
    #[trace("FR-126-AC-33", "TC-3244")]
    fn fingerprinted_clean_state_graph_is_inconclusive() {
        let options = FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"ab".repeat(32)).expect("valid fixed seed"),
        };
        let outcome = fingerprint_clean_outcome(
            StateGraphOutcome::Holds {
                certificate: StateGraphCertificate::default(),
            },
            Some(options),
            17,
        );
        let StateGraphOutcome::FingerprintComplete {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
        } = outcome
        else {
            panic!("the clean fingerprint run must retain its native fingerprint outcome");
        };
        assert_eq!(fingerprint_bits, 64);
        assert_eq!(fingerprint_seed, [0xab; 32]);
        assert_eq!(fingerprint_key_inputs, 17);
    }
}
