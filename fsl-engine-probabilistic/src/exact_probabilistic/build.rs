// SPDX-License-Identifier: AGPL-3.0-or-later
//! The breadth-first construction of the probabilistic product (FR-196
//! "Behavior"): the product, its state numbering and its edge order are
//! functions of the subject, the claim and the limits.

use crate::exact_probabilistic::{Fail, Rewards, Sid, Values, Q};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError, UndecidedSuccessor};
use std::alloc::Layout;
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::sync::{atomic::AtomicUsize, Arc};

use super::item::ItemExec;
use super::route::ProbabilityOperations;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::task::Workload;
use filament_exact::{Cancel, Identifier, ObjectReference, StorageLease, Value, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::automaton::{AutomatonError, Monitor, PropertyAutomaton};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    same_rewards, Action, ModelSimState, ModelSimulationRequest, ModelSystem, NotMarkov,
    PredicateReading, ScheduledIdentity, Unsteppable,
};
use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::simulation::{StateKey, StateKeyError};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use super::digital::source_collections::{state_admission, SourceMap, SourceSet, StateAdmission};
use super::plan::{Plan, Reads};
use super::store::ProductStateStore;
use super::{
    Accumulator, FairnessOperationIdentity, PathStep, Pending, ProbBuild, ProbEdge, ProbKey,
    ProbProduct, ProbStateId, ProductAction, ProductKind, ProductRefusal, ProductRequest,
    ProductStop, UndefinedPath, UndefinedRead,
};
use super::{FormulaState, MonitorState};
use crate::engine_kernel::formula_monitor::PlanFault;
use crate::model_check::graph::{ProductStateId, RetainedGraph};

/// Build the product of `request`'s claim over its subject. A product whose
/// successor `max_states` denied is [`ProbBuild::Partial`], the explored
/// prefix partial evidence reads (FR-196, FSpec FR-411 "Evidence on a partial
/// product").
///
/// # Errors
///
/// [`ProductRefusal`] when the subject does not admit, a state does not
/// expand or step, the event has no monitor, `max_states` denies an initial
/// state, or another budget or the cancellation ends the build (FR-196,
/// FR-203).
#[implements(
    "FR-196-AC-1",
    "FR-196-AC-2",
    "FR-196-AC-3",
    "FR-196-AC-4",
    "FR-196-AC-5",
    "FR-196-AC-7",
    "FR-196-AC-8",
    "FR-196-AC-9",
    "FR-196-AC-11",
    "FR-196-AC-12",
    "FR-196-AC-13"
)]
#[implements("FR-203-AC-29")]
pub fn build_product<'i, N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    item: &'i ItemExec<'i>,
    cancel: &Cancel,
    operations: N,
) -> Result<ProbBuild, ProductRefusal> {
    build_retaining_monitor_in_scope(request, item, cancel, operations).map(|(build, _)| build)
}

/// Build a timed product through the region construction for route comparisons.
#[cfg(feature = "test-support")]
pub fn build_product_with_region_route<'i, N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    item: &'i ItemExec<'i>,
    cancel: &Cancel,
    operations: N,
) -> Result<ProbBuild, ProductRefusal> {
    match build_configured(request, item, cancel, None, Some(true), operations) {
        Ok((build, _)) => Ok(build),
        Err(BudgetedProductError::Product(error)) => Err(error),
        Err(BudgetedProductError::Key(_)) => Err(crate::exact_probabilistic::product_fault(
            "legacy-builder-does-not-use-key-admission",
        )),
    }
}

/// Retain the reached semantic owner for certificate key projection. The
/// monitor cache moves once after exploration, never once per product node.
/// The build spends the item's one state and edge visit count, so a later
/// reading of the same item spends only what the build left (FR-203).
#[implements("FR-203-AC-29")]
pub fn build_retaining_monitor_in_scope<'i, N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    item: &'i ItemExec<'i>,
    cancel: &Cancel,
    operations: N,
) -> Result<(ProbBuild, Option<Monitor<PropertyAutomaton>>), ProductRefusal> {
    match build_configured(request, item, cancel, None, None, operations) {
        Ok(result) => Ok(result),
        Err(BudgetedProductError::Product(error)) => Err(error),
        Err(BudgetedProductError::Key(_)) => Err(crate::exact_probabilistic::product_fault(
            "legacy-builder-does-not-use-key-admission",
        )),
    }
}

/// [`build_retaining_monitor_in_scope`] over a route the caller has already
/// read (`region`), so that the time-lock search runs once per claim.
#[implements("FR-203-AC-29")]
pub fn build_retaining_monitor_routed<'i, N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    item: &'i ItemExec<'i>,
    region: bool,
    cancel: &Cancel,
    operations: N,
) -> Result<(ProbBuild, Option<Monitor<PropertyAutomaton>>), ProductRefusal> {
    match build_configured(request, item, cancel, None, Some(region), operations) {
        Ok(result) => Ok(result),
        Err(BudgetedProductError::Product(error)) => Err(error),
        Err(BudgetedProductError::Key(_)) => Err(crate::exact_probabilistic::product_fault(
            "legacy-builder-does-not-use-key-admission",
        )),
    }
}

test_support_public!(
    pub,
    /// One qualified build's original product failure or identity-owner stop.
    #[doc(hidden)]
    #[derive(Debug, thiserror::Error)]
    enum BudgetedProductError {
        /// Existing product admission/evaluation semantics.
        #[error(transparent)]
        Product(#[from] ProductRefusal),
        /// Raw identity failure, with a denied caller cause held by its budget.
        #[error(transparent)]
        Key(#[from] Box<ModelKeyError>),
    }
);

struct KeyPolicy {
    identity: IdentityLimits,
}

/// Retain the semantic monitor while every key is built under the item's
/// bounds and builder storage.
#[implements("FR-203-AC-29")]
pub fn build_retaining_monitor_with_budget_in_scope<'i, N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    identity: IdentityLimits,
    item: &'i ItemExec<'i>,
    cancel: &Cancel,
    operations: N,
) -> Result<(ProbBuild, Option<Monitor<PropertyAutomaton>>), BudgetedProductError> {
    let policy = KeyPolicy { identity };
    build_configured(request, item, cancel, Some(&policy), None, operations)
}

/// Exercise the production budgeted builder without changing public requests.
#[cfg(feature = "test-support")]
pub fn build_product_with_key_budget<'i, N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    identity: IdentityLimits,
    item: &'i ItemExec<'i>,
    cancel: &Cancel,
    operations: N,
) -> Result<ProbBuild, BudgetedProductError> {
    build_retaining_monitor_with_budget_in_scope(request, identity, item, cancel, operations)
        .map(|(build, _)| build)
}

/// Admit `simulation` under the item's bounds and visit count.
///
/// # Errors
///
/// [`ProductRefusal`] when the cancellation is tripped, the subject does not
/// admit, or the allowance cannot pay a reading admission makes.
pub fn admit_in_scope<'a>(
    simulation: ModelSimulationRequest<'a>,
    item: &ItemExec<'_>,
    cancel: &Cancel,
) -> Result<ModelSystem<'a>, ProductRefusal> {
    // The exclusive context borrow ends before a stop is recorded.
    let admitted = ModelSystem::new_probability(simulation, &mut item.ctx_mut());
    admitted.map_err(|failure| {
        if let Some(cause) = cancel.tripped() {
            return ProductRefusal::Stopped(ProductStop::Cancelled(cause));
        }
        match failure {
            fsl_eval::simulation::model::ProbabilityAdmissionFailure::NativeConstruction(stop) => {
                ProductRefusal::expansion(stop)
            }
            fsl_eval::simulation::model::ProbabilityAdmissionFailure::Admission(
                AdmissionFailure::Stopped(stop),
            ) => kernel_failure_refusal(item, stop),
            fsl_eval::simulation::model::ProbabilityAdmissionFailure::Admission(
                AdmissionFailure::Recorded(record),
            ) => kernel_stop_refusal(record),
            fsl_eval::simulation::model::ProbabilityAdmissionFailure::Admission(failure) => {
                ProductRefusal::admission(failure)
            }
            fsl_eval::simulation::model::ProbabilityAdmissionFailure::Evaluation(stop) => {
                kernel_stop_refusal(stop)
            }
        }
    })
}

/// A kernel stop raised in the item as the build's stop. A semantic refusal or
/// a physical failure is no stop, so the operation that raised it was not
/// defined.
pub(super) fn kernel_stop_refusal(stop: fsl_foundation::stop_record::StopRecord) -> ProductRefusal {
    ProductRefusal::Stopped(ProductStop::Record(Box::new(stop)))
}

/// Project a raw kernel error at the operation boundary that observed it.
/// Allocation and semantic failures remain faults because they have no stop
/// record in the kernel's common vocabulary.
pub(super) fn kernel_failure_refusal(
    item: &ItemExec<'_>,
    stop: filament_exact::Stop,
) -> ProductRefusal {
    match item.stop_record(stop) {
        Ok(record) => ProductRefusal::Stopped(ProductStop::Record(record)),
        Err(filament_exact::NotAStop(_)) => {
            crate::exact_probabilistic::product_fault("kernel-failure-is-a-stop")
        }
    }
}

/// An owned copy of a scheduled identity, for a refusal that carries it by
/// value.
pub(super) fn copy_identity(
    item: &ItemExec<'_>,
    identity: &ScheduledIdentity,
) -> Result<ScheduledIdentity, ProductRefusal> {
    let mut arguments = Vec::new();
    arguments
        .try_reserve_exact(identity.arguments.len())
        .map_err(|_| crate::exact_probabilistic::product_fault("identity-arguments-allocate"))?;
    for argument in &identity.arguments {
        arguments.push(item.kernel(argument.checked_copy(item.bounds()))?);
    }
    Ok(ScheduledIdentity {
        operation: identity.operation.clone(),
        receiver: identity.receiver.clone(),
        arguments,
    })
}

mod funded_timed;
use funded_timed::build_configured;

fn plan_refusal(
    fault_: PlanFault,
    claim: Option<&OccurrenceKey>,
    member: Option<fsl_semantics::check::ClaimMemberPath>,
    item: &ItemExec<'_>,
) -> ProductRefusal {
    match fault_ {
        PlanFault::Automaton(error) => automaton_refusal(error),
        PlanFault::TimedFormShape { span } => ProductRefusal::TimedFormShape {
            span,
            claim: claim.cloned(),
            member,
        },
        PlanFault::Measure(fsl_eval::probabilistic::MeasureError::Undefined(cause)) => {
            ProductRefusal::predicate_refused(
                fsl_eval::simulation::model::ClauseOutcome::KernelUndefined(*cause),
            )
        }
        PlanFault::Measure(fsl_eval::probabilistic::MeasureError::Stopped(stop)) => {
            kernel_failure_refusal(item, *stop)
        }
        PlanFault::Broken(invariant)
        | PlanFault::Measure(fsl_eval::probabilistic::MeasureError::Broken(invariant)) => {
            crate::exact_probabilistic::product_fault(invariant)
        }
    }
}

/// An automaton that reached its state limit is a budget; any other refusal
/// is the event's.
pub fn automaton_refusal(error: AutomatonError) -> ProductRefusal {
    match error {
        AutomatonError::StateLimit { limit } => ProductRefusal::Stopped(ProductStop::Limit {
            limit: ModelCheckLimit::ExactProbMaxAutomatonStates,
            value: limit,
        }),
        AutomatonError::Cancelled(cause) => ProductRefusal::Stopped(ProductStop::Cancelled(cause)),
        other => ProductRefusal::Translation(other),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        lower_completion, plan_refusal, Node, OmittedEdge, PlanFault, Product, ProductRefusal,
        ProductStateStore,
    };
    use crate::exact_probabilistic::item::fixture;
    use crate::exact_probabilistic::{
        ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction, ProductKind,
    };
    use ix_trace_rs::trace;

    /// FR-204-AC-4 (TC-639): the exact planner keeps the timed form refusal's source span.
    #[ix_trace_rs::trace("TC-639", "FR-204-AC-4")]
    #[test]
    fn timed_form_shape_preserves_its_span() {
        let item = fixture::item();
        let span = fsl_foundation::Span { start: 12, end: 34 };
        let ProductRefusal::TimedFormShape { span: actual, .. } =
            plan_refusal(PlanFault::TimedFormShape { span }, None, None, &item)
        else {
            panic!("a timed form shape refusal");
        };

        assert_eq!(actual, span);

        // The plan path carries the selected claim's identity.
        let key = filament_semantic_value::provenance::OccurrenceKey::generated(
            fixture::node_key(&item, "k"),
            item.bounds(),
            item.storage(),
        )
        .expect("a valid key");
        let ProductRefusal::TimedFormShape { claim, .. } =
            plan_refusal(PlanFault::TimedFormShape { span }, Some(&key), None, &item)
        else {
            panic!("a timed form shape refusal");
        };
        assert_eq!(claim, Some(key));
    }

    #[test]
    #[trace("FR-196-AC-1")]
    fn untimed_store_keeps_the_original_node_slot_charge() {
        let store = Product::default();
        assert_eq!(
            ProductStateStore::reserved_bytes_per_state(&store),
            std::mem::size_of::<Node>()
        );
    }

    #[trace("FSpec-FR-412-AC-5")]
    #[test]
    fn partial_completion_preserves_omitted_successor_mass() {
        let key = |model| ProbKey {
            binding: None,
            activation_binding: None,
            model: vec![model],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
        };
        let item = fixture::item();
        let half = item.small(1, 2).unwrap();
        let zero = item.zero().unwrap();
        let one = item.one().unwrap();
        let no_rewards = item.boxed(Vec::new()).unwrap();
        let edge = |from, probability| ProbEdge {
            from: ProbStateId(from),
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            to: ProbStateId(1),
            probability,
            elapsed: zero.clone(),
            rewards: no_rewards.clone(),
        };
        let product = ProbProduct {
            states: vec![key(0), key(1)],
            kind: ProductKind::Dtmc,
            edges: vec![edge(0, half.clone()), edge(1, one.clone())],
            initial: vec![(0, None, ProbStateId(0))],
            decided: Vec::new(),
            labels: vec![vec![false], vec![true]],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let omitted = OmittedEdge {
            kept_before: 1,
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            probability: half,
            rewards: no_rewards.clone(),
            elapsed: zero.clone(),
        };
        let completed = lower_completion(&product, vec![(0, omitted)], &[], &item)
            .expect("the completion does not stop");
        // `outgoing` reads the row, so it holds only when the omitted edge
        // stands before state 1's edge.
        let source_mass = completed
            .outgoing(ProbStateId(0))
            .iter()
            .fold(zero.clone(), |mass, edge| {
                item.add(&mass, &edge.probability).unwrap()
            });
        assert_eq!(source_mass, one);
        assert_eq!(completed.states.len(), 3);
        assert_eq!(completed.labels[2], vec![false]);
        assert_eq!(completed.edges[1].to, ProbStateId(2));
        assert_eq!(completed.edges[2].from, ProbStateId(1));
        assert_eq!(completed.edges.len(), 4);
    }

    /// The error types the exact build returns directly as `Err` stay under
    /// clippy's `result_large_err` default threshold of 128 bytes, so a large
    /// payload is boxed at its variant and not paid for by every `Result`.
    #[test]
    fn returned_error_types_stay_under_the_large_err_threshold() {
        use std::mem::size_of;

        for (name, bytes) in [
            ("ProductRefusal", size_of::<ProductRefusal>()),
            (
                "BudgetedProductError",
                size_of::<super::BudgetedProductError>(),
            ),
            ("build::Halt", size_of::<super::Halt>()),
            ("SweptStop", size_of::<super::SweptStop>()),
            ("digital::Halt", super::super::digital::HALT_BYTES),
        ] {
            assert!(
                bytes < 128,
                "{name} is {bytes} bytes; box the payload of its widest variant"
            );
        }
    }
}

/// Why the exploration ended before it was exhausted.
enum Halt {
    Refusal(ProductRefusal),
    /// The plan's fault, read as a refusal once the item is at hand.
    Plan(PlanFault),
    Key(Box<ModelKeyError>),
    Undefined(Box<UndefinedPath>),
}

impl From<ProductRefusal> for Halt {
    fn from(refusal: ProductRefusal) -> Self {
        Self::Refusal(refusal)
    }
}

impl From<PlanFault> for Halt {
    fn from(fault: PlanFault) -> Self {
        Self::Plan(fault)
    }
}

type Step<T> = Result<T, Halt>;

/// What a draw with several post-states awaits: the post-states in canonical
/// order, and the step's rewards.
struct Resolution {
    successors: Vec<ModelSimState>,
    rewards: Rewards,
}

/// One discovered product state.
struct Node {
    key: ProbKey,
    model: ModelSimState,
    /// The truth of the claim's predicates at the model state.
    truths: Vec<bool>,
    /// The state it was first reached from, and the model step that reached
    /// it: none for a resolution, which is no model step.
    parent: Option<(usize, Option<TraceStep>)>,
    /// The subject initial state that first discovered this node.
    initial: u32,
    /// Set at an intermediate state.
    resolution: Option<Resolution>,
}

/// The label of one retained product edge: everything of a [`ProbEdge`] but
/// its endpoints, which the graph holds.
struct EdgeLabel {
    choice: ProductAction,
    action: Option<Sid>,
    draw: Option<Values>,
    probability: Q,
    elapsed: Q,
    rewards: Rewards,
}

/// The discovered product states and edges, held in `model_check`'s retained
/// graph (FR-196: untimed EN-5 reuses its edge retention). Only the node and
/// edge store is shared: discovery order, the `ProbKey` index, interning and
/// admission stay with the [`Builder`], because the shared breadth-first loop
/// orders successors differently. Nodes are numbered in discovery order and
/// keep their EN-5 payload (initial index, first-discovery parent, resolution);
/// the graph's own `initial`, `parent` and key fields are not used.
struct Product(RetainedGraph<Node, EdgeLabel, (), ()>);

impl Default for Product {
    fn default() -> Self {
        Self(RetainedGraph::store())
    }
}

impl Product {
    fn len(&self) -> usize {
        self.0.state_count()
    }

    fn edge_count(&self) -> usize {
        self.0.edge_count()
    }

    fn id(&self, index: usize) -> ProductStateId {
        self.0
            .id_at(index)
            .expect("product graph indices name retained states")
    }

    fn iter(&self) -> impl Iterator<Item = &Node> {
        (0..self.len()).map(|index| {
            self.0
                .payload(self.id(index))
                .expect("product graph indices name retained states")
        })
    }

    fn push(&mut self, node: Node) {
        self.0.push_state(node, ());
    }

    fn push_edge(&mut self, from: usize, to: usize, label: EdgeLabel) {
        self.0
            .push_edge(self.id(from), self.id(to), label)
            .expect("product edges reference retained states");
    }

    /// The states' keys and the edges, moving both out of the graph.
    fn finish(self) -> (Vec<ProbKey>, Vec<ProbEdge>) {
        let (nodes, edges) = self.0.into_store();
        let states = nodes.into_iter().map(|node| node.key).collect();
        let edges = edges
            .into_iter()
            .map(|(from, to, label)| ProbEdge {
                from: ProbStateId(from.index()),
                choice: label.choice,
                action: label.action,
                draw: label.draw,
                to: ProbStateId(to.index()),
                probability: label.probability,
                elapsed: label.elapsed,
                rewards: label.rewards,
            })
            .collect();
        (states, edges)
    }
}

impl std::ops::Index<usize> for Product {
    type Output = Node;

    fn index(&self, index: usize) -> &Node {
        self.0
            .payload(self.id(index))
            .expect("product graph indices name retained states")
    }
}

impl std::ops::IndexMut<usize> for Product {
    fn index_mut(&mut self, index: usize) -> &mut Node {
        let id = self.id(index);
        self.0
            .payload_mut(id)
            .expect("product graph indices name retained states")
    }
}

impl ProductStateStore<Node> for Product {
    fn state_count(&self) -> usize {
        self.len()
    }

    fn push_state(&mut self, node: Node) {
        self.push(node);
    }

    fn reserved_bytes_per_state(&self) -> usize {
        std::mem::size_of::<Node>()
    }
}

/// A target of a model step, before it is a product state.
struct Target {
    key: ProbKey,
    /// What numbering the key reads. None when `max_states` denied the key a
    /// slot, so that no representation of it is constructed (FR-203-AC-14).
    state: Option<TargetState>,
}

impl Target {
    /// Count the planned edge to this target, if the product keeps it.
    fn observe_edge(&self) {
        if self.state.is_some() {
            super::observe_edge_construction();
        }
    }
}

/// An admitted target's model state and control reading.
struct TargetState {
    model: ModelSimState,
    truths: Vec<bool>,
    /// Set for an intermediate state.
    resolution: Option<Resolution>,
}

/// Only the control and key needed to decide target admission.
struct Arrival {
    key: ProbKey,
    truths: Vec<bool>,
}

/// An edge of the state being expanded, before its target is numbered.
struct Planned {
    choice: ProductAction,
    action: Option<Sid>,
    draw: Option<Values>,
    target: Target,
    probability: Q,
    rewards: Rewards,
    /// The model step the edge takes.
    step: Option<TraceStep>,
}

/// The solver edge for a successor omitted from partial exploration.
pub(super) struct OmittedEdge {
    /// How many edges the product held when this one was omitted: its place
    /// in exploration order.
    pub(super) kept_before: usize,
    pub(super) choice: ProductAction,
    pub(super) action: Option<Sid>,
    pub(super) draw: Option<Values>,
    pub(super) probability: Q,
    pub(super) rewards: Rewards,
    pub(super) elapsed: Q,
}

/// The step retained during exploration. Its complete product target is
/// filled from the discovered path when an undefined read is reported.
#[derive(Clone)]
struct TraceStep {
    action: Option<Sid>,
    draw: Option<Values>,
    probability: Q,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CandidateTargetMode {
    Continue,
    FirstRewardTarget,
    FirstMdpTarget,
}

struct Builder<'r, 'i, 'c, 'p> {
    system: &'r ModelSystem<'r>,
    key_policy: Option<&'p KeyPolicy>,
    // Qualified reward and eventual-MDP candidates stop at their first target.
    // Independent replay still admits the complete original source model.
    target_mode: CandidateTargetMode,
    workload: Option<&'r Workload>,
    kind: ProductKind,
    plan: Plan<'c>,
    /// The horizon of a bounded event: the last position it reads.
    event_horizon: Option<u64>,
    item: &'r ItemExec<'i>,
    reads: Reads<'c>,
    /// Each `over` binding, with the reference its predicates are read for.
    bindings: Vec<(Option<ModelInstance>, Option<ObjectReference>)>,
    max_states: usize,
    max_transitions: usize,
    nodes: Product,
    index: SourceMap<ProbKey, usize>,
    /// Distinct new keys already reserved by this expansion's planned edges.
    pending_keys: SourceSet<ProbKey>,
    /// The predicates' truths at a model state, by binding and state key.
    readings: BTreeMap<usize, BTreeMap<Vec<u8>, Vec<bool>>>,
    queue: VecDeque<usize>,
    fairness_operations: Vec<FairnessOperationIdentity>,
    fairness: Vec<filament_semantic_value::fairness::FairnessConstraint>,
    partial: bool,
    unique_draw_successors: bool,
    omitted: Vec<(usize, OmittedEdge)>,
    /// The builder storage the keyed product retains, leased from the item
    /// and released when the builder drops.
    key_lease: RefCell<Option<StorageLease>>,
    /// Separate custody for the materialized path when the product drops.
    path_lease: RefCell<Option<StorageLease>>,
}

/// One model state the sweep beyond decided control reached.
struct Swept {
    model: ModelSimState,
    parent: Option<usize>,
    step: Option<TraceStep>,
    /// The model steps from the decided node.
    depth: u64,
}

/// Why reading a swept state's steps stopped.
enum SweptStop {
    /// Its expansion found a contract conjunction with no value, at the state
    /// with this key. The contract is boxed to keep `SweptStop` small.
    Undefined(
        Box<fsl_eval::simulation::model::UndefinedContract>,
        StateKey,
    ),
    Halt(Halt),
}

impl From<Fail> for SweptStop {
    fn from(fail: Fail) -> Self {
        Self::Halt(fail.into())
    }
}

/// A predicate that has no value at a model state.
struct Hit {
    read: UndefinedRead,
    cause: UndefinedCause,
    state_key: Option<StateKey>,
}

/// Complete a solver-only copy with an absorbing least-value state. Each
/// omitted edge keeps its original probability and action, so rows are never
/// renormalized and each omitted successor contributes exactly its original
/// mass at the least continuation value.
#[implements("FR-1042-AC-25", "FSpec-FR-411-AC-8", "FSpec-FR-412-AC-5")]
#[implements("FR-1042-AC-11", "FR-201-AC-88")]
pub(super) fn lower_completion(
    product: &ProbProduct,
    omitted: Vec<(usize, OmittedEdge)>,
    observed_goals: &[usize],
    item: &ItemExec<'_>,
) -> Result<ProbProduct, Fail> {
    let mut completed = product.clone();
    if omitted.is_empty() && observed_goals.is_empty() {
        return Ok(completed);
    }
    let sink = completed.states.len();
    let mut key = completed.states[0].clone();
    key.model.extend_from_slice(b"partial-lower-sink");
    key.pending = None;
    key.certificate_state = None;
    key.monitor = match key.monitor {
        Some(MonitorState::Formula(_)) => Some(MonitorState::Formula(FormulaState::Decided(
            super::MonitorVerdict::Reject,
        ))),
        Some(MonitorState::Measure { .. }) => Some(MonitorState::Measure {
            remaining: 0,
            phase: fsl_eval::probabilistic::MeasurePhase::Complete,
        }),
        monitor => monitor,
    };
    let unbounded = key.monitor.is_none();
    completed.states.push(key);
    if !completed.labels.is_empty() {
        let width = completed.labels.first().map_or(0, Vec::len);
        completed.labels.push(vec![false; width]);
    }
    completed
        .decided
        .push((ProbStateId(sink), super::MonitorVerdict::Reject));
    let to_sink = |(from, edge): (usize, OmittedEdge)| ProbEdge {
        from: ProbStateId(from),
        choice: edge.choice,
        action: edge.action,
        draw: edge.draw,
        to: ProbStateId(sink),
        probability: edge.probability,
        elapsed: edge.elapsed,
        rewards: edge.rewards,
    };
    // Each omitted edge returns to its place in exploration order, so the
    // edges stay ordered by source and one choice's edges stay adjacent.
    let kept = std::mem::take(&mut completed.edges);
    let mut omitted = omitted.into_iter().peekable();
    let mut observed_goals = observed_goals.iter().peekable();
    for (position, mut edge) in kept.into_iter().enumerate() {
        while let Some(missing) = omitted.next_if(|(_, missing)| missing.kept_before <= position) {
            completed.edges.push(to_sink(missing));
        }
        if observed_goals
            .next_if(|index| **index == position)
            .is_some()
        {
            edge.to = ProbStateId(sink);
        }
        completed.edges.push(edge);
    }
    completed.edges.extend(omitted.map(to_sink));
    // An unbounded continuation needs its stutter to be a fair end component
    // when no source action is enabled. Bounded sinks already have decided
    // control and keep the acyclic representation used by backward induction.
    if unbounded {
        completed.edges.push(ProbEdge {
            from: ProbStateId(sink),
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            to: ProbStateId(sink),
            probability: item.one()?,
            elapsed: item.zero()?,
            rewards: item.boxed(Vec::new())?,
        });
    }
    Ok(completed)
}

impl Builder<'_, '_, '_, '_> {
    fn run(
        mut self,
    ) -> Result<(ProbBuild, Option<Monitor<PropertyAutomaton>>), BudgetedProductError> {
        match self.explore() {
            Ok(initial) => {
                let partial = self.partial;
                let unique_draw_successors = self.unique_draw_successors;
                let item = self.item;
                let omitted = std::mem::take(&mut self.omitted);
                let (product, monitor) = self.finish(initial);
                let build = if partial {
                    let lower_product = lower_completion(&product, omitted, &[], item)
                        .map_err(|fail| BudgetedProductError::Product(fail.into()))?;
                    ProbBuild::Partial {
                        product,
                        lower_product,
                        unique_draw_successors,
                    }
                } else {
                    ProbBuild::Built(product)
                };
                Ok((build, monitor))
            }
            Err(Halt::Refusal(refusal)) => Err(BudgetedProductError::Product(refusal)),
            Err(Halt::Plan(fault)) => Err(BudgetedProductError::Product(plan_refusal(
                fault, None, None, self.item,
            ))),
            Err(Halt::Key(error)) => Err(BudgetedProductError::Key(error)),
            Err(Halt::Undefined(mut path)) => {
                let monitor = match self.plan {
                    Plan::Formula(monitor) => Some(*monitor),
                    _ => None,
                };
                path._storage = self.path_lease.into_inner();
                Ok((ProbBuild::Undefined(Arc::new(*path)), monitor))
            }
        }
    }

    /// Number the initial states, then every state they reach, breadth
    /// first. Returns the initial states' handles.
    fn explore(&mut self) -> Step<Vec<(u32, Option<ModelInstance>, ProbStateId)>> {
        self.poll()?;
        let mut starts = Vec::new();
        let initial = self
            .system
            .try_initial(&mut self.item.ctx_mut())
            .map_err(ProductRefusal::expansion)?;
        for (position, state) in initial.into_iter().enumerate() {
            let at = u32::try_from(position)
                .map_err(|_| crate::exact_probabilistic::product_fault("initial-states-count"))?;
            for binding in 0..self.bindings.len() {
                let (model, read) = self.truths_with_model(&state, binding)?;
                let truths = match read {
                    Ok(truths) => truths,
                    Err(hit) => {
                        let (monitor, accumulator) = self.plan.initial_control(self.item)?;
                        let key = ProbKey {
                            binding: self.bindings[binding].0.clone(),
                            activation_binding: None,
                            model,
                            monitor,
                            accumulator,
                            pending: None,
                            certificate_state: None,
                        };
                        return Err(self.undefined(None, None, false, at, Cow::Owned(key), hit));
                    }
                };
                let (monitor, accumulator) = self.plan.start(&truths, self.item)?;
                let key = self.key_of(&state, binding, monitor, accumulator, None)?;
                self.admit_state(&key)?;
                super::observe_target_construction();
                let admitted = TargetState {
                    model: state.clone(),
                    truths,
                    resolution: None,
                };
                let id = self.intern(key, admitted, None, None, at)?;
                starts.push((at, self.bindings[binding].0.clone(), ProbStateId(id)));
            }
        }
        while let Some(at) = self.queue.pop_front() {
            self.poll()?;
            self.expand(at)?;
        }
        self.sweep()?;
        Ok(starts)
    }

    fn finish(
        self,
        initial: Vec<(u32, Option<ModelInstance>, ProbStateId)>,
    ) -> (ProbProduct, Option<Monitor<PropertyAutomaton>>) {
        let decided = self
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(index, node)| match node.key.monitor {
                Some(MonitorState::Formula(FormulaState::Decided(verdict))) => {
                    Some((ProbStateId(index), verdict))
                }
                _ if self.target_mode != CandidateTargetMode::Continue
                    && node.truths.first() == Some(&true) =>
                {
                    Some((ProbStateId(index), super::MonitorVerdict::Accept))
                }
                _ => None,
            })
            .collect();
        let labels = if matches!(self.plan, Plan::Labels) {
            self.nodes.iter().map(|node| node.truths.clone()).collect()
        } else {
            Vec::new()
        };
        let (states, edges) = self.nodes.finish();
        let monitor = match self.plan {
            Plan::Formula(monitor) => Some(*monitor),
            _ => None,
        };
        (
            ProbProduct {
                states,
                kind: self.kind,
                edges,
                initial,
                decided,
                labels,
                fairness_operations: self.fairness_operations,
                fairness: self.fairness,
            },
            monitor,
        )
    }

    fn poll(&self) -> Step<()> {
        self.item
            .poll()
            .map_err(|record| ProductRefusal::Stopped(ProductStop::Record(record)).into())
    }

    /// One state or edge visit of the item-wide count.
    fn visit(&self) -> Step<()> {
        self.item
            .visit()
            .map_err(|record| ProductRefusal::Stopped(ProductStop::Record(record)).into())
    }

    fn stopped(limit: ModelCheckLimit, value: usize) -> Halt {
        Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
            limit,
            value: u64::try_from(value).unwrap_or(u64::MAX),
        }))
    }

    fn key_bytes(&self, state: &ModelSimState) -> Step<Vec<u8>> {
        match self.key_policy {
            Some(policy) => self
                .system
                .state_key_bytes_with_budget(state, policy.identity, &self.item.ctx())
                .map_err(|error| Halt::Key(Box::new(error))),
            None => self
                .system
                .state_key(state, IdentityLimits::default(), &self.item.ctx())
                .map(|(bytes, _)| bytes)
                .map_err(|error| self.state_key_halt(error)),
        }
    }

    /// The halt of a failed state key: a stop stays a stop, and an encoding
    /// refusal is a fault of the build.
    fn state_key_halt(&self, error: StateKeyError) -> Halt {
        match error {
            StateKeyError::Stopped(stop) => {
                ProductRefusal::Stopped(ProductStop::Record(Box::new(stop))).into()
            }
            StateKeyError::Encoding(_) => {
                crate::exact_probabilistic::product_fault("state-key-encodes").into()
            }
            StateKeyError::NotAStop(stop) => {
                ProductRefusal::expansion(fsl_eval::simulation::ExpansionFailure::from_stop(stop.0))
                    .into()
            }
        }
    }

    /// Lease `bytes` more of the item's builder storage for the keyed
    /// product, held until the builder drops.
    fn reserve_key(&self, bytes: usize) -> Step<()> {
        self.reserve_bytes(&self.key_lease, bytes)
    }

    fn reserve_path(&self, bytes: usize) -> Step<()> {
        self.reserve_bytes(&self.path_lease, bytes)
    }

    fn reserve_bytes(&self, lease: &RefCell<Option<StorageLease>>, bytes: usize) -> Step<()> {
        if self.key_policy.is_none() {
            return Ok(());
        }
        let bytes = u64::try_from(bytes).unwrap_or(u64::MAX);
        let mut held = lease.borrow_mut();
        let grown = match held.as_mut() {
            Some(lease) => lease.resize(lease.bytes().saturating_add(bytes)),
            None => self.item.storage().reserve(bytes).map(|lease| {
                *held = Some(lease);
            }),
        };
        grown.map_err(|stop| self.item.fail(stop).into())
    }

    fn expansion_error(error: ModelKeyExpansionError) -> Halt {
        match error {
            ModelKeyExpansionError::Key(error) => Halt::Key(Box::new(error)),
            ModelKeyExpansionError::Expansion(stop) => ProductRefusal::expansion(stop).into(),
        }
    }

    /// Read predicate truths while returning the canonical model bytes used
    /// to cache them. Callers that also construct a product key can reuse the
    /// bytes rather than keying the same arrival a second time.
    fn truths_with_model(
        &mut self,
        state: &ModelSimState,
        binding: usize,
    ) -> Step<(Vec<u8>, Result<Vec<bool>, Hit>)> {
        let (model, state_key) = if self.key_policy.is_some() {
            (self.key_bytes(state)?, None)
        } else {
            let read = self
                .system
                .state_key(state, IdentityLimits::default(), &self.item.ctx());
            let (model, key) = read.map_err(|error| self.state_key_halt(error))?;
            (model, Some(key))
        };
        if let Some(known) = self
            .readings
            .get(&binding)
            .and_then(|by_model| by_model.get(model.as_slice()))
        {
            return Ok((model, Ok(known.clone())));
        }
        let over = self.bindings[binding].1.as_ref();
        let predicates: Vec<(&CheckedPredicate, Option<&ObjectReference>)> = self
            .reads
            .iter()
            .map(|(_, predicate)| (*predicate, over))
            .collect();
        let readings = self
            .system
            .state_predicates(state, &predicates, &mut self.item.ctx_mut());
        self.poll()?;
        let readings = readings.map_err(|stop| Halt::Refusal(ProductRefusal::expansion(stop)))?;
        let mut truths = Vec::with_capacity(readings.len());
        for ((read, _), reading) in self.reads.iter().zip(readings) {
            match reading {
                PredicateReading::True => truths.push(true),
                PredicateReading::False => truths.push(false),
                PredicateReading::Undefined { cause, .. } => {
                    return Ok((
                        model,
                        Err(Hit {
                            read: read.clone(),
                            cause,
                            state_key,
                        }),
                    ));
                }
                PredicateReading::Refused(outcome) => {
                    return Err(ProductRefusal::PredicateShared(outcome).into());
                }
            }
        }
        self.reserve_key(std::mem::size_of::<(Vec<u8>, Vec<bool>)>().saturating_add(truths.len()))?;
        self.readings
            .entry(binding)
            .or_default()
            .insert(model.clone(), truths.clone());
        Ok((model, Ok(truths)))
    }

    #[implements("FR-196-AC-6", "FR-196-AC-10")]
    fn key_of(
        &self,
        state: &ModelSimState,
        binding: usize,
        monitor: Option<MonitorState>,
        accumulator: Option<Accumulator>,
        pending: Option<Pending>,
    ) -> Step<ProbKey> {
        let model = self.key_bytes(state)?;
        Ok(self.key_from(model, binding, monitor, accumulator, pending))
    }

    /// The product key of the model state whose canonical bytes are `model`.
    fn key_from(
        &self,
        model: Vec<u8>,
        binding: usize,
        monitor: Option<MonitorState>,
        accumulator: Option<Accumulator>,
        pending: Option<Pending>,
    ) -> ProbKey {
        ProbKey {
            binding: self.bindings[binding].0.clone(),
            activation_binding: None,
            model,
            monitor,
            accumulator,
            pending,
            certificate_state: None,
        }
    }

    fn admit_state(&mut self, key: &ProbKey) -> Step<()> {
        match state_admission(
            self.index.contains(key),
            self.pending_keys.contains(key),
            ProductStateStore::state_count(&self.nodes),
            self.pending_keys.len(),
            self.max_states,
        ) {
            StateAdmission::Existing | StateAdmission::Pending => {}
            StateAdmission::AtLimit => {
                return Err(Self::stopped(
                    ModelCheckLimit::ExactProbMaxStates,
                    self.max_states,
                ));
            }
            StateAdmission::New => {
                self.pending_keys.insert_plain(key.clone(), ());
            }
        }
        Ok(())
    }

    fn admit_edge(&self, pending: usize) -> Step<()> {
        self.visit()?;
        if self.nodes.edge_count().saturating_add(pending) >= self.max_transitions {
            return Err(Self::stopped(
                ModelCheckLimit::ExactProbMaxTransitions,
                self.max_transitions,
            ));
        }
        Ok(())
    }

    fn target(&mut self, arrival: Arrival, model: &ModelSimState, pending: usize) -> Step<Target> {
        self.target_from(arrival, || model.clone(), pending)
    }

    /// Admit a target while transferring a newly produced model state into
    /// its prepared target record instead of cloning the state on every edge.
    fn target_owned(
        &mut self,
        arrival: Arrival,
        model: ModelSimState,
        pending: usize,
    ) -> Step<Target> {
        self.target_from(arrival, || model, pending)
    }

    fn target_from(
        &mut self,
        arrival: Arrival,
        model: impl FnOnce() -> ModelSimState,
        pending: usize,
    ) -> Step<Target> {
        self.admit_edge(pending)?;
        let state = self.admit_partial_state(&arrival.key)?.then(|| {
            super::observe_target_construction();
            TargetState {
                model: model(),
                truths: arrival.truths,
                resolution: None,
            }
        });
        Ok(Target {
            key: arrival.key,
            state,
        })
    }

    fn admit_partial_state(&mut self, key: &ProbKey) -> Step<bool> {
        match state_admission(
            self.index.contains(key),
            self.pending_keys.contains(key),
            ProductStateStore::state_count(&self.nodes),
            self.pending_keys.len(),
            self.max_states,
        ) {
            StateAdmission::Existing | StateAdmission::Pending => return Ok(true),
            StateAdmission::AtLimit => {
                self.partial = true;
                return Ok(false);
            }
            StateAdmission::New => {}
        }
        self.pending_keys.insert_plain(key.clone(), ());
        Ok(true)
    }

    /// Whether node `at` has decided control: it is never expanded for
    /// successors; [`Self::sweep`] reads what it reaches.
    fn is_decided(&self, at: usize) -> bool {
        let node = &self.nodes[at];
        node.key.monitor.is_some_and(MonitorState::is_decided)
            || (self.target_mode != CandidateTargetMode::Continue
                && node.truths.first() == Some(&true))
    }

    /// The state of `key`, numbered at its first discovery. A state with
    /// decided control is never expanded.
    fn intern(
        &mut self,
        key: ProbKey,
        target: TargetState,
        parent: Option<usize>,
        step: Option<TraceStep>,
        initial: u32,
    ) -> Step<usize> {
        if let Some(known) = self.index.get(&key) {
            return Ok(*known);
        }
        if ProductStateStore::state_count(&self.nodes) >= self.max_states {
            return Err(Self::stopped(
                ModelCheckLimit::ExactProbMaxStates,
                self.max_states,
            ));
        }
        self.visit()?;
        let id = ProductStateStore::state_count(&self.nodes);
        let initial = parent
            .map(|parent| self.nodes[parent].initial)
            .unwrap_or(initial);
        self.reserve_key(
            key.model
                .len()
                .saturating_add(std::mem::size_of::<ProbKey>())
                .saturating_add(ProductStateStore::reserved_bytes_per_state(&self.nodes))
                .saturating_add(std::mem::size_of::<usize>()),
        )?;
        self.index.insert_plain(key.clone(), id);
        self.pending_keys.remove_plain(&key);
        ProductStateStore::push_state(
            &mut self.nodes,
            Node {
                key,
                model: target.model,
                truths: target.truths,
                parent: parent.map(|parent| (parent, step)),
                initial,
                resolution: target.resolution,
            },
        );
        if !self.is_decided(id) {
            self.queue.push_back(id);
        }
        Ok(id)
    }

    /// Account for the three strings copied by an owned binding.
    fn path_binding_bytes(binding: Option<&ModelInstance>) -> usize {
        binding.map_or(0, |binding| {
            binding
                .key
                .len()
                .saturating_add(binding.population.package.len())
                .saturating_add(binding.population.node.len())
        })
    }

    /// Each boxed path key owns its model, bindings and pending identity.
    /// Exact amounts, scheduled identities and draws share their own leases.
    #[implements("FR-203-AC-33")]
    fn reserve_path_key(&self, key: &ProbKey, owned: bool) -> Step<()> {
        let payload_bytes = |bytes: &Vec<u8>| if owned { bytes.capacity() } else { bytes.len() };
        let pending_bytes = key
            .pending
            .as_ref()
            .map_or(0, |pending| payload_bytes(&pending.identity_bytes));
        self.reserve_path(
            std::mem::size_of::<ProbKey>()
                .saturating_add(payload_bytes(&key.model))
                .saturating_add(Self::path_binding_bytes(key.binding.as_ref()))
                .saturating_add(Self::path_binding_bytes(key.activation_binding.as_ref()))
                .saturating_add(pending_bytes),
        )
    }

    fn box_path_key(&self, key: ProbKey) -> Step<Box<ProbKey>> {
        self.reserve_path_key(&key, true)?;
        Ok(Box::new(key))
    }

    fn copy_path_key(&self, key: &ProbKey) -> Step<Box<ProbKey>> {
        self.reserve_path_key(key, false)?;
        Ok(Box::new(key.clone()))
    }

    /// Keep the separate fault identity charged for the whole path build.
    /// Model expansion issues an Arc of canonical bytes inside the StateKey
    /// allocation. A predicate or fraction fault can retain a new Vec directly.
    fn retain_fault_state_key(&self, state: Option<StateKey>, model: &[u8]) -> Step<StateKey> {
        if self.key_policy.is_none() {
            return Ok(state.unwrap_or_else(|| StateKey::from_canonical_bytes(model.to_vec())));
        }
        let bytes = match state.as_ref() {
            Some(existing) => {
                let layout = Layout::array::<u8>(existing.byte_len())
                    .map_err(|_| Halt::Key(Box::new(ModelKeyError::SizeOverflow)))?;
                Self::shared_allocation_bytes(layout)?
            }
            None => model.len(),
        };
        let storage = Self::shared_allocation_bytes(StateKey::storage_layout())?;
        self.reserve_path(storage.saturating_add(bytes))?;
        self.poll()?;
        Ok(state.unwrap_or_else(|| StateKey::from_owned_canonical_bytes(model.to_vec())))
    }

    fn shared_allocation_bytes(payload: Layout) -> Step<usize> {
        Layout::new::<[AtomicUsize; 2]>()
            .extend(payload)
            .map(|(layout, _)| layout.pad_to_align().size())
            .map_err(|_| Halt::Key(Box::new(ModelKeyError::SizeOverflow)))
    }

    /// The path to the state `hit` names: the steps to node `parent`, then
    /// `step`. A resolution has no step of its own: `resolved` is the model
    /// state it chose, which the path records on the draw step before it.
    fn undefined(
        &self,
        parent: Option<usize>,
        step: Option<&TraceStep>,
        resolved: bool,
        initial: u32,
        key: Cow<'_, ProbKey>,
        hit: Hit,
    ) -> Halt {
        self.try_undefined(parent, step, resolved, initial, key, hit)
            .map_or_else(std::convert::identity, Halt::Undefined)
    }

    /// [`Self::undefined`], or the stop of an exact operation on the way.
    #[implements("FR-196-AC-13")]
    fn try_undefined(
        &self,
        parent: Option<usize>,
        step: Option<&TraceStep>,
        resolved: bool,
        initial: u32,
        key: Cow<'_, ProbKey>,
        hit: Hit,
    ) -> Step<Box<UndefinedPath>> {
        self.poll()?;
        self.reserve_path(Self::shared_allocation_bytes(Layout::new::<UndefinedPath>())?)?;
        let key = match key {
            Cow::Borrowed(key) => self.copy_path_key(key)?,
            Cow::Owned(key) => self.box_path_key(key)?,
        };
        let state_key = self.retain_fault_state_key(hit.state_key, &key.model)?;
        self.reserve_path(Self::path_binding_bytes(key.binding.as_ref()))?;
        let mut steps: Vec<PathStep> = Vec::new();
        if let Some(step) = step {
            self.reserve_path(std::mem::size_of::<PathStep>())?;
            steps.push(PathStep {
                choice_source: if self.workload.is_none() {
                    parent
                        .map(|before| self.copy_path_key(&self.nodes[before].key))
                        .transpose()?
                } else {
                    None
                },
                choice: None,
                action: step.action.clone(),
                draw: step.draw.clone(),
                probability: step.probability.clone(),
                elapsed: self.item.zero()?,
                target: self.copy_path_key(&key)?,
                resolved: None,
            });
        }
        let mut chosen = resolved.then_some(key.as_ref());
        let mut cursor = parent;
        let mut initial = initial;
        let mut initial_key = None;
        while let Some(at) = cursor {
            self.poll()?;
            initial = self.nodes[at].initial;
            let Some((before, taken)) = &self.nodes[at].parent else {
                initial_key = Some(&self.nodes[at].key);
                break;
            };
            match taken {
                Some(taken) => {
                    self.reserve_path(std::mem::size_of::<PathStep>())?;
                    let resolution = chosen.take();
                    steps.push(PathStep {
                        choice_source: if self.workload.is_none() {
                            Some(self.copy_path_key(&self.nodes[*before].key)?)
                        } else {
                            None
                        },
                        choice: None,
                        action: taken.action.clone(),
                        draw: taken.draw.clone(),
                        probability: taken.probability.clone(),
                        elapsed: self.item.zero()?,
                        target: self.copy_path_key(resolution.unwrap_or(&self.nodes[at].key))?,
                        resolved: resolution
                            .map(|post| self.copy_path_key(post))
                            .transpose()?,
                    });
                }
                // The edge into `at` resolved a draw: `at` is the chosen
                // post-state.
                None => chosen = Some(&self.nodes[at].key),
            }
            cursor = Some(*before);
        }
        steps.reverse();
        let initial_key = self.copy_path_key(initial_key.unwrap_or(&key))?;
        let mut probability = self.item.one()?;
        for step in &steps {
            self.poll()?;
            probability = self.item.mul(&probability, &step.probability)?;
        }
        Ok(Box::new(UndefinedPath {
            initial,
            initial_key,
            binding: key.binding.clone(),
            position: u64::try_from(steps.len()).unwrap_or(u64::MAX),
            steps,
            probability,
            state_key,
            key,
            read: hit.read,
            cause: hit.cause,
            _storage: None,
        }))
    }

    fn binding_of(&self, at: usize) -> Step<usize> {
        self.bindings
            .iter()
            .position(|(instance, _)| *instance == self.nodes[at].key.binding)
            .ok_or_else(|| {
                crate::exact_probabilistic::product_fault("node-binding-is-a-binding").into()
            })
    }

    /// The state reached from node `at` by a model step to `post` with
    /// `rewards`, its control and amounts advanced once. `step` is the model
    /// step the path gains; a resolution gains none.
    fn advance(
        &mut self,
        at: usize,
        post: &ModelSimState,
        rewards: &[(Identifier, Value)],
        step: Option<&TraceStep>,
    ) -> Step<Arrival> {
        let binding = self.binding_of(at)?;
        let (model_bytes, truths) = match if self.plan.reads_post(self.nodes[at].key.monitor) {
            let (model, truths) = self.truths_with_model(post, binding)?;
            (Some(model), truths)
        } else {
            (None, Ok(Vec::new()))
        } {
            (model_bytes, Ok(truths)) => (model_bytes, truths),
            (Some(model_bytes), Err(hit)) => {
                let source = &self.nodes[at].key;
                let key = self.key_from(
                    model_bytes,
                    binding,
                    source.monitor,
                    source.accumulator.clone(),
                    None,
                );
                let resolved = step.is_none();
                return Err(self.undefined(
                    Some(at),
                    step,
                    resolved,
                    self.nodes[at].initial,
                    Cow::Owned(key),
                    hit,
                ));
            }
            (None, Err(_)) => {
                return Err(crate::exact_probabilistic::product_fault(
                    "unread-post-state-has-no-predicate-hit",
                )
                .into());
            }
        };
        let source = &self.nodes[at];
        let advanced = self.plan.step(
            source.key.monitor,
            source.key.accumulator.as_ref(),
            &source.truths,
            &truths,
            rewards,
            self.item,
        );
        let (monitor, accumulator) = match advanced {
            Ok(next) => next,
            Err(PlanFault::Measure(fsl_eval::probabilistic::MeasureError::Undefined(cause))) => {
                let cause = UndefinedCause::Kernel(*cause);
                let key = match model_bytes {
                    Some(model) => self.key_from(
                        model,
                        binding,
                        source.key.monitor,
                        source.key.accumulator.clone(),
                        None,
                    ),
                    None => self.key_of(
                        post,
                        binding,
                        source.key.monitor,
                        source.key.accumulator.clone(),
                        None,
                    )?,
                };
                let hit = Hit {
                    read: UndefinedRead::FractionValue,
                    cause,
                    state_key: None,
                };
                let resolved = step.is_none();
                return Err(self.undefined(
                    Some(at),
                    step,
                    resolved,
                    source.initial,
                    Cow::Owned(key),
                    hit,
                ));
            }
            Err(error) => return Err(error.into()),
        };
        let key = self.key_from(
            match model_bytes {
                Some(model) => model,
                None => self.key_bytes(post)?,
            },
            binding,
            monitor,
            accumulator,
            None,
        );
        Ok(Arrival { key, truths })
    }

    /// What a state whose expansion left its successors unknown halts the
    /// build with: an undefined contract conjunction refutes (ADR-018 UE-6)
    /// with the path to the state; only a refused one is undecided.
    #[implements("FR-196-AC-21")]
    fn undecided_successor(&self, at: usize, undecided: UndecidedSuccessor) -> Halt {
        // The replay of a bounded measure's undefined path (`measure.rs`)
        // does not yet read a contract site: that form stays undecided.
        let contract = undecided
            .undefined
            .clone()
            .filter(|_| !matches!(self.plan, Plan::Bounded(_)));
        let Some(contract) = contract else {
            return ProductRefusal::UndecidedSuccessor(Box::new(undecided)).into();
        };
        let node = &self.nodes[at];
        let hit = Hit {
            cause: contract.cause.clone(),
            state_key: Some(undecided.state),
            read: UndefinedRead::Contract(Box::new(contract)),
        };
        self.undefined(
            Some(at),
            None,
            false,
            node.initial,
            Cow::Borrowed(&node.key),
            hit,
        )
    }

    /// The number of model steps from an initial state to node `at`: its
    /// position in the claim's trace.
    fn position_of(&self, at: usize) -> u64 {
        let mut position = 0_u64;
        let mut cursor = at;
        while let Some((parent, taken)) = &self.nodes[cursor].parent {
            position += u64::from(taken.is_some());
            cursor = *parent;
        }
        position
    }

    /// The model states a state of decided control reaches, each read once for
    /// an undefined contract conjunction (ADR-018 UE-6, ADR-028 XV-8): a form
    /// that reads every position (an unbounded one, under admission) reads
    /// every reachable state, and a bounded event reads the states at the
    /// positions below its horizon. A decided node is never expanded, so the
    /// guard of a state beyond it is read here. The sweep adds no node or edge.
    /// After the first undefined contract, follow the sweep parents back to
    /// the decided node, keeping its control throughout the suffix. A refused
    /// contract changes nothing because the decided verdict never read it.
    /// A bounded measure has no contract replay
    /// yet and stays undecided.
    #[implements("FR-196-AC-21")]
    fn sweep(&mut self) -> Step<()> {
        let horizon = match &self.plan {
            Plan::Labels if self.key_policy.is_some() => None,
            Plan::Formula(_) => Some(self.event_horizon.ok_or_else(|| {
                Halt::from(crate::exact_probabilistic::product_fault(
                    "an-event-has-a-horizon",
                ))
            })?),
            _ => return Ok(()),
        };
        let roots: Vec<usize> = (0..self.nodes.len())
            .filter(|at| {
                self.is_decided(*at)
                    && self.nodes[*at].resolution.is_none()
                    && horizon.is_none_or(|horizon| self.position_of(*at) < horizon)
            })
            .collect();
        if roots.is_empty() {
            return Ok(());
        }
        // The model states read, with the lowest trace position each was read
        // at: a state read at a position is read to the horizon from there, so
        // only a nearer position reads it again. An unbounded form reads every
        // state once, those a node expanded already included.
        let mut visited: BTreeMap<Vec<u8>, u64> = BTreeMap::new();
        if horizon.is_none() {
            for at in 0..self.nodes.len() {
                if !self.is_decided(at) {
                    visited.insert(self.nodes[at].key.model.clone(), 0);
                }
            }
        }
        for root in roots {
            let first = self.position_of(root);
            let root_bytes = self.nodes[root].key.model.clone();
            if !self.admit_swept(&mut visited, &root_bytes, first)? {
                continue;
            }
            let mut swept = vec![Swept {
                model: self.nodes[root].model.clone(),
                parent: None,
                step: None,
                depth: 0,
            }];
            let mut next = 0;
            while next < swept.len() {
                self.poll()?;
                if horizon.is_some_and(|horizon| first + swept[next].depth >= horizon) {
                    next += 1;
                    continue;
                }
                let model = swept[next].model.clone();
                match self.swept_steps(&model) {
                    Ok(steps) => {
                        let depth = swept[next].depth + 1;
                        for (taken, post) in steps {
                            let bytes = self.key_bytes(&post)?;
                            if !self.admit_swept(&mut visited, &bytes, first + depth)? {
                                continue;
                            }
                            swept.push(Swept {
                                model: post,
                                parent: Some(next),
                                step: Some(taken),
                                depth,
                            });
                        }
                    }
                    Err(SweptStop::Undefined(contract, state)) => {
                        return Err(self.swept_path(root, &swept, next, *contract, state));
                    }
                    Err(SweptStop::Halt(halt)) => return Err(halt),
                }
                next += 1;
            }
        }
        Ok(())
    }

    /// The undefined path to the contract conjunction found at swept state
    /// `last`: the path to decided node `root`, then the model steps the
    /// sweep took, which carry the decided control unchanged.
    fn swept_path(
        &self,
        root: usize,
        swept: &[Swept],
        last: usize,
        contract: fsl_eval::simulation::model::UndefinedContract,
        state: StateKey,
    ) -> Halt {
        self.try_swept_path(root, swept, last, contract, state)
            .map_or_else(std::convert::identity, Halt::Undefined)
    }

    /// [`Self::swept_path`], or the stop of an exact operation on the way.
    #[implements("FR-196-AC-21")]
    #[implements("FR-196-AC-13")]
    fn try_swept_path(
        &self,
        root: usize,
        swept: &[Swept],
        last: usize,
        contract: fsl_eval::simulation::model::UndefinedContract,
        state: StateKey,
    ) -> Step<Box<UndefinedPath>> {
        let node = &self.nodes[root];
        // The sweep has already selected a single parent at each depth. Only
        // encode that chain, under the original identity limit, without
        // expanding a successor or evaluating a predicate again.
        let binding = self.binding_of(root)?;
        let key_at = |index: usize| {
            self.key_of(
                &swept[index].model,
                binding,
                node.key.monitor,
                node.key.accumulator.clone(),
                None,
            )
        };
        let last_key = key_at(last)?;
        let hit = Hit {
            cause: contract.cause.clone(),
            state_key: Some(state),
            read: UndefinedRead::Contract(Box::new(contract)),
        };
        let mut path = self.try_undefined(
            Some(root),
            None,
            false,
            node.initial,
            Cow::Owned(last_key),
            hit,
        )?;
        let mut trail = Vec::new();
        let mut cursor = last;
        while let (Some(parent), Some(taken)) = (swept[cursor].parent, &swept[cursor].step) {
            self.poll()?;
            self.reserve_path(std::mem::size_of::<PathStep>())?;
            let target = if cursor == last {
                self.copy_path_key(&path.key)?
            } else {
                self.box_path_key(key_at(cursor)?)?
            };
            let taken = taken.clone();
            let choice_source = if self.workload.is_none() {
                Some(self.box_path_key(key_at(parent)?)?)
            } else {
                None
            };
            trail.push(PathStep {
                choice_source,
                choice: None,
                action: taken.action,
                draw: taken.draw,
                probability: taken.probability,
                elapsed: self.item.zero()?,
                target,
                resolved: None,
            });
            cursor = parent;
        }
        trail.reverse();
        for step in trail {
            self.poll()?;
            path.probability = self.item.mul(&path.probability, &step.probability)?;
            path.steps.push(step);
        }
        path.position = u64::try_from(path.steps.len()).unwrap_or(u64::MAX);
        Ok(path)
    }

    /// Whether the model state `bytes` is new to the sweep, counted against
    /// the state limit like a product state.
    fn admit_swept(
        &mut self,
        visited: &mut BTreeMap<Vec<u8>, u64>,
        bytes: &[u8],
        position: u64,
    ) -> Step<bool> {
        if let Some(known) = visited.get_mut(bytes) {
            if *known <= position {
                return Ok(false);
            }
            *known = position;
            return Ok(true);
        }
        if visited.len() >= self.max_states {
            return Err(Self::stopped(
                ModelCheckLimit::ExactProbMaxStates,
                self.max_states,
            ));
        }
        self.reserve_key(bytes.len().saturating_add(std::mem::size_of::<Vec<u8>>()))?;
        visited.insert(bytes.to_vec(), position);
        Ok(true)
    }

    /// The model steps out of `model` with their post-states, or the
    /// undefined contract conjunction its expansion found.
    fn swept_steps(
        &mut self,
        model: &ModelSimState,
    ) -> Result<Vec<(TraceStep, ModelSimState)>, SweptStop> {
        let mut steps = Vec::new();
        match self.kind {
            ProductKind::Dtmc => {
                let workload = self.workload.ok_or_else(|| {
                    SweptStop::Halt(
                        crate::exact_probabilistic::product_fault("a-dtmc-has-a-workload").into(),
                    )
                })?;
                let result = match self.key_policy {
                    Some(policy) => self
                        .system
                        .weighted_steps_with_budget(
                            model,
                            workload,
                            policy.identity,
                            &mut self.item.ctx_mut(),
                        )
                        .map_err(Self::expansion_error),
                    None => self
                        .system
                        .weighted_steps(model, workload, &mut self.item.ctx_mut())
                        .map_err(|stop| Halt::Refusal(ProductRefusal::expansion(stop))),
                };
                self.poll().map_err(SweptStop::Halt)?;
                match result.map_err(SweptStop::Halt)? {
                    Ok(weighted) => {
                        for step in weighted {
                            if let Some(identity) = step.identity {
                                let taken = TraceStep {
                                    action: Some(self.item.boxed(identity)?),
                                    draw: Some(self.item.boxed(step.random)?),
                                    probability: self.item.q(step.probability)?,
                                };
                                steps.push((taken, step.post));
                            }
                        }
                    }
                    Err(Unsteppable::UndecidedSuccessor(undecided)) => {
                        if let Some(contract) = undecided.undefined {
                            return Err(SweptStop::Undefined(Box::new(contract), undecided.state));
                        }
                    }
                    Err(Unsteppable::NotMarkov(_)) => {}
                }
            }
            ProductKind::Mdp => {
                let result = match self.key_policy {
                    Some(policy) => self
                        .system
                        .actions_with_budget(model, policy.identity, &mut self.item.ctx_mut())
                        .map_err(Self::expansion_error),
                    None => self
                        .system
                        .actions(model, &mut self.item.ctx_mut())
                        .map_err(|stop| Halt::Refusal(ProductRefusal::expansion(stop))),
                };
                self.poll().map_err(SweptStop::Halt)?;
                match result.map_err(SweptStop::Halt)? {
                    Ok(actions) => {
                        for action in actions {
                            let identity = self.item.boxed(action.identity)?;
                            for draw in action.draws {
                                let random = self.item.boxed(draw.random)?;
                                let probability = self.item.q(draw.probability)?;
                                for (_, post) in draw.successors {
                                    steps.push((
                                        TraceStep {
                                            action: Some(identity.clone()),
                                            draw: Some(random.clone()),
                                            probability: probability.clone(),
                                        },
                                        post,
                                    ));
                                }
                            }
                        }
                    }
                    Err(undecided) => {
                        if let Some(contract) = undecided.undefined {
                            return Err(SweptStop::Undefined(Box::new(contract), undecided.state));
                        }
                    }
                }
            }
        }
        Ok(steps)
    }

    fn expand(&mut self, at: usize) -> Step<()> {
        self.pending_keys.clear_plain();
        // A full transition prefix never constructs another successor relation.
        self.admit_edge(0)?;
        let planned = match self.nodes[at].resolution.take() {
            Some(resolution) => self.resolve(at, &resolution)?,
            None => {
                let model = self.nodes[at].model.clone();
                match self.kind {
                    ProductKind::Dtmc => self.weighted(at, &model)?,
                    ProductKind::Mdp => self.choices(at, &model)?,
                }
            }
        };
        let zero = self.item.zero()?;
        for edge in planned {
            let Some(target) = edge.target.state else {
                let probability = edge.probability.retain(self.item)?;
                self.partial = true;
                self.omitted.push((
                    at,
                    OmittedEdge {
                        kept_before: self.nodes.edge_count(),
                        choice: edge.choice,
                        action: edge.action,
                        draw: edge.draw,
                        probability,
                        rewards: edge.rewards,
                        elapsed: zero.clone(),
                    },
                ));
                continue;
            };
            if self.nodes.edge_count() >= self.max_transitions {
                return Err(Self::stopped(
                    ModelCheckLimit::ExactProbMaxTransitions,
                    self.max_transitions,
                ));
            }
            let probability = edge.probability.retain(self.item)?;
            let initial = self.nodes[at].initial;
            let to = self.intern(edge.target.key, target, Some(at), edge.step, initial)?;
            self.nodes.push_edge(
                at,
                to,
                EdgeLabel {
                    choice: edge.choice,
                    action: edge.action,
                    draw: edge.draw,
                    probability,
                    elapsed: zero.clone(),
                    rewards: edge.rewards,
                },
            );
        }
        Ok(())
    }

    /// The edges out of an intermediate state: each post-state of the draw,
    /// with probability 1.
    fn resolve(&mut self, at: usize, resolution: &Resolution) -> Step<Vec<Planned>> {
        let mut planned = Vec::new();
        let one = self.item.one()?;
        for post in &resolution.successors {
            self.admit_edge(planned.len())?;
            let arrival = self.advance(at, post, &resolution.rewards, None)?;
            let target = self.target(arrival, post, planned.len())?;
            target.observe_edge();
            planned.push(Planned {
                choice: ProductAction::PostState(Box::new(target.key.clone())),
                action: None,
                draw: None,
                target,
                probability: one.clone(),
                rewards: self.zero_rewards()?,
                step: None,
            });
        }
        Ok(planned)
    }

    /// A DTMC state's edges: FR-187's weighted steps.
    fn weighted(&mut self, at: usize, model: &ModelSimState) -> Step<Vec<Planned>> {
        super::observe_relation_construction();
        let workload = self
            .workload
            .ok_or_else(|| crate::exact_probabilistic::product_fault("a-dtmc-has-a-workload"))?;
        let result = match self.key_policy {
            Some(policy) => self
                .system
                .weighted_steps_with_budget(
                    model,
                    workload,
                    policy.identity,
                    &mut self.item.ctx_mut(),
                )
                .map_err(Self::expansion_error),
            None => self
                .system
                .weighted_steps(model, workload, &mut self.item.ctx_mut())
                .map_err(|stop| Halt::Refusal(ProductRefusal::expansion(stop))),
        };
        self.poll()?;
        let steps = match result? {
            Ok(steps) => steps,
            Err(Unsteppable::NotMarkov(not_markov)) => {
                return Err(crate::exact_probabilistic::not_markov::not_markov(
                    self.system,
                    not_markov,
                    self.item,
                )
                .into());
            }
            Err(Unsteppable::UndecidedSuccessor(undecided)) => {
                return Err(self.undecided_successor(at, undecided));
            }
        };
        let mut planned = Vec::new();
        for step in steps {
            self.admit_edge(planned.len())?;
            let Some(identity) = step.identity else {
                let rewards = self.item.boxed(step.rewards)?;
                planned.push(self.terminal(at, model, rewards, planned.len())?);
                continue;
            };
            let identity = self.item.boxed(identity)?;
            let random = self.item.boxed(step.random)?;
            let probability = self.item.q(step.probability)?;
            let rewards = self.item.boxed(step.rewards)?;
            let taken = TraceStep {
                action: Some(identity.clone()),
                draw: Some(random.clone()),
                probability: probability.clone(),
            };
            let arrival = self.advance(at, &step.post, &rewards, Some(&taken))?;
            let target = self.target_owned(arrival, step.post, planned.len())?;
            target.observe_edge();
            planned.push(Planned {
                choice: ProductAction::Identity(identity.clone()),
                action: Some(identity),
                draw: Some(random),
                target,
                probability,
                rewards,
                step: Some(taken),
            });
        }
        Ok(planned)
    }

    /// An MDP state's edges: FR-187's actions, each draw an edge, or an
    /// intermediate state when it has several post-states (SCH-2).
    fn choices(&mut self, at: usize, model: &ModelSimState) -> Step<Vec<Planned>> {
        super::observe_relation_construction();
        let result = match self.key_policy {
            Some(policy) => self
                .system
                .actions_with_budget(model, policy.identity, &mut self.item.ctx_mut())
                .map_err(Self::expansion_error),
            None => self
                .system
                .actions(model, &mut self.item.ctx_mut())
                .map_err(|stop| Halt::Refusal(ProductRefusal::expansion(stop))),
        };
        self.poll()?;
        let actions = match result? {
            Ok(actions) => actions,
            Err(undecided) => {
                return Err(self.undecided_successor(at, undecided));
            }
        };
        if actions.is_empty() {
            let rewards = self.zero_rewards()?;
            return Ok(vec![self.terminal(at, model, rewards, 0)?]);
        }
        let mut planned = Vec::new();
        for action in actions {
            self.action(at, model, action, &mut planned)?;
        }
        Ok(planned)
    }

    /// The edges of one action of an MDP state.
    #[implements("FR-1042-AC-11", "FSpec-FR-411-AC-8")]
    fn action(
        &mut self,
        at: usize,
        model: &ModelSimState,
        action: Action,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let first = planned.len();
        let identity = self.item.boxed(action.identity)?;
        for draw in action.draws {
            let mut successors = draw.successors;
            match successors.len() {
                0 => {
                    let state = self.key_bytes(model)?;
                    let transition = copy_identity(self.item, &identity)?;
                    return Err(crate::exact_probabilistic::not_markov::not_markov(
                        self.system,
                        Box::new(NotMarkov {
                            state: fsl_eval::simulation::StateKey::from_canonical_bytes(state),
                            transition,
                            drawn_transition: draw.transition,
                            random: draw.random,
                            post_states: 0,
                            post_state_examples: Vec::new(),
                        }),
                        self.item,
                    )
                    .into());
                }
                1 => {
                    let random = self.item.boxed(draw.random)?;
                    let probability = self.item.q(draw.probability)?;
                    let rewards = self.item.boxed(draw.rewards)?;
                    let taken = TraceStep {
                        action: Some(identity.clone()),
                        draw: Some(random.clone()),
                        probability: probability.clone(),
                    };
                    let (_, post) = successors.remove(0);
                    let arrival = self.advance(at, &post, &rewards, Some(&taken))?;
                    // Draws of one action that reach the same post-state with
                    // the same rewards are one edge with their summed
                    // probability.
                    if let Some(merged) = planned[first..].iter_mut().find(|edge| {
                        edge.target.key == arrival.key && same_rewards(&edge.rewards, &rewards)
                    }) {
                        merged.probability = self.item.add(&merged.probability, &probability)?;
                        merged.draw = None;
                        merged.step = Some(TraceStep {
                            action: taken.action,
                            draw: None,
                            probability: merged.probability.clone(),
                        });
                        continue;
                    }
                    let target = self.target_owned(arrival, post, planned.len())?;
                    target.observe_edge();
                    planned.push(Planned {
                        choice: ProductAction::Identity(identity.clone()),
                        action: Some(identity.clone()),
                        draw: Some(random),
                        target,
                        probability,
                        rewards,
                        step: Some(taken),
                    });
                }
                _ => {
                    self.unique_draw_successors &= draw.probability.is_zero();
                    let random = self.item.boxed(draw.random)?;
                    let probability = self.item.q(draw.probability)?;
                    let rewards = self.item.boxed(draw.rewards)?;
                    let taken = TraceStep {
                        action: Some(identity.clone()),
                        draw: Some(random.clone()),
                        probability: probability.clone(),
                    };
                    let identity_bytes =
                        self.system.transition_key(&successors[0].0).map_err(|_| {
                            crate::exact_probabilistic::product_fault("transition-key-encodes")
                        })?;
                    let (monitor, accumulator) = {
                        let source = &self.nodes[at].key;
                        (source.monitor, source.accumulator.clone())
                    };
                    let binding = self.binding_of(at)?;
                    let key = self.key_of(
                        model,
                        binding,
                        monitor,
                        accumulator,
                        Some(Pending {
                            identity: identity.clone(),
                            random: random.clone(),
                            identity_bytes,
                        }),
                    )?;
                    // The intermediate keeps the source's model state, so its
                    // predicates read as the source's; the monitor and the
                    // accumulator advance at the resolution, once.
                    self.admit_edge(planned.len())?;
                    let state = self.admit_partial_state(&key)?.then(|| {
                        super::observe_target_construction();
                        TargetState {
                            model: model.clone(),
                            truths: self.nodes[at].truths.clone(),
                            resolution: Some(Resolution {
                                successors: successors.into_iter().map(|(_, post)| post).collect(),
                                rewards: rewards.clone(),
                            }),
                        }
                    });
                    let target = Target { key, state };
                    target.observe_edge();
                    planned.push(Planned {
                        choice: ProductAction::Identity(identity.clone()),
                        action: Some(identity.clone()),
                        draw: Some(random),
                        target,
                        probability,
                        rewards,
                        step: Some(taken),
                    });
                }
            }
        }
        Ok(())
    }

    /// The zero reward of each declared reward name.
    fn zero_rewards(&self) -> Step<Rewards> {
        let zeros = self.system.zero_rewards(&self.item.ctx());
        let zeros = zeros.map_err(|stop| self.item.fail(stop))?;
        Ok(self.item.boxed(zeros)?)
    }

    /// The edge of a terminal model state. A bounded event closes under the
    /// profile's false extension into a decided state; anything else takes
    /// the stutter step, which repeats the state.
    fn terminal(
        &mut self,
        at: usize,
        model: &ModelSimState,
        rewards: Rewards,
        pending: usize,
    ) -> Step<Planned> {
        let probability = self.item.one()?;
        let taken = TraceStep {
            action: None,
            draw: None,
            probability: probability.clone(),
        };
        let target = if self.plan.closes_at_terminal() {
            let Some(MonitorState::Formula(FormulaState::Running(running))) =
                self.nodes[at].key.monitor
            else {
                return Err(crate::exact_probabilistic::product_fault(
                    "a-terminal-event-state-is-undecided",
                )
                .into());
            };
            let verdict = self.plan.close(running)?;
            let binding = self.binding_of(at)?;
            let key = self.key_of(
                model,
                binding,
                Some(MonitorState::Formula(FormulaState::Decided(verdict))),
                None,
                None,
            )?;
            self.target(
                Arrival {
                    key,
                    truths: self.nodes[at].truths.clone(),
                },
                model,
                pending,
            )?
        } else {
            let arrival = self.advance(at, model, &rewards, Some(&taken))?;
            self.target(arrival, model, pending)?
        };
        target.observe_edge();
        Ok(Planned {
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            target,
            probability,
            rewards,
            step: Some(taken),
        })
    }
}

/// Key a window claim's first state with a residual `depth` levels deep
/// through the builder's own `check_window_key` and `certificate_key`, for a
/// test on a small stack (QSL-3996).
///
/// # Errors
///
/// [`ProductRefusal`] when the subject does not admit or is not timed.
#[cfg(feature = "test-support")]
pub fn probe_deep_window_keys<'i, N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    depth: usize,
    sorted: bool,
    item: &'i ItemExec<'i>,
    cancel: &Cancel,
    operations: N,
) -> Result<super::digital::WindowKeyProbe, ProductRefusal> {
    let ProductRequest {
        subject,
        claim,
        limits,
    } = request;

    let system = admit_in_scope(subject.simulation, item, cancel)?;
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx())
        .map_err(|_| crate::exact_probabilistic::product_fault("a-key-probe-subject-is-timed"))?;
    super::digital::probe_window_keys(
        &system,
        timed,
        claim,
        &limits,
        item,
        super::digital::WindowKeyProbeOptions { depth, sorted },
        operations,
    )
}

impl From<super::item::Fail> for Halt {
    fn from(fail: super::item::Fail) -> Self {
        Self::Refusal(fail.into())
    }
}
