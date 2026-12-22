// SPDX-License-Identifier: AGPL-3.0-or-later
//! The protocol, subject and candidate data of a refinement (ADR-039 rank 0):
//! the values the step view, the subject openers and the candidate lasso check
//! build and return. The behaviour that builds and reads them stays in its own
//! module and rank.

use filament_contract_model::CheckedNodeId;
use filament_exact::NodeKey;
use filament_semantic_value::fairness::FairnessConstraint;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::fairness::{FairnessError, Identity};
use fsl_eval::model_subject::{CapacityBinding, ModelInstance, RoleBinding};
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem};
use fsl_eval::simulation::protocol::{
    CapacityRefusal, ProtocolFairness, ProtocolFairnessError, ProtocolRefusal, ProtocolTransition,
    ResolvedMemory, StepKind, UnboundCapacity, Unsupported,
};
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_package_read::protocol_view::ViewRefusal;
use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef};
use ix_trace_rs::implements;

use crate::certificate::simulation::vocabulary::Taken;

/// A native abstract fairness class and its elementary membership queries.
///
/// The class data is shared across producer and replay execution; keeping these
/// small predicates beside the data prevents either side from depending on the
/// other's crate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AbstractClass(pub AbstractClassData);

impl AbstractClass {
    /// The index of the class's constraint in `F_A`.
    pub fn constraint(&self) -> usize {
        self.0.constraint
    }

    /// Whether `transition` is of the class.
    #[implements("FR-143-AC-3")]
    pub fn covers(&self, transition: &ModelTransition) -> bool {
        transition.operation() == self.0.operation
            && self
                .0
                .identity
                .as_ref()
                .is_none_or(|identity| identity == transition)
    }

    /// Whether the abstract subject enables the class at a mapped state whose
    /// enabled transition identities are `enabled`.
    #[implements("FR-143-AC-3")]
    pub fn is_enabled_in(&self, enabled: &[ModelTransition]) -> bool {
        enabled.iter().any(|transition| self.covers(transition))
    }

    /// Whether a step that took `taken` takes the class. A `stutter` step
    /// takes none.
    #[implements("FR-143-AC-3")]
    pub fn is_taken_by(&self, taken: &Taken) -> bool {
        match taken {
            Taken::Stutter | Taken::Failing => false,
            Taken::Abstract(transitions) => {
                transitions.iter().any(|transition| self.covers(transition))
            }
            Taken::CandidateSteps(steps) => steps
                .iter()
                .filter_map(|step| step.transition.as_ref())
                .any(|transition| self.covers(transition)),
            Taken::Protocol(transitions) => self.is_taken_along(transitions),
            Taken::ProtocolTraces(traces) => traces
                .iter()
                .any(|trace| self.is_taken_along(&trace.transitions)),
            Taken::ProtocolPathRefs(paths) => paths.iter().any(|path| {
                let mut current = path.tail.as_deref();
                while let Some(node) = current {
                    if node
                        .transition
                        .applied_application()
                        .is_some_and(|transition| self.covers(transition))
                    {
                        return true;
                    }
                    current = node.previous.as_deref();
                }
                self.is_taken_along(&path.seed.transitions)
            }),
        }
    }

    /// Whether a protocol path takes the class: whether one of its steps
    /// applies a transition of it.
    #[implements("FR-143-AC-3")]
    pub fn is_taken_along(&self, path: &[ProtocolTransition]) -> bool {
        path.iter()
            .filter_map(ProtocolTransition::applied_application)
            .any(|transition| self.covers(transition))
    }
}

/// Stored data for one abstract fairness class: a whole operation class or
/// one transition identity selected by an `each` constraint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AbstractClassData {
    /// The constraint's ordinal in the native fairness set.
    pub constraint: usize,
    /// The operation's native identity text.
    pub operation: String,
    /// The selected transition for an each-class member.
    pub identity: Option<filament_semantic_value::model_transition::ModelTransition>,
}

/// A state of a [`ProtocolSteps`] view, by its index in discovery order.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StateIndex(pub usize);

/// The only observations available to protocol refinement. Occurrence
/// identities are deliberately absent, including on visible channels.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RefinementLabel {
    /// A hidden communication or any other protocol action.
    Internal,
    /// A send on this checked channel.
    Send(CheckedNodeId),
    /// A receive on this checked channel.
    Receive(CheckedNodeId),
}

/// One successor in discovery order, without a representative's transition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefinementEdge {
    /// The class this edge leaves.
    pub from: StateIndex,
    /// The class this edge reaches.
    pub to: StateIndex,
    /// The observation selected by the channel fragment.
    pub label: RefinementLabel,
}

/// A concrete stem followed by one traversal of the internal cycle.
#[derive(Clone, Debug)]
pub struct ConcreteRefinementRun {
    /// Exact transitions from the successive concrete states.
    pub transitions: Vec<ProtocolTransition>,
    /// Number of transitions in the stem.
    pub split: usize,
}

/// Why a projected walk could not be lifted or its concrete evidence verified.
#[derive(Debug, thiserror::Error)]
pub enum RefinementPathError {
    /// The indices, closure or evidence do not describe an enabled walk.
    #[error("invalid protocol refinement path")]
    InvalidPath,
    /// The caller's allowance for this walk was exceeded.
    #[error("protocol refinement path exceeds {max_steps} steps")]
    StepLimit {
        /// Maximum number of steps including repeated edges.
        max_steps: usize,
    },
    /// The admitted system could not determine the required steps.
    #[error(transparent)]
    Exploration(#[from] StepViewRefusal),
}

/// One labelled step of a protocol view.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolStep {
    /// The state it leaves.
    pub from: StateIndex,
    /// The state it reaches.
    pub to: StateIndex,
    /// Its kind.
    pub kind: StepKind,
    /// The checked node of the control it steps, or of the clause's
    /// `finish` member for a `finish` step; `None` for a step of no
    /// control (a memory step, a `spawn`, a `retire`, an `activate`, a
    /// compensation step).
    pub node: Option<CheckedNodeId>,
    /// For a `send` or a `receive`, the checked node of its channel.
    pub channel: Option<CheckedNodeId>,
    /// Its binder record in FR-181's typed canonical bytes; `None` for a
    /// step with no record binder.
    pub record: Option<Vec<u8>>,
    /// The exact `fsl-eval` transition, for replay.
    pub transition: ProtocolTransition,
}

/// The reachable state graph of a protocol `fsl-eval` steps exactly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolSteps {
    /// The number of states; every [`StateIndex`] is below it.
    pub states: usize,
    /// The initial states, ascending.
    pub initial: Vec<StateIndex>,
    /// The states with no step that a terminal declaration intends,
    /// ascending. A state with no step outside this list is a deadlock.
    pub final_states: Vec<StateIndex>,
    /// Every step, by source state, then in `fsl-eval`'s canonical
    /// successor order.
    pub steps: Vec<ProtocolStep>,
    /// The assumptions the protocol's behaviour rests on: its derived
    /// scheduler and memory fairness and the operation fairness of each
    /// directly required temporal clause (FR-148).
    pub assumptions: Vec<ProtocolAssumptionFairness>,
}

/// A construct the view does not step exactly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnsteppedConstruct {
    /// The protocol clause is activated `on each` trigger: `fsl-eval` steps
    /// its instances only up to the live-instance bound.
    ActivationOnEach(CheckedNodeId),
    /// The role has a replicated population, which `fsl-eval` steps only
    /// over the request's finite universe.
    ReplicatedRole(CheckedNodeId),
    /// A construct `fsl-eval` refuses to step.
    Construct(Unsupported),
    /// Another `unsupported_construct` refusal of the protocol system: a
    /// weak-access shape, a recovery view or a node footprint.
    Refused(ProtocolRefusal),
}

/// A linked protocol's step view.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProtocolStepView {
    /// Every reachable state and step.
    Steps(ProtocolSteps),
    /// The constructs that keep the view from being exact, in the order
    /// activation, roles in view order, then the `fsl-eval` refusal. No
    /// step is returned.
    Unsupported(Vec<UnsteppedConstruct>),
}

/// Why no view was built.
#[derive(Debug, thiserror::Error)]
pub enum StepViewRefusal {
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// The subject's model system did not admit.
    #[error("the protocol subject's model did not admit")]
    Admission(Box<AdmissionFailure>),
    /// The protocol system refused the subject for a reason other than an
    /// unsupported construct.
    #[error(transparent)]
    Protocol(ProtocolRefusal),
    /// An expansion stopped: a budget ran out or an evaluation broke.
    #[error("the protocol expansion stopped: {}/{}", .0.cause.code(), .0.cause.cause())]
    Stopped(ExpansionFailure),
    /// A reached state's findings or terminal class are undetermined.
    #[error("state {0:?} is undetermined")]
    Undetermined(StateIndex),
    /// The memory bound or the live-instance bound left a state unexpanded.
    #[error("a method bound cut state {0:?}")]
    Cut(StateIndex),
    /// The protocol reaches more than the caller's state limit.
    #[error("the protocol reaches more than {max_states} states")]
    StateLimit {
        /// The limit.
        max_states: usize,
    },
    /// A step names a control or channel the linked package does not hold
    /// under exactly one name.
    #[error("the step at `{0}` names no node of the linked package")]
    UnnamedNode(String),
    /// A state has no canonical key.
    #[error("a state has no canonical key: {0:?}")]
    Encoding(EncodingRefusal),
    /// The protocol's assumptions did not resolve.
    #[error(transparent)]
    Fairness(#[from] ProtocolFairnessError),
    /// A state is not a state of the admitted system.
    #[error("a protocol state belongs to no admitted system")]
    Fault,
}

impl From<ExpansionFailure> for StepViewRefusal {
    fn from(stop: ExpansionFailure) -> Self {
        Self::Stopped(stop)
    }
}

/// One operation-class fairness row selected through a protocol's admitted
/// `requires temporal` link.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RequiredTemporalFairness {
    /// The exact emitted identity of the required temporal clause.
    pub clause: NodeKey,
    /// The clause's admitted operation fairness row.
    pub constraint: FairnessConstraint,
}

/// A protocol-side assumption and, for authored temporal rows, their checked
/// source identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolAssumptionFairness {
    /// The operation, scheduler, or memory class over protocol transitions.
    pub fairness: ProtocolFairness,
    /// The directly required temporal clause source, when authored there.
    pub required_temporal: Option<RequiredTemporalFairness>,
}

/// Request-owned binding for one side of a refinement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolBindingData {
    /// Name resolved in this side's checked owner.
    pub protocol: String,
    /// The role-to-model bindings from the request.
    pub roles: Vec<RoleBinding>,
    /// Memory selection at each outermost parallel.
    pub memory: ResolvedMemory,
    /// The object bound to the protocol's checked `over` input.
    pub over: ModelInstance,
    /// The binding of the clause's symbolic capacities (FSpec FR-785).
    pub capacities: Vec<CapacityBinding>,
}

/// The abstract subject's initial states (FSL FR-630 "Request item").
#[derive(Clone, Debug)]
pub enum AbstractInitial {
    /// The abstract subject names these FR-106 initial snapshots.
    Snapshots(Vec<DocumentRef>),
    /// The abstract subject is absent: its initial states are the abstract
    /// states the mapping gives the concrete initial states (FR-144).
    Mapped,
}

impl From<Vec<DocumentRef>> for AbstractInitial {
    fn from(snapshots: Vec<DocumentRef>) -> Self {
        Self::Snapshots(snapshots)
    }
}

impl From<Option<Vec<DocumentRef>>> for AbstractInitial {
    fn from(snapshots: Option<Vec<DocumentRef>>) -> Self {
        snapshots.map_or(Self::Mapped, Self::Snapshots)
    }
}

/// Why a refinement's subjects have no systems.
#[derive(Debug)]
pub enum SubjectRefusal {
    /// A subject's model system did not admit (FR-106's record).
    Admission(Box<AdmissionFailure>),
    /// The refinement maps no population or object, so it names no model.
    NoModels,
    /// An abstract population's source population has no universe in the
    /// concrete request.
    NoUniverse,
    /// The concrete protocol binding does not match the selected declaration.
    ProtocolSubject,
    /// The abstract subject is a protocol clause, whose steps FR-148 decides
    /// and no model system does.
    ProtocolAbstractSide,
    /// Building the abstract initial states from the mapping stopped on a
    /// budget (FSL FR-630 "Request item"): the run is incomplete, naming it.
    Stopped(ExpansionFailure),
    /// Mapping another distinct concrete initial state would exceed the
    /// explicit-state check's budget.
    InitialStateLimit(usize),
    /// A concrete initial state had no canonical encoding.
    InitialEncoding,
    /// The concrete initial iterator returned its typed construction fault.
    InitialConstruction(fsl_eval::simulation::protocol::ProtocolRefusal),
}

/// Why `open_protocol_systems` built no systems: a subject refusal, or a
/// refusal of the request's capacity binding of the abstract protocol
/// (FSpec FR-785 "Admission").
#[derive(Debug)]
pub enum ProtocolSystemsRefusal {
    /// The subjects do not open, as for `open_systems`.
    Subject(SubjectRefusal),
    /// The capacity binding is refused.
    Capacity(CapacityRefusal),
    /// The native protocol opener's original typed refusal.
    Protocol(fsl_eval::simulation::protocol::ProtocolRefusal),
    /// The authenticated dependency's original package-input construction refusal.
    Package(Box<fsl_eval::simulation::model::PendingPackageForm>),
    /// The original cumulative native ledger is absent or poisoned.
    BudgetUnavailable,
    /// The capacity binding leaves these capacity names unbound:
    /// requires-bound.
    UnboundCapacity(Vec<UnboundCapacity>),
}

impl From<SubjectRefusal> for ProtocolSystemsRefusal {
    fn from(refusal: SubjectRefusal) -> Self {
        Self::Subject(refusal)
    }
}

/// The concrete and abstract systems of `refinement`.
pub struct RefinementSystemsData<'a, P> {
    /// The model projection used for mapping and operation effects.
    pub concrete: ModelSystem<'a>,
    /// The system the mapped states are built in and judged by.
    pub abstract_system: ModelSystem<'a>,
    /// The abstract model request from which protocol systems are built.
    pub abstract_request: ModelSimulationRequest<'a>,
    /// The selected abstract model's package identity.
    pub abstract_model: String,
    /// The independently admitted concrete protocol system, when selected.
    pub concrete_protocol: Option<P>,
    /// The admitted abstract protocol system when the abstract side is a
    /// protocol subject. Replay uses the same system that produced the run.
    pub abstract_protocol: Option<P>,
}

/// One hidden abstract candidate at one position of a concrete lasso.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidateFairState {
    /// Stable ordinal of this candidate in the position's canonical block order.
    pub ordinal: usize,
    /// The canonical key of this candidate state.
    pub key: Vec<u8>,
    /// Abstract transitions enabled by this candidate alone.
    pub enabled: Vec<Identity>,
}

/// One candidate-preserving edge of a concrete lasso.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidateFairStep {
    /// Candidate ordinal at the source position.
    pub pre_candidate: usize,
    /// Candidate key at the source position.
    pub pre_state: Vec<u8>,
    /// Abstract transition taken, or `None` for candidate stutter.
    pub transition: Option<Identity>,
    /// Candidate ordinal at the next lasso position.
    pub post_candidate: usize,
    /// Candidate key at the next lasso position.
    pub post_state: Vec<u8>,
    /// The steps after `transition` when the edge runs through intermediate
    /// configurations (a protocol trace's internal closure), in order; empty
    /// for a single step.
    pub interior: Vec<CandidateFairHop>,
}

/// One further step of a candidate edge that passes through intermediate
/// configurations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidateFairHop {
    /// Abstract transitions enabled at the configuration this hop leaves.
    pub enabled: Vec<Identity>,
    /// The abstract transition the hop takes, or `None` for a step of no class.
    pub transition: Option<Identity>,
}

/// Why a hidden-candidate lasso could not be checked.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CandidateLivenessError {
    /// Candidate rows do not form a closed graph over the supplied positions.
    InvalidGraph,
    /// The fairness graph checker was cancelled or refused its input.
    Fairness(FairnessError),
}
