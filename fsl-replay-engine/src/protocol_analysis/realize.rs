// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-571: decide whether local strategies realize a checked global
//! protocol (ADR-036 PA-16 to PA-19).
//!
//! The arena is the protocol's state graph under the one `fsl-eval`
//! protocol transition system, explored as a tree of plays to the bounds;
//! nothing here steps the protocol (PA-22).
//!
//! In the `bounded-static` profile no step is an owner's free branch
//! selection. A `choice`'s decision may read only what its owner received,
//! the protocol's captures and constants (FR-218: a `send` binder is never
//! an observable fact of a decision), and `fsl-eval` steps the one case
//! whose guard holds. Each branch is so fixed by records other roles sent,
//! which the environment picks, or by the initial state through the
//! captures. Every node is therefore an environment node, an owner node of
//! PA-17 has one branch, no earlier owner choice can avoid a history
//! (PA-18 (i)), and an environment defeat has one defeating play. The
//! roles' actions are their sends and receives; each role's histories are
//! grouped by the one `observations` function (the captures, then the
//! role's own sends and receives), every class commits to a common winning
//! action, and the replay walk re-executes the table before `proved`
//! (PA-19). A forced refutation settles `refuted` only after the
//! counterexample replay arm re-walks it over the arena (PA-20).

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::{CheckedNodeId, CheckedPackageV2};
use filament_exact::{Cancel, CancelCause, ScalarLimits};
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelFinding, ModelSystem, TerminalClass};
use fsl_eval::simulation::protocol::{
    Capacities, ProtocolRefusal, ProtocolState, ProtocolSystem, ProtocolTransition, Sc,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop};
use fsl_package::protocol_view::ViewRefusal;
use fsl_replay_base::proof_result::protocol_causes::{
    InconclusiveCause, UnsupportedCause, UnsupportedSlug,
};
use fsl_replay_base::proof_result::protocol_key::{
    AnalyzerIdentity, BoundsDraft, DeliveryPremise, MissingMember, ProtocolAnalysisKey,
    RealizabilityKeyDraft,
};
use fsl_replay_base::protocol_analysis::arena::vocabulary::{ArenaNames, FindingValue, RoleStep};
use fsl_replay_base::protocol_analysis::artifact::vocabulary::AssessedRootDraft;
use fsl_replay_base::protocol_analysis::realizability_replay::vocabulary::RealizabilityDisagreement;
use fsl_replay_base::protocol_analysis::strategy::{
    BranchDefeat, Closure, ObservationClass, Play, PlayStep, RealizabilityCounterexample,
    RealizabilityWitness, RoleStrategy, StrategyAction,
};
use fsl_replay_base::protocol_analysis::structure::vocabulary::RunBudget;
use fsl_replay_base::protocol_analysis::vocabulary::{AnalysisOutcome, PremiseRefusal, RunLimit};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_semantics::model::observation::AdmissionFailure;

use super::profile::{unsupported_construct_for_profile, Profile};

mod native;
#[cfg(feature = "test-support")]
pub use native::realize_tampered as realize_tampered_observing;
pub use native::{
    realize as realize_observing, replay_counterexample as replay_counterexample_observing,
    replay_strategy as replay_strategy_observing,
};

/// The analyzer identity a realizability key carries (PA-15).
pub const ANALYZER: &str = "fsl-analyze::protocol_analysis";
// The protocol identity version is independent of the crate release version.
const ANALYZER_VERSION: &str = "0.3.0";

/// A realizability request (PA-5). Key members are optional so that the key
/// builder names the first absent one (PA-13).
pub struct RealizabilityRequest<'a> {
    /// The `protocol_clause` node.
    pub protocol: CheckedNodeId,
    /// The protocol subject whose `fsl-eval` system is the arena.
    pub subject: ProtocolSubject<'a>,
    /// The FR-288 qualified definition key.
    pub definition_key: Option<String>,
    /// The strategy profile.
    pub strategy_profile: Option<String>,
    /// Premise group (c): the member, then the value (`None` is "not
    /// stated").
    pub role_knowledge: Option<Option<BTreeSet<String>>>,
    /// Premise group (d), as `role_knowledge`.
    pub environment: Option<Option<BTreeSet<String>>>,
    /// The bounds.
    pub bounds: Option<BoundsDraft>,
    /// The claim's assessed-subject root (FR-574); not a key member.
    pub assessed_root: Option<AssessedRootDraft>,
    /// The run limits (PA-14); not key members.
    pub budget: RunBudget,
}

/// A request the engine refuses before any analysis.
#[derive(Debug, thiserror::Error)]
pub enum RealizabilityRefusal<E: std::error::Error + 'static = std::convert::Infallible> {
    /// The selected checked definition differs from the actual native subject.
    #[error("realizability request binding differs: {0}")]
    Binding(&'static str),
    /// The original typed refusal of request-funded observations or witness comparison.
    #[error(transparent)]
    Comparison(E),
    /// A key member or the assessed-subject root is absent.
    #[error(transparent)]
    Missing(#[from] MissingMember),
    /// The strategy profile is not a supported profile.
    #[error("invalid_runtime_input/invalid-value: the member `strategy_profile` is `{0}`, not `bounded` or `bounded-static`")]
    InvalidProfile(String),
    /// A role-knowledge or environment premise holds a fact. V1 defines no
    /// fact for groups (c) and (d), so only a declared-empty set is decided
    /// under.
    #[error(
        "invalid_runtime_input/invalid-value: the member `{0}` holds a fact; V1 decides only under a declared-empty set"
    )]
    PremiseFact(&'static str),
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// Premises (a) and (b) were not built.
    #[error(transparent)]
    Premises(#[from] PremiseRefusal),
    /// The subject's model did not admit.
    #[error("the protocol subject's model does not admit: {0:?}")]
    Admission(Box<AdmissionFailure>),
    /// `fsl-eval` refused the subject for a reason other than a construct.
    #[error(transparent)]
    Protocol(ProtocolRefusal),
    /// An expansion stopped: an evaluation broke.
    #[error("the arena expansion stopped: {0:?}")]
    Stopped(ExpansionStop),
    /// A step names a node the linked package does not hold.
    #[error("the step at `{0}` names no node of the linked package")]
    UnnamedNode(String),
    /// The caller cancelled the analysis.
    #[error("the realizability analysis was cancelled: {0:?}")]
    Cancelled(CancelCause),
}

impl<E: std::error::Error + 'static> From<ExpansionStop> for RealizabilityRefusal<E> {
    fn from(stop: ExpansionStop) -> Self {
        Self::Stopped(stop)
    }
}

/// Caller-owned operations for reading a protocol arena. The engine owns the
/// analysis algorithm; the analyzer binds its replay arena, history storage,
/// premise readers and refusal conversion here.
pub trait RealizabilityOperations {
    /// The caller-owned refusal type for witness comparison and other replay operations.
    type ComparisonError: std::error::Error + 'static;
    /// The caller's concrete protocol arena.
    type Arena<'system, 'model>
    where
        'model: 'system;
    /// The request-owned observation history.
    type History;
    /// The validated assessed-subject root.
    type Root;

    /// Read the protocol's premises from its checked package view.
    fn premises(
        &self,
        package: &CheckedPackageV2,
        protocol: &CheckedNodeId,
    ) -> Result<
        fsl_replay_base::proof_result::protocol_key::ProtocolPremises,
        RealizabilityRefusal<Self::ComparisonError>,
    >;
    /// Resolve protocol node and role names from the checked package.
    fn arena_names(
        &self,
        package: &CheckedPackageV2,
        protocol: &CheckedNodeId,
        premises: &fsl_replay_base::proof_result::protocol_key::ProtocolPremises,
    ) -> Result<ArenaNames, RealizabilityRefusal<Self::ComparisonError>>;
    /// Validate the caller's assessed-subject root.
    fn assessed_root(
        &self,
        draft: Option<AssessedRootDraft>,
    ) -> Result<Self::Root, RealizabilityRefusal<Self::ComparisonError>>;
    /// Construct the separating witness for a forced counterexample.
    fn record(
        &self,
        root: &Self::Root,
        obligation: &CheckedNodeId,
        position: usize,
    ) -> Result<
        fsl_replay_base::result::SeparatingWitnessRecord,
        RealizabilityRefusal<Self::ComparisonError>,
    >;
    /// Construct the caller's arena once for this analysis walk.
    fn arena<'system, 'model>(
        &self,
        system: &'system ProtocolSystem<'model, Sc>,
        names: ArenaNames,
    ) -> Self::Arena<'system, 'model>
    where
        'model: 'system;
    /// Read the admitted evaluator system from the arena.
    fn system<'borrow, 'system, 'model>(
        &'borrow self,
        arena: &'borrow Self::Arena<'system, 'model>,
    ) -> &'borrow ProtocolSystem<'model, Sc>
    where
        'model: 'system;
    /// Read the names bound to the arena.
    fn names<'borrow, 'system, 'model>(
        &'borrow self,
        arena: &'borrow Self::Arena<'system, 'model>,
    ) -> &'borrow ArenaNames
    where
        'model: 'system;
    /// Start a role-observation history.
    fn history(&self, roles: usize) -> Self::History;
    /// Bind newly live instance captures into a history.
    fn bind<'system, 'model>(
        &self,
        arena: &Self::Arena<'system, 'model>,
        state: &ProtocolState<Sc>,
        history: Self::History,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self::History, RealizabilityRefusal<Self::ComparisonError>>
    where
        'model: 'system;
    /// Extend a history with one classified role step.
    fn extended(
        &self,
        history: &Self::History,
        step: Option<&RoleStep>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self::History, RealizabilityRefusal<Self::ComparisonError>>;
    /// Decide whether any role's own history exceeds the bound.
    fn exceeds(&self, history: &Self::History, max_history: u64) -> bool;
    /// Materialize each role's current observation class.
    fn observations(
        &self,
        history: &Self::History,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_replay_base::protocol_analysis::strategy::ObservationClass>,
        RealizabilityRefusal<Self::ComparisonError>,
    >;
    /// Classify one transition as an owner step or environment step.
    fn classify<'system, 'model>(
        &self,
        arena: &Self::Arena<'system, 'model>,
        transition: &ProtocolTransition,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Option<RoleStep>, RealizabilityRefusal<Self::ComparisonError>>
    where
        'model: 'system;
    /// Classify findings using the protocol's settled finding order.
    fn finding_value(&self, findings: &[ModelFinding]) -> Option<FindingValue>;
    /// Replay a counterexample over the caller's concrete arena.
    fn replay_counterexample<'system, 'model>(
        &self,
        arena: &Self::Arena<'system, 'model>,
        key: &ProtocolAnalysisKey,
        root: &Self::Root,
        counterexample: &RealizabilityCounterexample,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Result<(), RealizabilityDisagreement>, RealizabilityRefusal<Self::ComparisonError>>
    where
        'model: 'system;
}

type OperationsRefusal<O> = RealizabilityRefusal<<O as RealizabilityOperations>::ComparisonError>;

/// The settlement of one realizability analysis (PA-20).
pub type RealizabilityOutcome = (
    ProtocolAnalysisKey,
    AnalysisOutcome<RealizabilityWitness, RealizabilityCounterexample>,
);

/// Why a strategy table did not pass the replay walk (PA-19).
enum WalkFailure {
    /// A role reached a class the table does not hold; a play under the
    /// table violated an obligation, stopped with a committed action not
    /// enabled or ended undecided; or a play reached `max_depth` or
    /// `max_history`, so the walk did not close.
    NotShown,
    /// A run limit stopped the walk.
    Limit(RunLimit),
}

/// Why a node's value is left open.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Open {
    /// `max_depth`, `max_history` or a method bound of `fsl-eval`.
    Horizon,
    /// An undetermined finding, or a terminal predicate undefined or
    /// refused.
    Undecided,
    /// The bounded system had an enabled activation at its live-instance cap.
    InstanceBoundReached(u64),
}

impl Open {
    fn cause(self) -> InconclusiveCause {
        match self {
            Self::Horizon => InconclusiveCause::Horizon,
            Self::Undecided => InconclusiveCause::Undecided,
            Self::InstanceBoundReached(max_live_instances) => {
                InconclusiveCause::InstanceBoundReached { max_live_instances }
            }
        }
    }
}

/// A node's value under backward induction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Value {
    Win,
    Lose,
    Cut(Open),
}

/// The environment's join: every move must win. An open value keeps the
/// first cause in move order.
fn every(values: impl IntoIterator<Item = Value>) -> Value {
    let mut joined = Value::Win;
    for value in values {
        match value {
            Value::Lose => return Value::Lose,
            Value::Cut(open) if joined == Value::Win => joined = Value::Cut(open),
            Value::Cut(_) | Value::Win => {}
        }
    }
    joined
}

/// One explored move: its step, the role that takes it (none for an
/// environment step) and the child node.
struct Move {
    transition: ProtocolTransition,
    step: Option<RoleStep>,
    child: usize,
}

/// One arena node: a history, its moves and its value.
struct Node {
    parent: Option<(usize, usize)>,
    /// The index of the play's initial state.
    initial: usize,
    observations: Vec<ObservationClass>,
    moves: Vec<Move>,
    /// For a lost leaf, the obligation the play violates.
    lost: Option<CheckedNodeId>,
    leaf: bool,
    value: Value,
}

/// The game: the arena's system, the names and the bounds.
struct Game<'s, 'a, O: RealizabilityOperations>
where
    'a: 's,
{
    arena: O::Arena<'s, 'a>,
    operations: &'s O,
    max_depth: u64,
    max_history: u64,
    budget: RunBudget,
    cancel: Cancel,
}

fn exceeds(count: usize, bound: u64) -> bool {
    u64::try_from(count).unwrap_or(u64::MAX) > bound
}

fn charge(count: usize, limit: ModelCheckLimit, value: u64) -> Result<(), RunLimit> {
    if exceeds(count, value) {
        Err(RunLimit { limit, value })
    } else {
        Ok(())
    }
}

/// The value a state's findings give a play.
fn finding_value(value: Option<FindingValue>) -> Option<Value> {
    value.map(|value| match value {
        FindingValue::Lose => Value::Lose,
        FindingValue::Undecided => Value::Cut(Open::Undecided),
    })
}

impl<'s, 'a, O: RealizabilityOperations> Game<'s, 'a, O>
where
    'a: 's,
{
    #[implements("FR-276-AC-7")]
    fn poll_cancel(&self) -> Result<(), OperationsRefusal<O>> {
        if self.cancel.poll() {
            return Err(RealizabilityRefusal::Cancelled(
                self.cancel
                    .cause()
                    .expect("a cancelled handle records its cancellation cause"),
            ));
        }
        Ok(())
    }

    fn too_long(&self, seen: &O::History) -> bool {
        self.operations.exceeds(seen, self.max_history)
    }

    /// Explore the arena to the bounds and evaluate every node (PA-17).
    #[implements("FR-276-AC-7")]
    #[implements("FSpec-FR-331-AC-87")]
    fn explore(
        &self,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Result<Vec<Node>, RunLimit>, OperationsRefusal<O>> {
        let mut nodes: Vec<Node> = Vec::new();
        let mut edges = 0usize;
        let roles = self.operations.names(&self.arena).roles().len();
        // A pending node: its state, the parent move it hangs off, its
        // play's initial state, its depth and what its play showed the roles.
        type PendingNode<H> = (ProtocolState<Sc>, Option<(usize, usize)>, usize, usize, H);
        let mut stack: Vec<PendingNode<O::History>> = self
            .operations
            .system(&self.arena)
            .try_initial()
            .map_err(RealizabilityRefusal::Protocol)?
            .into_iter()
            .enumerate()
            .rev()
            .map(|(initial, state)| (state, None, initial, 0, self.operations.history(roles)))
            .collect();
        // Depth first, children in the system's canonical successor order;
        // a child's id is larger than its parent's.
        while let Some((state, parent, initial, depth, seen)) = stack.pop() {
            let id = nodes.len();
            self.poll_cancel()?;
            if let Err(limit) = charge(id + 1, ModelCheckLimit::MaxStates, self.budget.max_states) {
                return Ok(Err(limit));
            }
            if let Some((from, at)) = parent {
                nodes[from].moves[at].child = id;
            }
            let seen = self
                .operations
                .bind(&self.arena, &state, seen, output_admission)?;
            let max_live_instances = fsl_eval::simulation::protocol::live_instance_bound(None);
            let instance_bound_reached = self
                .operations
                .system(&self.arena)
                .instance_limited(&state)?;
            let (expansion, terminal) = self
                .operations
                .system(&self.arena)
                .successors_and_terminal(&state)?;
            let mut node = Node {
                parent,
                initial,
                moves: Vec::new(),
                lost: None,
                leaf: true,
                value: Value::Cut(Open::Horizon),
                observations: self.operations.observations(&seen, output_admission)?,
            };
            let finding = finding_value(self.operations.finding_value(&expansion.findings));
            if finding == Some(Value::Lose) {
                node.value = Value::Lose;
                node.lost = Some(self.operations.names(&self.arena).clause().clone());
            } else if instance_bound_reached {
                node.value = Value::Cut(Open::InstanceBoundReached(max_live_instances));
            } else if let Some(value) = finding {
                node.value = value;
            } else if expansion.successors.is_empty() {
                node.value = match terminal {
                    TerminalClass::Intended => Value::Win,
                    TerminalClass::Deadlocked => {
                        node.lost = Some(self.operations.names(&self.arena).finish().clone());
                        Value::Lose
                    }
                    TerminalClass::Undefined { .. } | TerminalClass::Undecided { .. } => {
                        Value::Cut(Open::Undecided)
                    }
                    // No successor though a step is enabled: a method bound
                    // of `fsl-eval` cut it.
                    TerminalClass::NotTerminal => Value::Cut(Open::Horizon),
                };
            } else if exceeds(depth + 1, self.max_depth) || self.too_long(&seen) {
                node.value = Value::Cut(Open::Horizon);
            } else {
                node.leaf = false;
                edges += expansion.successors.len();
                self.poll_cancel()?;
                if let Err(limit) = charge(
                    edges,
                    ModelCheckLimit::MaxTransitions,
                    self.budget.max_transitions,
                ) {
                    return Ok(Err(limit));
                }
                for (at, (transition, next)) in expansion.successors.into_iter().enumerate().rev() {
                    let step =
                        self.operations
                            .classify(&self.arena, &transition, output_admission)?;
                    stack.push((
                        next,
                        Some((id, at)),
                        initial,
                        depth + 1,
                        self.operations
                            .extended(&seen, step.as_ref(), output_admission)?,
                    ));
                    node.moves.push(Move {
                        step,
                        transition,
                        child: usize::MAX,
                    });
                }
                node.moves.reverse();
            }
            nodes.push(node);
        }
        for id in (0..nodes.len()).rev() {
            if !nodes[id].leaf {
                nodes[id].value = every(nodes[id].moves.iter().map(|held| nodes[held.child].value));
            }
        }
        Ok(Ok(nodes))
    }
}

/// One decision point of one role: its history's node, the actions whose
/// every move wins there, and the actions no move of which loses (the
/// winning ones and those a cut leaves open).
struct Point {
    node: usize,
    winning: BTreeSet<StrategyAction>,
    not_lost: BTreeSet<StrategyAction>,
    /// The play to the node is forced (`forced_play`) and every move at the
    /// node is a step of the role.
    fixed: bool,
}

/// Every decision point of every role at the nodes not lost, by role then
/// observation class (PA-17): a node where the role can step, with each
/// action's value over its moves, and a won terminal node, where every role
/// ends.
fn decision_points(nodes: &[Node], roles: usize) -> Vec<BTreeMap<ObservationClass, Vec<Point>>> {
    let mut points: Vec<BTreeMap<ObservationClass, Vec<Point>>> =
        (0..roles).map(|_| BTreeMap::new()).collect();
    for (id, node) in nodes.iter().enumerate() {
        if node.value == Value::Lose {
            continue;
        }
        let mut stepping: Vec<Option<BTreeMap<&StrategyAction, Value>>> = vec![None; roles];
        if node.leaf && node.value == Value::Win {
            for held in &mut stepping {
                *held = Some(BTreeMap::from([(&StrategyAction::End, Value::Win)]));
            }
        }
        for held in &node.moves {
            if let Some(step) = &held.step {
                let child = nodes[held.child].value;
                stepping[step.role]
                    .get_or_insert_with(BTreeMap::new)
                    .entry(&step.action)
                    .and_modify(|value: &mut Value| *value = every([*value, child]))
                    .or_insert(child);
            }
        }
        for (role, held) in stepping.into_iter().enumerate() {
            if let Some(actions) = held {
                let with = |keep: fn(Value) -> bool| {
                    actions
                        .iter()
                        .filter(|(_, value)| keep(**value))
                        .map(|(action, _)| (*action).clone())
                        .collect()
                };
                points[role]
                    .entry(node.observations[role].clone())
                    .or_default()
                    .push(Point {
                        node: id,
                        winning: with(|value| value == Value::Win),
                        not_lost: with(|value| value != Value::Lose),
                        fixed: forced_play(nodes, id)
                            && node.moves.iter().all(|held| {
                                held.step.as_ref().is_some_and(|step| step.role == role)
                            }),
                    });
            }
        }
    }
    points
}

/// The steps from an initial state to `id`.
fn history(nodes: &[Node], mut id: usize) -> Play {
    let initial = nodes[id].initial;
    let mut steps = Vec::new();
    while let Some((parent, at)) = nodes[id].parent {
        steps.push(PlayStep {
            successor: at,
            transition: nodes[parent].moves[at].transition.clone(),
        });
        id = parent;
    }
    steps.reverse();
    Play { initial, steps }
}

/// The step a move is: a role and its action, or `None` for the
/// environment's own step.
fn step_of(held: &Move) -> Option<(usize, &StrategyAction)> {
    held.step.as_ref().map(|step| (step.role, &step.action))
}

/// Whether the play to `id` is forced: every environment step on it is
/// (no table filters an environment step, so the environment can take it
/// under every profile), and at every node where it takes a role step,
/// every move is that same step (one role's one action, its records and
/// delivery alternatives the environment's), so no role can delay it or
/// reorder around it.
fn forced_play(nodes: &[Node], mut id: usize) -> bool {
    while let Some((parent, at)) = nodes[id].parent {
        let moves = &nodes[parent].moves;
        let taken = step_of(&moves[at]);
        if taken.is_some() && moves.iter().any(|held| step_of(held) != taken) {
            return false;
        }
        id = parent;
    }
    true
}

/// The first lost leaf below the lost node `id`, by the first losing move.
fn defeat(nodes: &[Node], mut id: usize) -> usize {
    while let Some(held) = nodes[id]
        .moves
        .iter()
        .find(|held| nodes[held.child].value == Value::Lose)
    {
        id = held.child;
    }
    id
}

fn result(
    key: &ProtocolAnalysisKey,
    outcome: AnalysisOutcome<RealizabilityWitness, RealizabilityCounterexample>,
) -> RealizabilityOutcome {
    (key.clone(), outcome)
}

type Settled = AnalysisOutcome<RealizabilityWitness, RealizabilityCounterexample>;

/// The admitted pieces of a request: its key, root, names and arena system,
/// or the outcome a request settles before any arena.
struct Admitted<'a, O: RealizabilityOperations> {
    key: ProtocolAnalysisKey,
    root: O::Root,
    names: ArenaNames,
    system: Result<ProtocolSystem<'a, Sc>, Settled>,
    max_depth: u64,
    max_history: u64,
    open_range: bool,
}

#[implements("FR-289-AC-3")]
fn admit<'a, O: RealizabilityOperations>(
    operations: &O,
    package: &CheckedPackageV2,
    request: &'a RealizabilityRequest<'a>,
    native_binding: bool,
) -> Result<Admitted<'a, O>, OperationsRefusal<O>> {
    let mut premises = operations.premises(package, &request.protocol)?;
    if native_binding {
        let input = &request.subject.model.simulation.input;
        let binding = package.admission_binding();
        let same_owner = if let Some(source) = input.reference_source_owner() {
            input.source_read.is_some_and(|read| {
                std::ptr::eq(read.source(), source) && read.admitted().retains(&binding)
            })
        } else {
            input
                .package_owner()
                .is_some_and(|owner| owner.package().package().retains(&binding))
        };
        if !same_owner {
            return Err(RealizabilityRefusal::Binding("original protocol owner"));
        }
    }
    let protocol = request
        .subject
        .model
        .simulation
        .input
        .protocol_definition(&request.subject.protocol)
        .ok_or_else(|| {
            RealizabilityRefusal::Protocol(ProtocolRefusal::UnknownProtocol {
                protocol: request.subject.protocol.clone(),
            })
        })?;
    if native_binding
        && matches!(&protocol, fsl_eval::simulation::model::ProtocolDefinition::Package(form) if form.protocol.clause() != &request.protocol)
    {
        return Err(RealizabilityRefusal::Binding(
            "selected package protocol clause",
        ));
    }
    let capacities = Capacities::admit_definition(&protocol, &request.subject.capacities)
        .map_err(RealizabilityRefusal::Protocol)?;
    premises.state_capacities(|name| capacities.value(name));
    let open_range = premises.channels.iter().any(|channel| {
        matches!(
            channel.delivery,
            DeliveryPremise::AtLeastOnce | DeliveryPremise::Unknown
        )
    });
    let key = ProtocolAnalysisKey::realizability(RealizabilityKeyDraft {
        definition_key: request.definition_key.clone(),
        strategy_profile: request.strategy_profile.clone(),
        role_knowledge: request.role_knowledge.clone(),
        channels: Some(premises.channels.clone()),
        choices: Some(premises.choices.clone()),
        environment: request.environment.clone(),
        bounds: request.bounds,
        analyzer: Some(AnalyzerIdentity {
            identity: ANALYZER.to_owned(),
            version: ANALYZER_VERSION.to_owned(),
        }),
    })?;
    let ProtocolAnalysisKey::Realizability(held) = &key else {
        unreachable!("the realizability builder returns a realizability key");
    };
    let (max_depth, max_history) = (
        held.bounds.max_depth,
        held.bounds.max_history.unwrap_or_default(),
    );
    let profile = request
        .strategy_profile
        .as_deref()
        .and_then(Profile::from_wire);
    let Some(profile) = profile else {
        return Err(RealizabilityRefusal::InvalidProfile(
            request.strategy_profile.clone().unwrap_or_default(),
        ));
    };
    for (member, value) in [
        ("role_knowledge", &request.role_knowledge),
        ("environment", &request.environment),
    ] {
        if matches!(value, Some(Some(facts)) if !facts.is_empty()) {
            return Err(RealizabilityRefusal::PremiseFact(member));
        }
    }
    let root = operations.assessed_root(request.assessed_root.clone())?;
    if native_binding {
        let selected = request
            .definition_key
            .as_deref()
            .and_then(|value| value.strip_prefix("ix://"))
            .and_then(|value| value.rsplit_once('/'));
        if !super::native_result::definition_matches(
            package,
            &request.protocol,
            request.definition_key.as_deref(),
        ) || !selected.is_some_and(|(_, name)| name == request.subject.protocol)
        {
            return Err(RealizabilityRefusal::Binding(
                "selected full protocol definition",
            ));
        }
    }
    let names = operations.arena_names(package, &request.protocol, &premises)?;
    let not_stated = |member: &'static str, value: &Option<Option<BTreeSet<String>>>| {
        matches!(value, Some(None)).then_some(Settled::Inconclusive(
            InconclusiveCause::PremiseNotStated { member },
        ))
    };
    let system = if let Some(cause) =
        unsupported_construct_for_profile(package, &request.protocol, profile)?
    {
        Err(Settled::Unsupported(cause))
    } else if let Some(outcome) = not_stated("role_knowledge", &request.role_knowledge)
        .or_else(|| not_stated("environment", &request.environment))
    {
        Err(outcome)
    } else if premises.capacity_not_stated() {
        // FSpec FR-785 "Realizability": an unbound capacity is a premise
        // recorded as not stated, never `requires-bound`.
        Err(Settled::Inconclusive(InconclusiveCause::PremiseNotStated {
            member: "capacities",
        }))
    } else {
        let model = ModelSystem::new(request.subject.model.simulation.clone())
            .map_err(|failure| RealizabilityRefusal::Admission(Box::new(failure)))?;
        let system = match protocol {
            fsl_eval::simulation::model::ProtocolDefinition::Source(_) => {
                ProtocolSystem::new(model, &request.subject, Sc)
            }
            fsl_eval::simulation::model::ProtocolDefinition::Package(_) => {
                ProtocolSystem::new_package(model, &request.subject, Sc)
            }
        };
        match system {
            Ok(system) => Ok(system),
            Err(ProtocolRefusal::Unsupported(construct)) => {
                Err(Settled::Unsupported(UnsupportedCause {
                    slug: UnsupportedSlug::EvaluatorUnsupported,
                    node: names.clause().clone(),
                    detail: Some(construct.construct().to_owned()),
                }))
            }
            Err(other) => return Err(RealizabilityRefusal::Protocol(other)),
        }
    };
    Ok(Admitted {
        key,
        root,
        names,
        system,
        max_depth,
        max_history,
        open_range,
    })
}

/// Decide whether local strategies realize the protocol (FR-571).
///
/// # Errors
///
/// [`RealizabilityRefusal`] for a request the engine refuses at admission or
/// if the caller cancels while the run is charging its work budget.
#[implements("FR-276-AC-7")]
pub fn realize<O: RealizabilityOperations>(
    operations: &O,
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<RealizabilityOutcome, OperationsRefusal<O>> {
    realize_accounted(
        operations,
        package,
        request,
        cancel,
        &mut |_| {},
        output_admission,
    )
}

/// Realize the checked package while reporting the retained run budget to `capture`.
#[implements("FR-621-AC-37")]
#[implements("FR-276-AC-7")]
pub fn realize_accounted<O: RealizabilityOperations>(
    operations: &O,
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    capture: &mut dyn FnMut(RunBudget),
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<RealizabilityOutcome, OperationsRefusal<O>> {
    decide(
        operations,
        package,
        &request,
        cancel,
        &|_| {},
        capture,
        output_admission,
        false,
    )
}

/// Execute the fixed native arena once, retaining its original checked request.
#[implements("FR-289-AC-3", "FR-1051-AC-43")]
pub fn realize_native<'r, 'p>(
    package: &'p CheckedPackageV2,
    request: &'r RealizabilityRequest<'p>,
    cancel: &'r Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> (
    Result<
        super::ProtocolAnalysisResult<'r, 'p, RealizabilityWitness, RealizabilityCounterexample>,
        RealizabilityRefusal<crate::execute::ReplayRefusal>,
    >,
    Option<RunBudget>,
) {
    let mut budget = None;
    let outcome = decide(
        &native::ProtocolRealizabilityOperations,
        package,
        request,
        cancel,
        &|_| {},
        &mut |value| budget = Some(value),
        output,
        true,
    )
    .map(|observations| {
        super::ProtocolAnalysisResult::realizability(package, request, cancel, observations)
    });
    (outcome, budget)
}

/// [`realize`] with each forced refutation passed through `edit` before the
/// replay arm settles it, so a test can show an edited counterexample
/// settles `inconclusive`.
///
/// # Errors
///
/// As [`realize`].
#[cfg(feature = "test-support")]
pub fn realize_tampered<O: RealizabilityOperations>(
    operations: &O,
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    edit: &dyn Fn(&mut RealizabilityCounterexample),
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<RealizabilityOutcome, OperationsRefusal<O>> {
    decide(
        operations,
        package,
        &request,
        &Cancel::new(),
        edit,
        &mut |_| {},
        output_admission,
        false,
    )
}

/// `settled`, with an evaluation-meter stop settled `failed`, naming the
/// counter and the value in force, as every run limit is (PA-14).
fn metered<E: std::error::Error + 'static>(
    meter: &ScalarLimits,
    settled: Result<Settled, RealizabilityRefusal<E>>,
) -> Result<Settled, RealizabilityRefusal<E>> {
    match settled {
        Err(RealizabilityRefusal::Stopped(stop)) => match stop.limit {
            Some(ExpansionLimit::EvaluationMeter(counter)) => Ok(Settled::Failed(RunLimit {
                limit: ModelCheckLimit::EvaluationMeter { counter },
                value: fsl_replay_base::model_check::limits::meter_bound(meter, counter),
            })),
            _ => Err(RealizabilityRefusal::Stopped(stop)),
        },
        other => other,
    }
}

#[implements("FR-276-AC-7")]
fn decide<O: RealizabilityOperations>(
    operations: &O,
    package: &CheckedPackageV2,
    request: &RealizabilityRequest<'_>,
    cancel: &Cancel,
    edit: &dyn Fn(&mut RealizabilityCounterexample),
    capture: &mut dyn FnMut(RunBudget),
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    native_binding: bool,
) -> Result<RealizabilityOutcome, OperationsRefusal<O>> {
    if cancel.poll() {
        return Err(RealizabilityRefusal::Cancelled(
            cancel
                .cause()
                .expect("a cancelled handle records its cancellation cause"),
        ));
    }
    let budget = request.budget;
    let meter = request.subject.model.simulation.limits.meter;
    let admitted = admit(operations, package, request, native_binding)?;
    let key = admitted.key.clone();
    Ok(result(
        &key,
        metered(
            &meter,
            search(
                operations,
                admitted,
                budget,
                cancel,
                edit,
                capture,
                output_admission,
            ),
        )?,
    ))
}

#[implements("FR-276-AC-7")]
fn search<O: RealizabilityOperations>(
    operations: &O,
    admitted: Admitted<'_, O>,
    budget: RunBudget,
    cancel: &Cancel,
    edit: &dyn Fn(&mut RealizabilityCounterexample),
    capture: &mut dyn FnMut(RunBudget),
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Settled, OperationsRefusal<O>> {
    let key = &admitted.key;
    let root = &admitted.root;
    let system = match admitted.system {
        Ok(system) => system,
        Err(outcome) => return Ok(outcome),
    };
    capture(budget);
    let arena = operations.arena(&system, admitted.names);
    let game = Game {
        arena,
        operations,
        max_depth: admitted.max_depth,
        max_history: admitted.max_history,
        budget,
        cancel: cancel.clone(),
    };
    let nodes = match game.explore(output_admission)? {
        Ok(nodes) => nodes,
        Err(limit) => return Ok(Settled::Failed(limit)),
    };
    let roots: Vec<usize> = (0..nodes.len())
        .filter(|id| nodes[*id].parent.is_none())
        .collect();
    let root_value = every(roots.iter().map(|root| nodes[*root].value));
    if root_value == Value::Lose {
        // A defeat no forced play reaches is not claimed.
        let Some(mut counterexample) = environment_defeat(&nodes, &roots, &game, key, root)? else {
            return Ok(Settled::Inconclusive(InconclusiveCause::Unforced));
        };
        edit(&mut counterexample);
        return game.replayed(key, root, counterexample, output_admission);
    }
    let mut strategies = Vec::new();
    let mut unforced = false;
    for (role, classes) in decision_points(&nodes, operations.names(&game.arena).roles().len())
        .into_iter()
        .enumerate()
    {
        let mut table = BTreeMap::new();
        for (class, held) in classes {
            let mut common = held
                .first()
                .map(|point| point.winning.clone())
                .unwrap_or_default();
            for point in &held {
                common.retain(|action| point.winning.contains(action));
            }
            if let Some(action) = common.into_iter().next() {
                table.insert(class, action);
            } else if let Some((a, b)) = forced_pair(&held) {
                let mut counterexample = indistinguishable(&nodes, &game, key, root, role, a, b)?;
                edit(&mut counterexample);
                return game.replayed(key, root, counterexample, output_admission);
            } else {
                unforced = true;
            }
        }
        strategies.push(RoleStrategy {
            role: game.operations.names(&game.arena).roles()[role].clone(),
            table,
        });
    }
    if let Value::Cut(open) = root_value {
        return Ok(Settled::Inconclusive(open.cause()));
    }
    if unforced {
        return Ok(Settled::Inconclusive(InconclusiveCause::Unforced));
    }
    game.gate(key, strategies, admitted.open_range, output_admission)
}

/// Settle the strategy table of `witness` over the request's arena by the
/// gate [`realize`] settles its own table with (PA-19): `proved`, with the
/// walk's closure, only after the replay walk passes; `inconclusive` for a
/// table that fails it or under an open delivery range; `failed` when a
/// run limit stops it. A request that reaches no arena settles as
/// [`realize`] settles it.
///
/// # Errors
///
/// [`RealizabilityRefusal`] as [`realize`] refuses.
#[implements("FSpec-FR-331-AC-87")]
pub fn replay_strategy<O: RealizabilityOperations>(
    operations: &O,
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    witness: &RealizabilityWitness,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<RealizabilityOutcome, OperationsRefusal<O>> {
    let budget = request.budget;
    let meter = request.subject.model.simulation.limits.meter;
    let admitted = admit(operations, package, &request, false)?;
    let key = admitted.key.clone();
    let settled = match admitted.system {
        Err(outcome) => Ok(outcome),
        Ok(system) => {
            let arena = operations.arena(&system, admitted.names);
            let game = Game {
                arena,
                operations,
                max_depth: admitted.max_depth,
                max_history: admitted.max_history,
                budget,
                cancel: Cancel::new(),
            };
            game.gate(
                &key,
                witness.strategies.clone(),
                admitted.open_range,
                output_admission,
            )
        }
    };
    Ok(result(&key, metered(&meter, settled)?))
}

/// Replay `counterexample` over the request's arena by the arm [`realize`]
/// settles its own refutations with (PA-20): `None` when the request reaches
/// no arena (it settles before one, as [`realize`] settles it), else the
/// walk's agreement or the disagreement it found.
///
/// # Errors
///
/// [`RealizabilityRefusal`] as [`realize`] refuses.
pub fn replay_counterexample<O: RealizabilityOperations>(
    operations: &O,
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    counterexample: &RealizabilityCounterexample,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Option<Result<(), RealizabilityDisagreement>>, OperationsRefusal<O>> {
    let admitted = admit(operations, package, &request, false)?;
    let Ok(system) = admitted.system else {
        return Ok(None);
    };
    let arena = operations.arena(&system, admitted.names);
    Ok(Some(operations.replay_counterexample(
        &arena,
        &admitted.key,
        &admitted.root,
        counterexample,
        output_admission,
    )?))
}

/// The first pair of points of one class whose winning sets are non-empty
/// and disjoint, with a disjointness that rests on no cut action: no action
/// is left unlost at both (PA-18 (i)). No owner move exists in the profile
/// (see the module), so no earlier owner choice can avoid either history.
/// Soundness (FSpec FR-175: a role waits until its committed action is
/// enabled; the environment picks records, delivery and thread order). Let
/// a and b be two points of one class of role R with disjoint enabled sets,
/// each reached by a forced play, with every move at a and b a step of R.
/// Take any strategy profile. At a node of a forced play where the play
/// takes an environment step, no table filters it, so the environment can
/// take it. Where it takes a role step every move is that step: if the
/// role's table commits that action the environment can take the play's
/// move; if not, the role waits and nothing else can move, so the play is
/// stuck short of a terminal state and the profile loses.
/// So every profile loses or reaches both a and b. There R's table commits
/// one action c for the class; c is not enabled at a or not at b, and only
/// R can move there, so the profile is stuck there and loses. No profile
/// realizes the protocol, and the refutation is sound. Anything weaker is
/// `unforced`: refutations may be lost, never claimed wrongly.
fn forced_pair(points: &[Point]) -> Option<(&Point, &Point)> {
    points.iter().enumerate().find_map(|(at, a)| {
        points[at + 1..]
            .iter()
            .find(|b| {
                a.fixed
                    && b.fixed
                    && !a.winning.is_empty()
                    && !b.winning.is_empty()
                    && a.not_lost.is_disjoint(&b.not_lost)
            })
            .map(|b| (a, b))
    })
}

fn indistinguishable<'s, 'a, O: RealizabilityOperations>(
    nodes: &[Node],
    game: &Game<'s, 'a, O>,
    key: &ProtocolAnalysisKey,
    root: &O::Root,
    role: usize,
    a: &Point,
    b: &Point,
) -> Result<RealizabilityCounterexample, OperationsRefusal<O>>
where
    'a: 's,
{
    let (history_a, history_b) = (history(nodes, a.node), history(nodes, b.node));
    let obligation = game.operations.names(&game.arena).finish().clone();
    let position = history_a
        .steps
        .len()
        .max(history_b.steps.len())
        .saturating_sub(1);
    Ok(RealizabilityCounterexample::IndistinguishableHistories {
        key: key.clone(),
        role: game.operations.names(&game.arena).roles()[role].clone(),
        history_a,
        history_b,
        action_a: a.winning.first().cloned().unwrap_or(StrategyAction::End),
        action_b: b.winning.first().cloned().unwrap_or(StrategyAction::End),
        separating_witness: game.operations.record(root, &obligation, position)?,
        obligation,
    })
}

/// PA-18 (ii). No owner move exists in the profile, so the first lost
/// owner node has one branch: the defeating play from the first lost
/// initial state, or another lost leaf when that play is not forced, or
/// `None` when no defeating play is forced.
fn environment_defeat<'s, 'a, O: RealizabilityOperations>(
    nodes: &[Node],
    roots: &[usize],
    game: &Game<'s, 'a, O>,
    key: &ProtocolAnalysisKey,
    root: &O::Root,
) -> Result<Option<RealizabilityCounterexample>, OperationsRefusal<O>>
where
    'a: 's,
{
    // The first lost leaf along the first losing moves, else any other
    // lost leaf of the explored arena, whose play is forced.
    let first = roots
        .iter()
        .copied()
        .find(|root| nodes[*root].value == Value::Lose)
        .map(|root| defeat(nodes, root));
    let others = (0..nodes.len()).filter(|id| nodes[*id].leaf && nodes[*id].lost.is_some());
    let Some(lost) = first
        .into_iter()
        .chain(others)
        .find(|id| forced_play(nodes, *id))
    else {
        return Ok(None);
    };
    let obligation = nodes[lost]
        .lost
        .clone()
        .unwrap_or_else(|| game.operations.names(&game.arena).finish().clone());
    let play = history(nodes, lost);
    let position = play.steps.len().saturating_sub(1);
    Ok(Some(RealizabilityCounterexample::EnvironmentDefeat {
        key: key.clone(),
        defeats_per_branch: vec![BranchDefeat { play }],
        separating_witness: game.operations.record(root, &obligation, position)?,
        obligation,
    }))
}

impl<'s, 'a, O: RealizabilityOperations> Game<'s, 'a, O>
where
    'a: 's,
{
    /// The action `strategies` commit `role` to in the recomputed `class`.
    fn committed(
        &self,
        strategies: &[RoleStrategy],
        role: usize,
        class: &ObservationClass,
    ) -> Option<StrategyAction> {
        let role = &self.operations.names(&self.arena).roles()[role];
        strategies
            .iter()
            .find(|strategy| &strategy.role == role)
            .and_then(|strategy| strategy.table.get(class))
            .cloned()
    }

    /// A forced refutation settles `refuted` only after its counterexample
    /// replays over the arena; a disagreeing replay is `inconclusive`
    /// (PA-20, ADR-018 SM-7).
    #[implements("FR-573-AC-2", "FR-573-AC-3")]
    fn replayed(
        &self,
        key: &ProtocolAnalysisKey,
        root: &O::Root,
        counterexample: RealizabilityCounterexample,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Settled, OperationsRefusal<O>> {
        Ok(
            match self.operations.replay_counterexample(
                &self.arena,
                key,
                root,
                &counterexample,
                output_admission,
            )? {
                Ok(()) => Settled::Refuted(counterexample),
                Err(_) => Settled::Inconclusive(InconclusiveCause::ReplayDisagreed),
            },
        )
    }

    /// PA-19's gate over the finished table `strategies`.
    #[implements("FSpec-FR-331-AC-87")]
    fn gate(
        &self,
        key: &ProtocolAnalysisKey,
        strategies: Vec<RoleStrategy>,
        open_range: bool,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Settled, OperationsRefusal<O>> {
        let closure = match self.walk(&strategies, output_admission)? {
            Ok(closure) => closure,
            Err(WalkFailure::Limit(limit)) => return Ok(Settled::Failed(limit)),
            Err(WalkFailure::NotShown) => {
                return Ok(Settled::Inconclusive(
                    InconclusiveCause::StrategyReplayFailed,
                ))
            }
        };
        if open_range {
            return Ok(Settled::Inconclusive(InconclusiveCause::CutCount));
        }
        Ok(Settled::Proved(RealizabilityWitness {
            key: key.clone(),
            strategies,
            closure,
        }))
    }

    /// PA-19: walk every environment play against the finished table,
    /// selecting each role's action by its recomputed class, and check that
    /// every play wins with every committed action enabled.
    #[implements("FR-276-AC-7")]
    #[implements("FSpec-FR-331-AC-87")]
    fn walk(
        &self,
        strategies: &[RoleStrategy],
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Result<Closure, WalkFailure>, OperationsRefusal<O>> {
        let roles = self.operations.names(&self.arena).roles().len();
        let mut plays = 0u64;
        let mut visited = 0usize;
        // A pending state: the state, its depth and what its play showed
        // the roles.
        let initial = self
            .operations
            .system(&self.arena)
            .try_initial()
            .map_err(RealizabilityRefusal::Protocol)?;
        let mut stack: Vec<(ProtocolState<Sc>, usize, O::History)> = Vec::new();
        for state in initial.into_iter().rev() {
            stack.push((state, 0, self.operations.history(roles)));
        }
        while let Some((state, depth, seen)) = stack.pop() {
            visited += 1;
            self.poll_cancel()?;
            if let Err(limit) = charge(visited, ModelCheckLimit::MaxStates, self.budget.max_states)
            {
                return Ok(Err(WalkFailure::Limit(limit)));
            }
            let seen = self
                .operations
                .bind(&self.arena, &state, seen, output_admission)?;
            let (expansion, terminal) = self
                .operations
                .system(&self.arena)
                .successors_and_terminal(&state)?;
            if finding_value(self.operations.finding_value(&expansion.findings)).is_some()
                || self.too_long(&seen)
            {
                return Ok(Err(WalkFailure::NotShown));
            }
            // A class the table lacks matters only where the role acts.
            let observations = self.operations.observations(&seen, output_admission)?;
            let committed: Vec<Option<StrategyAction>> = observations
                .iter()
                .enumerate()
                .map(|(role, class)| self.committed(strategies, role, class))
                .collect();
            // A role whose committed action is not enabled waits while the
            // others move (FSpec FR-175: the environment cannot make a role
            // act).
            let mut allowed = Vec::new();
            for (transition, next) in expansion.successors {
                let step = self
                    .operations
                    .classify(&self.arena, &transition, output_admission)?;
                if let Some(step) = &step {
                    match &committed[step.role] {
                        Some(action) if *action == step.action => {}
                        Some(_) => continue,
                        None => return Ok(Err(WalkFailure::NotShown)),
                    }
                }
                allowed.push((next, step));
            }
            if allowed.is_empty() {
                let ended = committed
                    .iter()
                    .all(|action| action.as_ref() == Some(&StrategyAction::End));
                if terminal != TerminalClass::Intended || !ended {
                    return Ok(Err(WalkFailure::NotShown));
                }
                plays += 1;
                continue;
            }
            if exceeds(depth + 1, self.max_depth) {
                return Ok(Err(WalkFailure::NotShown));
            }
            for (next, step) in allowed.into_iter().rev() {
                stack.push((
                    next,
                    depth + 1,
                    self.operations
                        .extended(&seen, step.as_ref(), output_admission)?,
                ));
            }
        }
        Ok(Ok(Closure {
            plays,
            horizon: self.max_depth,
            closed: true,
        }))
    }
}

#[cfg(test)]
mod tests {
    use filament_contract_model::CheckedNodePathSegment;

    use super::*;

    fn send(name: &str) -> StrategyAction {
        StrategyAction::Send {
            node: CheckedNodeId {
                package: "pkg".into(),
                path: vec![CheckedNodePathSegment::Name(name.into())],
                ordinal: 0,
            },
        }
    }

    fn point<const W: usize, const N: usize>(
        winning: [StrategyAction; W],
        not_lost: [StrategyAction; N],
    ) -> Point {
        Point {
            node: 0,
            winning: winning.into(),
            not_lost: not_lost.into(),
            fixed: true,
        }
    }

    /// PA-14: an evaluation-meter stop of the arena is the result's own
    /// `failed` outcome, naming the counter and the value in force; any
    /// other stop stays a refusal.
    #[ix_trace_rs::trace("TC-1413", "FR-573-AC-5")]
    #[test]
    fn an_evaluation_meter_stop_fails_the_run_naming_the_counter() {
        let meter = ScalarLimits {
            integer_bits: 1,
            decimal_digits: 1,
            scale_expansion: 1,
            text_input_bytes: 1,
            text_scalars: 1,
            normalized_scalars: 1,
            unit_edges: 1,
            value_occurrences: 1,
            work_units: 7,
            result_units: 1,
            projection_bytes: 1,
        };
        let stop = |limit| {
            Err(RealizabilityRefusal::<std::convert::Infallible>::Stopped(
                ExpansionStop {
                    allocation_requested: None,
                    cause: filament_semantic_value::catalog::CatalogCode::new(
                        "resource_exhausted",
                        "insufficient-next-charge",
                    ),
                    limit,
                },
            ))
        };
        let counter = filament_exact::LimitKind::WorkUnits;
        assert!(
            matches!(metered(&meter, stop(Some(ExpansionLimit::EvaluationMeter(counter)))).ok(), Some(Settled::Failed(RunLimit { limit: ModelCheckLimit::EvaluationMeter { counter: actual }, value: 7 })) if actual == counter)
        );
        assert!(matches!(
            metered(&meter, stop(Some(ExpansionLimit::MaxCandidates))),
            Err(RealizabilityRefusal::Stopped(_))
        ));
    }

    /// PA-18 (i): disjoint winning sets force a refutation only when the
    /// disjointness rests on no action a cut left open. Two `parallel`
    /// sends of one role, one of them cut at the horizon at the first
    /// history and winning at the second, force nothing.
    #[test]
    fn a_disjointness_resting_on_a_cut_action_is_not_forced() {
        let (x, y) = (send("X"), send("Y"));
        let cut = [
            point([x.clone()], [x.clone(), y.clone()]),
            point([y.clone()], [y.clone()]),
        ];
        assert!(forced_pair(&cut).is_none());
        let decided = [point([x.clone()], [x]), point([y.clone()], [y])];
        assert!(forced_pair(&decided).is_some());
    }
}
