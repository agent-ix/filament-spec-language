// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked protocol's identity types: [`ProtocolNodeId`], the S3-level
//! [`BoundAttempt`] and the lowered [`CheckedAttempt`] and
//! [`CheckedProtocol`] (FR-113 Outputs, FR-114 Outputs).

use crate::check::protocol_controls::CheckedChannel;
use crate::check::protocol_obligation::CheckedObligations;
use crate::check::state_clause::{ClauseOperation, PopulationDomain};
use filament_semantic_value::node_table::{
    standalone, DebugTable, DebugWith, NodeKeyDebug, NodeList, With,
};
use ix_trace_rs::implements;

/// The identity of one static protocol node: its index into the
/// declaration's own [`ProtocolDeclarationForm::declarations`](fsl_forms::ProtocolDeclarationForm::declarations) (FR-113
/// Outputs: "recorded on the checked protocol by that node's identity"). No
/// later stage recovers a target from a name.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ProtocolNodeId(pub usize);

/// FR-390's checked identity map for one emitted protocol. The S3 checked
/// bodies remain authoritative; these keys only connect the S4 node
/// identities to those bodies for selection.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct CheckedProtocolNodeKeys {
    /// The emitted `protocol_clause` node.
    pub clause: Option<filament_exact::NodeKey>,
    /// Run-tree and finish nodes, by their S3 declaration identity.
    pub nodes: std::collections::BTreeMap<ProtocolNodeId, filament_exact::NodeKey>,
    /// Channel nodes, by declared channel name.
    pub channels: std::collections::BTreeMap<String, filament_exact::NodeKey>,
    /// Role nodes, by declared role name.
    pub roles: std::collections::BTreeMap<String, filament_exact::NodeKey>,
    /// Compensation nodes, by the checked template's index in the protocol's
    /// compensation obligations: the declared identity, never a position in
    /// a differently ordered list.
    pub compensations: std::collections::BTreeMap<usize, filament_exact::NodeKey>,
    /// The terminal obligation node, when the protocol declares one.
    pub terminal: Option<filament_exact::NodeKey>,
    /// Parameter identities emitted for this protocol, including nested
    /// expression binders. A slot's checked local reads select only the
    /// entries in scope for that expression.
    pub binders: Vec<CheckedProtocolBinderKey>,
    /// Exact parameter identities for each checked protocol expression,
    /// keyed by source location to distinguish same-named binders in other
    /// slots.
    pub expressions: Vec<CheckedProtocolExpressionBindings>,
}

impl DebugWith for CheckedProtocolNodeKeys {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            clause,
            nodes,
            channels,
            roles,
            compensations,
            terminal,
            binders,
            expressions,
        } = self;
        f.debug_struct("CheckedProtocolNodeKeys")
            .field(
                "clause",
                &clause.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field(
                "nodes",
                &nodes
                    .iter()
                    .map(|(key, value)| (key, NodeKeyDebug(value, table)))
                    .collect::<Vec<_>>(),
            )
            .field(
                "channels",
                &channels
                    .iter()
                    .map(|(key, value)| (key, NodeKeyDebug(value, table)))
                    .collect::<Vec<_>>(),
            )
            .field(
                "roles",
                &roles
                    .iter()
                    .map(|(key, value)| (key, NodeKeyDebug(value, table)))
                    .collect::<Vec<_>>(),
            )
            .field(
                "compensations",
                &compensations
                    .iter()
                    .map(|(key, value)| (key, NodeKeyDebug(value, table)))
                    .collect::<Vec<_>>(),
            )
            .field(
                "terminal",
                &terminal.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("binders", &With(binders, table))
            .field("expressions", &With(expressions, table))
            .finish()
    }
}

impl std::fmt::Debug for CheckedProtocolNodeKeys {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// One keyed protocol expression binder, retained for FR-390 supply
/// admission and local-frame construction.
#[derive(Clone, Eq, PartialEq)]
pub struct CheckedProtocolBinderKey {
    /// The authored binder name.
    pub name: String,
    /// The FR-464 binder level.
    pub level: usize,
    /// The static protocol declaration that introduced this binder. Input,
    /// activation, capture, and expression-local binders have no such node.
    /// This distinguishes binders with the same name and level on separate
    /// control paths.
    pub introducing: Option<ProtocolNodeId>,
    /// The `value`/`parameter` node key used by the expression graph.
    pub node: filament_exact::NodeKey,
    /// The checked semantic type node key.
    pub semantic_type: filament_exact::NodeKey,
}

impl DebugWith for CheckedProtocolBinderKey {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            name,
            level,
            introducing,
            node,
            semantic_type,
        } = self;
        f.debug_struct("CheckedProtocolBinderKey")
            .field("name", &name)
            .field("level", &level)
            .field("introducing", &introducing)
            .field("node", &NodeKeyDebug(node, table))
            .field("semantic_type", &NodeKeyDebug(semantic_type, table))
            .finish()
    }
}

impl std::fmt::Debug for CheckedProtocolBinderKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// Parameter identities captured while lowering one checked protocol body.
#[derive(Clone, Eq, PartialEq)]
pub struct CheckedProtocolExpressionBindings {
    /// The checked body's root source location.
    pub location: filament_semantic_value::location::ExpressionLocation,
    /// Its parameter identities in local-slot order.
    pub binders: Vec<CheckedProtocolBinderKey>,
}

filament_semantic_value::debug_with_struct!(CheckedProtocolExpressionBindings, "CheckedProtocolExpressionBindings" { location: plain, binders: with });

/// One protocol `attempt` FR-114's own S3 binding checked: its resolved
/// operation (already resolved by the FR-091 assembler, `AttemptDeclaration`
/// -- this only checks its `contracts` list against it) and each `contracts`
/// entry's own index into the package's `state_clauses`, in list order.
/// Everything S4 ([`super::super::lowering::Lowering::protocol_attempt`]) needs to
/// mint the operation's anchor and frame node identity, and to name each
/// contract's own checked identity.
#[derive(Clone, Debug)]
pub(crate) struct BoundAttempt {
    /// The index into the owning `ProtocolDeclarationForm::declarations` of
    /// this attempt's own static declaration.
    pub declaration: usize,
    /// The resolved operation `on M::T::op` names.
    pub operation: ClauseOperation,
    /// The object type `on M::T::op` names: the type of the attempt's
    /// receiver.
    pub receiver: filament_exact::EffectiveId,
    /// The population domain of the type declaring the operation.
    pub frame_population: Option<PopulationDomain>,
    /// Each `contracts` entry, resolved to the index of the unit's own
    /// `state_clauses` it names, in source order.
    pub contracts: Vec<usize>,
}

/// One protocol `attempt`, fully checked (FR-114 "Outputs"): the
/// identity of its operation's `state`/`operation_anchor` node and
/// `state`/`frame` node (FR-105), and the identity of each state clause its
/// `contracts` list names, in list order. The frame's own entries are never
/// copied here (FR-114: "SHALL record the attempt's frame only by the
/// frame node's identity, and SHALL NOT copy the frame's entries into the
/// attempt"). `check::mod`'s own pipeline fills this in once S4 (lowering)
/// mints the identities; `check` itself returns an empty list here (see
/// its own `Vec<BoundAttempt>` return value for the S3-level binding).
#[derive(Clone, Eq, PartialEq)]
pub struct CheckedAttempt {
    /// The index into the owning `ProtocolDeclarationForm::declarations` of
    /// this attempt's own static declaration.
    pub declaration: usize,
    /// The resolved operation `on M::T::op` names: the type that declares
    /// it and its declaration, which FR-120's application of the attempt
    /// reads (ADR-027 TS-3).
    pub operation: ClauseOperation,
    /// The object type `on M::T::op` names: the type of the attempt's
    /// receiver.
    pub receiver: filament_exact::EffectiveId,
    /// The operation's `operation_anchor` node identity.
    pub anchor: filament_exact::NodeKey,
    /// The operation's `frame` node identity.
    pub frame: filament_exact::NodeKey,
    /// Each `contracts` entry's own checked state-clause identity, in list
    /// order.
    pub contracts: Vec<filament_exact::NodeKey>,
}

impl DebugWith for CheckedAttempt {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            declaration,
            operation,
            receiver,
            anchor,
            frame,
            contracts,
        } = self;
        f.debug_struct("CheckedAttempt")
            .field("declaration", &declaration)
            .field("operation", &operation)
            .field("receiver", &receiver)
            .field("anchor", &NodeKeyDebug(anchor, table))
            .field("frame", &NodeKeyDebug(frame, table))
            .field("contracts", &NodeList(contracts.iter(), table))
            .finish()
    }
}

impl std::fmt::Debug for CheckedAttempt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// One checked side-effect-free recommendation node (FR-218, FR-206).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedRecommendation {
    /// The protocol declaration index of the recommendation control.
    pub declaration: usize,
    /// The role the recommendation names.
    pub role: String,
    /// The resolved operation.
    pub operation: ClauseOperation,
    /// The object type of the operation receiver.
    pub receiver: filament_exact::EffectiveId,
    /// The operation's `operation_anchor` node.
    pub anchor: filament_exact::NodeKey,
    /// The contracts named by the recommendation.
    pub contracts: Vec<filament_exact::NodeKey>,
}

/// One protocol declaration FR-113 has checked: every scoped anchor's
/// resolved target, in the same order as the form's own `scoped_anchors`.
/// `attempts` starts empty: `check` checks FR-114's `contracts` binding
/// (its own `Vec<BoundAttempt>` return value) but mints no node identity,
/// since that needs S4 (lowering); `check::mod`'s own pipeline fills
/// `attempts` in once it does.
#[derive(Clone)]
pub struct CheckedProtocol {
    /// The declared protocol name.
    pub name: String,
    /// `resolved_anchors[i]` is the identity `scoped_anchors[i]` resolved
    /// to.
    pub resolved_anchors: Vec<ProtocolNodeId>,
    /// Every `attempt`'s own fully checked binding, filled in after S4.
    pub attempts: Vec<CheckedAttempt>,
    /// Every checked recommendation, separate from state-changing attempts.
    pub recommendations: Vec<CheckedRecommendation>,
    /// The protocol's activation, captures and compensation templates
    /// (FR-381), filled in by `check::mod`'s own pipeline once their
    /// expressions are checked.
    pub obligations: CheckedObligations,
    /// Every channel with its premises, in source order (FR-218 "Channels").
    pub channels: Vec<CheckedChannel>,
    /// The `run` control tree (FR-218 "Outputs").
    pub controls: CheckedControlTree,
    /// The compiled causal edge relation, the `repeat` back edges included
    /// (FR-218 "Outputs").
    pub edges: Vec<CausalEdge>,
    /// Every checked slot of the `run` tree and `finish` -- node bodies,
    /// each `choice` and `repeat` with its owner, visible facts and guards
    /// -- and each binder's readers (FR-218 "Scopes", "Choice and repeat
    /// decisions"), filled in by `check::mod`'s own pipeline once the slots
    /// are checked.
    pub slots: crate::check::protocol_slots::CheckedSlots,
    /// The operation nodes each `compensate` template is bound to,
    /// index-aligned with `obligations.compensations`, filled in after S4
    /// (FR-381 "Compensation registration").
    pub compensation_operations: Vec<CheckedOperationNodes>,
    /// Every `await` with its clock and window, in source order (FSpec
    /// FR-466 `await` layout).
    pub awaits: Vec<CheckedAwait>,
    /// Every `requires temporal` requirement, each bound to its temporal
    /// clause, once per clause in the order of its first requirement
    /// (FR-218 "Requirements"), filled in by `check::mod`'s own pipeline.
    pub requirements: Vec<crate::check::protocol_requirement::CheckedRequirement>,
    /// Every `relationship` member, bound to its model relationship, in
    /// source order (FR-218 "Relationships"), filled in by `check::mod`'s
    /// own pipeline before the slots, whose `related by` ends read it.
    pub relationships: Vec<crate::check::protocol_relationship::CheckedRelationship>,
    /// Every `parallel`'s source memory default, every `fence` and every
    /// attempt's access class and ordering (FR-219, FR-220), filled in by
    /// `check::mod`'s own pipeline.
    pub memory: crate::check::protocol_memory::CheckedMemory,
    /// Every role, in source order, with the object type it is `on` or
    /// `each` (ADR-027 PS-1: the subject binds each static role).
    pub roles: Vec<CheckedRole>,
    /// Every `parallel`'s join as written: its policy, the labels it awaits
    /// and its `outstanding` rule (ADR-027 ST-7), in source order.
    pub parallels: Vec<CheckedParallel>,
    /// Predicate joins awaiting function-node identities from S4.
    pub(crate) pending_predicate_joins: Vec<PendingPredicateJoin>,
    /// The clause's own node, filled in after S4; `None` for a clause the
    /// package writes no node for.
    pub(crate) node: Option<filament_exact::NodeKey>,
    /// The emitted terminal-member node, kept separate because a checked
    /// clause key can be reused while its terminal member changes.
    pub(crate) terminal_node: Option<filament_exact::NodeKey>,
    /// The `finish` node and its name (ADR-027 ST-9); `None` only for a
    /// form that declares none, which the grammar does not admit.
    pub finish: Option<(ProtocolNodeId, String)>,
    /// Each `send` and `receive` with the channel it is written `via`, in
    /// declaration order (ADR-027 ST-3, ST-4).
    pub vias: Vec<CheckedVia>,
    /// The role that owns each node a role acts at, in node order: an
    /// `attempt` or `event` written `by` it, a `send` (its channel's `from`
    /// role), a `receive` (its channel's `to` role), and a `choice` or
    /// `repeat` it decides (ADR-027 RR-2, RR-4; FR-218 "Scopes"), filled in
    /// by `check::mod`'s own pipeline once the channels are checked.
    pub owners: Vec<CheckedOwner>,
}

impl DebugWith for CheckedProtocol {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            name,
            resolved_anchors,
            attempts,
            recommendations,
            obligations,
            channels,
            controls,
            edges,
            slots,
            compensation_operations,
            awaits,
            requirements,
            relationships,
            memory,
            roles,
            parallels,
            pending_predicate_joins,
            node,
            terminal_node,
            finish,
            vias,
            owners,
        } = self;
        f.debug_struct("CheckedProtocol")
            .field("name", &name)
            .field("resolved_anchors", &resolved_anchors)
            .field("attempts", &With(attempts, table))
            .field("recommendations", &recommendations)
            .field("obligations", &obligations)
            .field("channels", &channels)
            .field("controls", &controls)
            .field("edges", &edges)
            .field("slots", &slots)
            .field(
                "compensation_operations",
                &With(compensation_operations, table),
            )
            .field("awaits", &awaits)
            .field("requirements", &requirements)
            .field("relationships", &relationships)
            .field("memory", &memory)
            .field("roles", &roles)
            .field("parallels", &parallels)
            .field("pending_predicate_joins", &pending_predicate_joins)
            .field("node", &node.as_ref().map(|key| NodeKeyDebug(key, table)))
            .field(
                "terminal_node",
                &terminal_node.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("finish", &finish)
            .field("vias", &vias)
            .field("owners", &owners)
            .finish()
    }
}

impl std::fmt::Debug for CheckedProtocol {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl CheckedProtocol {
    /// The clause's own node: the anchor of its protocol subject's derived
    /// items (FSpec FR-368 "Claim and anchor of a derived or refinement
    /// item"). `None` for a checked clause of a unit that selects no
    /// protocol profile, which writes no node for it (FSpec FR-322
    /// "Properties", FR-368-AC-24).
    pub fn node(&self) -> Option<filament_exact::NodeKey> {
        self.node.clone()
    }

    /// The emitted terminal-member identity for this checked clause, when
    /// it declares one.
    #[implements("FR-205-AC-1")]
    pub fn terminal_node(&self) -> Option<filament_exact::NodeKey> {
        self.terminal_node.clone()
    }
}

/// Predicate join data held privately until the named function has a node key.
#[derive(Clone, Debug)]
pub(crate) struct PendingPredicateJoin {
    pub(crate) node: ProtocolNodeId,
    pub(crate) name: String,
    /// The named function's declaration index among the unit's
    /// signatures, which lowering keys before the protocol (FR-093).
    pub(crate) function: usize,
    pub(crate) joined: Vec<String>,
    pub(crate) outstanding: Option<CheckedOutstanding>,
}

/// A node and the role that owns it (ADR-027 RR-2).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedOwner {
    /// The owned node.
    pub node: ProtocolNodeId,
    /// The index of the owning role among the protocol's roles.
    pub role: usize,
}

/// One `send` or `receive` and the channel it is written `via` (ADR-027
/// ST-3, ST-4: the queue a message step appends to or takes from).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedVia {
    /// The `send` or `receive` node.
    pub node: ProtocolNodeId,
    /// The channel's declared name.
    pub channel: String,
}

/// One role of a checked protocol (ADR-027 PS-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedRole {
    /// The declared role name.
    pub name: String,
    /// The object type the role is `on` or `each`; `None` for a role bound
    /// statically to a whole model or a name the controls check refuses.
    pub context: Option<filament_exact::EffectiveId>,
    /// Exact selected model declaration when a role is bound to a systems
    /// Port; `None` for value-type and whole-model roles.
    pub model_member: Option<filament_checked::key::DeclarationKey>,
    /// The selected package when a static role is `on` a model alias, or
    /// when a Port role is written `on M::X` (the model that owns the Port).
    /// A qualified role that is not a Port has `None`. This retains the
    /// model binding identity for checked protocol consumers.
    pub model_selection: Option<String>,
    /// Whether the role is replicated (`each`).
    pub replicated: bool,
    /// Whether the role has the source-level observe-only boundary.
    pub observe_only: bool,
}

/// One `parallel`'s join as written (ADR-027 ST-7, FSpec FR-171).
#[derive(Clone, Eq, PartialEq)]
pub struct CheckedParallel {
    /// The `parallel` control.
    pub node: ProtocolNodeId,
    /// The join policy.
    pub policy: CheckedJoinPolicy,
    /// The branch labels the join awaits, each once, in source order.
    pub joined: Vec<String>,
    /// The `outstanding` rule; `None` when the source writes none, which
    /// carries no default (FSpec FR-466).
    pub outstanding: Option<CheckedOutstanding>,
}

filament_semantic_value::debug_with_struct!(CheckedParallel, "CheckedParallel" { node: plain, policy: with, joined: plain, outstanding: plain });

/// A checked join policy (FSpec FR-171).
#[derive(Clone, Eq, PartialEq)]
pub enum CheckedJoinPolicy {
    /// `join all`.
    All,
    /// `join any`.
    Any,
    /// `join quorum(n)`.
    Quorum(u64),
    /// `join predicate(name)`, holding the checked function identity once
    /// function-node keying completes.
    Predicate {
        /// The checked function node key.
        function: filament_exact::NodeKey,
    },
}

impl DebugWith for CheckedJoinPolicy {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::All => f.write_str("All"),
            Self::Any => f.write_str("Any"),
            Self::Quorum(value0) => f.debug_tuple("Quorum").field(&value0).finish(),
            Self::Predicate { function } => f
                .debug_struct("Predicate")
                .field("function", &NodeKeyDebug(function, table))
                .finish(),
        }
    }
}

impl std::fmt::Debug for CheckedJoinPolicy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// What a join does with the branches it leaves outstanding (FSpec FR-228).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckedOutstanding {
    /// `outstanding continue`: they keep running.
    Continue,
    /// `outstanding cancel`: they are cancelled in the join step.
    Cancel,
}

/// How a protocol system walks one checked control (ADR-027 FO-1, §2.2):
/// the structural move it takes through it or the step it rests at. A
/// construct no protocol system steps yet is named by its keyword.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ControlStep {
    /// A `sequence`: its children in authored order.
    Sequence,
    /// A `branch` of a `parallel`: its one body.
    Branch,
    /// A `parallel`: the `fork` and `join` steps.
    Parallel,
    /// An `attempt`: ST-1.
    Attempt,
    /// A `choice`: the one case whose guard is true.
    Choice,
    /// A `case` of a `choice`: its one body.
    Case,
    /// A `repeat`: its guard, its body and its `exhausted` control.
    Repeat,
    /// An `await`: its matched event's step or `timeout` (ST-8).
    Await,
    /// A `check`: continue while true, rest while false.
    Check,
    /// A `send`: ST-3.
    Send,
    /// A `receive`: ST-4.
    Receive,
    /// An `effect`, a domain `event` or a `commit`: ST-2.
    Event,
    /// A `fence`: its memory model's fence step (ADR-027 SE-5).
    Fence,
    /// A protocol's final `finish` step (ST-9).
    Finish,
    /// A compensation template, whose threads are stepped by the protocol
    /// evaluator (FR-427).
    CompensateTemplate,
    /// Another construct, by its keyword.
    Unstepped(&'static str),
}

impl CheckedControl {
    /// How a protocol system walks this control.
    pub fn step(&self) -> ControlStep {
        use filament_semantic_value::protocol::ProtocolNodeKind as K;
        match self.kind {
            K::Sequence => ControlStep::Sequence,
            K::Branch => ControlStep::Branch,
            K::Parallel => ControlStep::Parallel,
            K::Attempt => ControlStep::Attempt,
            K::Choice => ControlStep::Choice,
            K::Case => ControlStep::Case,
            K::Repeat => ControlStep::Repeat,
            K::Await => ControlStep::Await,
            K::Check => ControlStep::Check,
            K::Send => ControlStep::Send,
            K::Receive => ControlStep::Receive,
            K::Effect | K::Event | K::Commit => ControlStep::Event,
            K::Fence => ControlStep::Fence,
            K::Finish => ControlStep::Finish,
            K::CompensateTemplate => ControlStep::CompensateTemplate,
        }
    }
}

/// One checked `await` (FSpec FR-466 `await` layout): its node, the clock
/// role it reads and its closed activation-relative `within` window.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedAwait {
    /// The `await` control.
    pub node: ProtocolNodeId,
    /// The declared control name.
    pub name: String,
    /// The whole `await` declaration, the exact locus a clock selection names.
    pub span: fsl_foundation::Span,
    /// The `clock "<string>"` text: the clock role.
    pub clock: String,
    /// The `within [lower, upper]` window, `lower <= upper`.
    pub within: crate::check::protocol_obligation::CheckedDeadline,
    /// The temporal profile the `await` reads its clock role under (FSpec
    /// FR-464 "Profiles and laws"): the one its `using` alias names when that
    /// is a temporal profile, otherwise the unit's first. `None` only when
    /// the header selects none, which the check refuses.
    pub profile: Option<crate::check::profile::TemporalProfile>,
}

/// One port of a control (FR-218 "Outputs", FSpec FR-464 "Derived causal
/// relation"): every control of the `run` tree has an enter and an exit
/// port, and a leaf control is entered before it exits.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Port {
    /// The point at which the control is entered.
    Enter,
    /// The point at which the control is left.
    Exit,
}

/// One port of one control node.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PortRef {
    /// The control the port belongs to.
    pub node: ProtocolNodeId,
    /// Which of its two ports.
    pub port: Port,
}

/// Which rule of the compiled edge relation an edge comes from (FSpec
/// FR-464 "Derived causal relation").
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum EdgeKind {
    /// Into, through and out of a `sequence`'s children in authored order.
    Sequence,
    /// Into each case body of a `choice` or branch body of a `parallel`,
    /// and out of each case body.
    Branch,
    /// Out of each branch body a `parallel`'s join list names.
    Join,
    /// Into and out of a `repeat`'s body and its `exhausted` control.
    RepeatProgress,
    /// A `repeat`'s back edge, from the exit of its body to its entry: the
    /// one edge kind the acyclicity rule leaves out.
    RepeatBack,
    /// Into an `await`'s matched event, from it into `then`, and out of
    /// `then`.
    AwaitSuccess,
    /// Into and out of an `await`'s `timeout` control.
    AwaitTimeout,
    /// From the control an `await`'s `after` names to the `await`.
    AwaitAnchor,
    /// From a `send` to each `receive` whose `of` names it.
    Message,
    /// From an `attempt` to each `effect` whose `of` names it.
    Effect,
}

/// One edge of the compiled causal edge relation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CausalEdge {
    /// The rule the edge comes from.
    pub kind: EdgeKind,
    /// The source port.
    pub from: PortRef,
    /// The target port.
    pub to: PortRef,
}

/// One node of the checked control tree: a control, a `branch` or a `case`
/// of the `run` tree, with the labels of the controls that hold it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedControl {
    /// The node.
    pub node: ProtocolNodeId,
    /// Its kind.
    pub kind: filament_semantic_value::protocol::ProtocolNodeKind,
    /// Its own name.
    pub name: String,
    /// The names of the nodes from the `run` root down to and including
    /// this one.
    pub path: Vec<String>,
    /// Its direct children, in authored order.
    pub children: Vec<ProtocolNodeId>,
    /// Whether this control starts an observe-only boundary.
    pub observe_only: bool,
}

/// The checked control tree of a protocol's `run` control (FR-218
/// "Outputs"), in tree order: each node before its children, children in
/// authored order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CheckedControlTree {
    /// Every node of the tree, in tree order; the first is the root.
    pub controls: Vec<CheckedControl>,
}

impl CheckedControlTree {
    /// The tree's root, the `run` control.
    pub fn root(&self) -> Option<&CheckedControl> {
        self.controls.first()
    }

    /// The tree node of `node`, when it is in the tree.
    pub fn control(&self, node: ProtocolNodeId) -> Option<&CheckedControl> {
        self.controls.iter().find(|control| control.node == node)
    }

    /// The tree node whose path is `path`.
    pub fn at_path(&self, path: &[&str]) -> Option<&CheckedControl> {
        self.controls.iter().find(|control| {
            control
                .path
                .iter()
                .map(String::as_str)
                .eq(path.iter().copied())
        })
    }
}

/// The operation's shared anchor and frame node a `compensate` template is
/// bound to (FR-381 "Compensation registration"), the nodes every attempt
/// and template naming the operation share.
#[derive(Clone, Eq, PartialEq)]
pub struct CheckedOperationNodes {
    /// The operation's `operation_anchor` node identity.
    pub anchor: filament_exact::NodeKey,
    /// The operation's `frame` node identity.
    pub frame: filament_exact::NodeKey,
}

impl DebugWith for CheckedOperationNodes {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self { anchor, frame } = self;
        f.debug_struct("CheckedOperationNodes")
            .field("anchor", &NodeKeyDebug(anchor, table))
            .field("frame", &NodeKeyDebug(frame, table))
            .finish()
    }
}

impl std::fmt::Debug for CheckedOperationNodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}
