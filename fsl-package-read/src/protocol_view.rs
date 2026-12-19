// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-519: the protocol read surface of an admitted `filament.checked-package/v3`.
//!
//! The protocol is carried by `protocol` nodes alone (FSpec FR-464 to
//! FR-466); the causal relation is carried by no node and is derived here from
//! the control tree and the cross-references by FSpec FR-464 "Derived causal
//! relation". This module reads the borrowed [`IrCheckedPackage`] Contract IR
//! has already admitted; it never reads package bytes and wraps no reader.
//!
//! The records FSL's record-to-node map marks Ended (FR-519-AC-9) name nothing here: an
//! `ExportRef`, an `ArtifactKind`, a `Revision`, a `Language` and a `Definition`
//! table each fail to resolve.
//!
//! The control: the names the module does export resolve.
//!
//! ```
//! use fsl_package_read::protocol_view::{ControlOperation, Delivery, ViewRefusal};
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_package_read::protocol_view::ExportRef;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_package_read::protocol_view::ArtifactKind;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_package_read::protocol_view::Revision;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_package_read::protocol_view::Language;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_package_read::protocol_view::Definition;
//! ```
//!
//! A window binding has no view (FR-519-AC-13): it is an evaluation input.
//!
//! ```compile_fail,E0432
//! use fsl_package_read::protocol_view::Window;
//! ```
//!
//! A read answers [`ViewRefusal`] when the package lacks a member the node
//! layout states, naming the node and the member, and never returns a partial
//! view or relation.

use filament_checked::model::protocol::ProtocolNodeId;
use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::{
    CheckedArtifactRef, CheckedDependencySelection, CheckedNodeId, CheckedNodeKind,
    CheckedOperationMember, CheckedPackageLock, CheckedPackage as IrCheckedPackage, CheckedProtocolActivationRow,
    CheckedSelectionRole, CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedSourceRef,
    CheckedTerm, LiteralKind, ProtocolForm, TemporalBinding,
};
use filament_semantic_value::protocol::LossSelector;
use ix_trace_rs::implements;

use filament_checked::model::protocol::{EdgeKind, Port};

mod preparation;
pub(crate) use preparation::ControlSiteFailure;

type Node = CheckedSemanticNodeV2;

/// Why a protocol read produced no view.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ViewRefusal {
    /// The node is absent from the package, or is not a `protocol` node.
    #[error("the package holds no protocol node {node:?}")]
    UnknownProtocol {
        /// The node id asked for.
        node: CheckedNodeId,
    },
    /// The node is a `protocol` node of another form, such as a
    /// `protocol_reference` carrier, not a `protocol_clause`.
    #[error("the protocol node {node:?} is not a protocol clause")]
    NotAProtocolClause {
        /// The node id asked for.
        node: CheckedNodeId,
    },
    /// The node is absent from the package, or is not a compensation.
    #[error("the package holds no compensation node {node:?}")]
    NotACompensation {
        /// The node id asked for.
        node: CheckedNodeId,
    },
    /// The node lacks a member its layout states.
    #[error("the node {node:?} carries no {member}")]
    MissingMember {
        /// The node that should hold the member.
        node: CheckedNodeId,
        /// The layout's name for the member.
        member: &'static str,
    },
    /// The node holds the member in a shape its layout does not state.
    #[error("the node {node:?} carries {member} in a shape its layout does not state")]
    MalformedMember {
        /// The node holding the member.
        node: CheckedNodeId,
        /// The layout's name for the member.
        member: &'static str,
    },
    /// The package lock lacks a selection the view was asked for.
    #[error("the package lock holds no {member} named {name}")]
    MissingSelection {
        /// The lock member kind.
        member: &'static str,
        /// The identity asked for.
        name: String,
    },
}

/// One port of one control node of the causal relation.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct PortRef {
    /// The control the port belongs to.
    pub node: CheckedNodeId,
    /// Which of its two ports.
    pub port: Port,
}

/// One edge of the derived causal relation.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ProtocolCausalEdge {
    /// The source port.
    pub from: PortRef,
    /// The target port.
    pub to: PortRef,
    /// The rule of FSpec FR-464 the edge comes from.
    pub kind: EdgeKind,
}

/// The causal relation of one protocol clause: strictly ascending and free of
/// duplicates, the `repeat` back edges included.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CausalRelation {
    edges: Vec<ProtocolCausalEdge>,
}

impl CausalRelation {
    /// The edges, strictly ascending by source port, target port and kind.
    pub fn edges(&self) -> &[ProtocolCausalEdge] {
        &self.edges
    }
}

/// The operator a `protocol` node's body applies (FSpec FR-464 "Operator
/// catalog").
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ControlOperation {
    /// The clause.
    Protocol,
    /// A role.
    Role,
    /// A channel.
    Channel,
    /// A channel's queue.
    Queue,
    /// The `finish` obligation.
    Finish,
    /// The `terminal` obligation.
    Terminal,
    /// A `sequence` control.
    Sequence,
    /// A `choice` control.
    Choice,
    /// A `parallel` control.
    Parallel,
    /// A `repeat` control.
    Repeat,
    /// An `await` control.
    Await,
    /// A `check` control.
    Check,
    /// A `send` control.
    Send,
    /// A `receive` control.
    Receive,
    /// An `attempt` control.
    Attempt,
    /// A side-effect-free `recommend` control.
    Recommend,
    /// An `effect` control.
    Effect,
    /// An `event` control.
    Event,
    /// A `commit` control.
    Commit,
    /// A `fence` control.
    Fence,
    /// A compensation template.
    Compensate,
}

impl ControlOperation {
    /// The control form a wire word names, `None` for any other word.
    #[ix_trace_rs::string_edge]
    fn from_wire(text: &str) -> Option<Self> {
        Some(match text {
            "protocol" => Self::Protocol,
            "role" => Self::Role,
            "channel" => Self::Channel,
            "queue" => Self::Queue,
            "finish" => Self::Finish,
            "terminal" => Self::Terminal,
            "sequence" => Self::Sequence,
            "choice" => Self::Choice,
            "parallel" => Self::Parallel,
            "repeat" => Self::Repeat,
            "await" => Self::Await,
            "check" => Self::Check,
            "send" => Self::Send,
            "receive" => Self::Receive,
            "attempt" => Self::Attempt,
            "recommend" => Self::Recommend,
            "effect" => Self::Effect,
            "event" => Self::Event,
            "commit" => Self::Commit,
            "fence" => Self::Fence,
            "compensate" => Self::Compensate,
            _ => return None,
        })
    }
}

/// A clause's `scheduling` member when it is written.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scheduling {
    /// `scheduling adversarial`.
    Adversarial,
}

/// The nodes of one protocol clause, in the order the nodes carry them.
#[derive(Clone, Debug)]
pub struct ProtocolView<'p> {
    clause: &'p CheckedNodeId,
    roles: Vec<&'p CheckedNodeId>,
    channels: Vec<&'p CheckedNodeId>,
    queues: Vec<&'p CheckedNodeId>,
    controls: Vec<&'p CheckedNodeId>,
    compensations: Vec<&'p CheckedNodeId>,
    requirements: Vec<&'p CheckedNodeId>,
    run: &'p CheckedNodeId,
    over: &'p CheckedNodeId,
    finish: &'p CheckedNodeId,
    terminal: Option<&'p CheckedNodeId>,
    scheduling: Option<Scheduling>,
    activation: Vec<CheckedProtocolActivationRow>,
    activation_kind: ClauseActivation,
}

/// One checked control node and its closed, package-read body shape. This is
/// the package-side execution form: it carries the admitted node identity and
/// references directly, without borrowing a source `CheckedProtocol`.
#[derive(Clone, Debug)]
pub struct ProtocolControlView<'p> {
    /// The admitted declaration ordinal, including leading compensation
    /// templates and structural branch/case declarations. The defensive
    /// fallback uses the physical tree position when regions are absent;
    /// reader admission still requires declaration provenance.
    /// Use identity lookup instead of indexing the control vector with this value.
    pub id: ProtocolNodeId,
    /// The checked package node for this control.
    pub node: &'p CheckedSemanticNodeV2,
    /// The closed operator carried by the node.
    pub operation: ControlOperation,
    /// The node's static declaration path, used for memory selection and
    /// trace identity.
    pub path: Vec<String>,
    /// The source memory default of a `parallel`, if it was authored.
    pub memory: Option<filament_semantic_value::memory::MemoryModelName>,
    /// The operation-specific structural body.
    pub body: ControlBody<'p>,
}

/// One package-native role binding and its replication bound.
#[derive(Clone, Debug)]
pub struct ProtocolRoleView<'p> {
    /// The checked package role node.
    pub node: &'p CheckedSemanticNodeV2,
    /// Its static declaration path.
    pub path: Vec<String>,
    /// The model selected by the role: a type node, or the whole model's
    /// selected package identity as FR-383 writes it.
    pub model: ProtocolRoleModel<'p>,
    /// Whether the role is replicated.
    pub replicated: bool,
    /// The authored maximum for a replicated role, if any.
    pub maximum: Option<u64>,
}

/// A protocol role selects either a model type or the selected model itself.
#[derive(Clone, Copy, Debug)]
pub enum ProtocolRoleModel<'p> {
    /// A selected model type node.
    Type(&'p CheckedNodeId),
    /// The whole model's selected package identity.
    WholeModel(&'p str),
}

/// The package-native structural form of one protocol declaration.
#[derive(Clone, Debug)]
pub struct ProtocolExecutionView<'p> {
    /// The declared protocol name.
    pub name: String,
    /// The protocol's clause, role, channel and control topology.
    pub protocol: ProtocolView<'p>,
    /// The role bindings in the package's node order.
    pub roles: Vec<ProtocolRoleView<'p>>,
    /// The channel nodes in the package's node order.
    pub channels: Vec<&'p CheckedSemanticNodeV2>,
    /// The queue nodes in the package's node order.
    pub queues: Vec<&'p CheckedSemanticNodeV2>,
    /// The admitted `finish` obligation and its binder/constraint slots.
    pub finish: ProtocolFinishView<'p>,
    /// Every control in the `run` tree, in the same order as
    /// [`ProtocolView::controls`].
    pub controls: Vec<ProtocolControlView<'p>>,
}

/// Compensation declarations in their authored order, from admitted metadata.
/// The order defines the template indices carried by checked fairness targets.
///
/// # Errors
/// Returns a view refusal if a listed template or its declaration provenance
/// is absent. Source files are not read.
#[implements("FR-212-AC-3", "FR-940-AC-74")]
pub fn compensation_declarations<'p>(
    package: &'p IrCheckedPackage,
    view: &ProtocolExecutionView<'_>,
) -> Result<Vec<&'p CheckedSemanticNodeV2>, ViewRefusal> {
    let mut declarations = Vec::with_capacity(view.protocol.compensations().len());
    for id in view.protocol.compensations() {
        let node = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| &node.node_id == *id)
            .ok_or_else(|| missing(id, "compensations"))?;
        let region = package
            .source_map()
            .iter()
            .filter(|entry| {
                &entry.node_id == *id
                    && entry.role == filament_contract_model::CheckedOccurrenceRole::Declaration
            })
            .flat_map(|entry| &entry.regions)
            .min_by(|left, right| {
                (&left.source, left.start, left.end).cmp(&(&right.source, right.start, right.end))
            })
            .ok_or_else(|| missing(id, "declaration provenance"))?;
        declarations.push((
            (&region.source, region.start, region.end, &node.node_id),
            node,
        ));
    }
    declarations.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(declarations.into_iter().map(|(_, node)| node).collect())
}

/// The package-native `finish` obligation used by protocol execution.
#[derive(Clone, Debug)]
pub struct ProtocolFinishView<'p> {
    /// The checked `finish` obligation node.
    pub node: &'p CheckedSemanticNodeV2,
    /// The finish result binder node.
    pub binder: &'p CheckedNodeId,
    /// The optional finish constraint expression node.
    pub constraint: Option<&'p CheckedNodeId>,
}

impl<'p> ProtocolView<'p> {
    /// The clause's activation, including clauses without temporal requirements.
    #[implements("FR-226-AC-9")]
    pub fn activation_kind(&self) -> ClauseActivation {
        self.activation_kind
    }

    /// The `protocol_clause` node.
    pub fn clause(&self) -> &'p CheckedNodeId {
        self.clause
    }

    /// The `roles` set, in ascending node-id order.
    pub fn roles(&self) -> &[&'p CheckedNodeId] {
        &self.roles
    }

    /// The `channels` set, in ascending node-id order.
    pub fn channels(&self) -> &[&'p CheckedNodeId] {
        &self.channels
    }

    /// The `queues` set, in ascending node-id order.
    pub fn queues(&self) -> &[&'p CheckedNodeId] {
        &self.queues
    }

    /// Every control of the `run` tree in layout order: each control before
    /// the controls it holds; a `sequence`'s children in execution order, the
    /// cases and branches in label order, a `repeat`'s body then its
    /// `exhausted` control, an `await`'s `event`, `then` and `timeout`.
    pub fn controls(&self) -> &[&'p CheckedNodeId] {
        &self.controls
    }

    /// The `compensations` set, in ascending node-id order.
    pub fn compensations(&self) -> &[&'p CheckedNodeId] {
        &self.compensations
    }

    /// The `requirements` set: the temporal clauses the protocol requires.
    pub fn requirements(&self) -> &[&'p CheckedNodeId] {
        &self.requirements
    }

    /// The root `run` control.
    pub fn run(&self) -> &'p CheckedNodeId {
        self.run
    }

    /// The `over` parameter binder.
    pub fn over(&self) -> &'p CheckedNodeId {
        self.over
    }

    /// The `finish` obligation.
    pub fn finish(&self) -> &'p CheckedNodeId {
        self.finish
    }

    /// The `terminal` obligation, when the clause has one.
    pub fn terminal(&self) -> Option<&'p CheckedNodeId> {
        self.terminal
    }

    /// The `scheduling` member, when written.
    pub fn scheduling(&self) -> Option<Scheduling> {
        self.scheduling
    }

    /// The FR-449 activation rows of this clause (`protocol_activation_relation`).
    pub fn activation(&self) -> &[CheckedProtocolActivationRow] {
        &self.activation
    }
}

struct Index<'p> {
    nodes: BTreeMap<&'p CheckedNodeId, &'p Node>,
    package: &'p IrCheckedPackage,
}

impl<'p> Index<'p> {
    fn new(package: &'p IrCheckedPackage) -> Self {
        Self::with_nodes(package, &package.resolved_graph().nodes)
    }

    /// The admitted kind of `node`.
    fn kind(&self, node: &Node) -> Option<CheckedNodeKind> {
        self.package.node_kind(&node.node_id)
    }

    fn with_nodes(package: &'p IrCheckedPackage, nodes: &'p [Node]) -> Self {
        Self {
            nodes: nodes.iter().map(|node| (&node.node_id, node)).collect(),
            package,
        }
    }

    fn clause(&self, id: &CheckedNodeId) -> Result<&'p Node, ViewRefusal> {
        let node = self
            .nodes
            .get(id)
            .copied()
            .filter(|node| matches!(self.kind(node), Some(CheckedNodeKind::Protocol(_))))
            .ok_or_else(|| ViewRefusal::UnknownProtocol { node: id.clone() })?;
        if self.kind(node) == Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolClause)) {
            Ok(node)
        } else {
            Err(ViewRefusal::NotAProtocolClause { node: id.clone() })
        }
    }

    /// The node `target`, named by `owner`'s `member`.
    fn target(
        &self,
        owner: &CheckedNodeId,
        member: &'static str,
        target: &CheckedNodeId,
    ) -> Result<&'p Node, ViewRefusal> {
        self.nodes
            .get(target)
            .copied()
            .ok_or_else(|| missing(owner, member))
    }
}

fn missing(node: &CheckedNodeId, member: &'static str) -> ViewRefusal {
    ViewRefusal::MissingMember {
        node: node.clone(),
        member,
    }
}

/// The argument `name` of `node`'s application body.
#[implements("FR-226-AC-13")]
pub(crate) fn argument<'n>(node: &'n Node, name: &str) -> Option<&'n CheckedTerm> {
    let CheckedTerm::Application { arguments, .. } = &node.body else {
        return None;
    };
    binding_member_with(arguments, name, &mut |_| {
        Ok::<(), core::convert::Infallible>(())
    })
    .expect("the original borrowed argument query has no admission refusal")
}

/// Inspect the original flat Group/application binding list with work
/// admitted before each term inspection and each original name comparison.
/// This is the same first-match rule used by argument and group_member.
#[implements("FR-226-AC-13")]
pub(crate) fn binding_member_with<'n, E>(
    terms: &'n [CheckedTerm],
    name: &str,
    before: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Option<&'n CheckedTerm>, E> {
    for term in terms {
        before(1)?;
        if let CheckedTerm::Binding {
            name: bound, value, ..
        } = term
        {
            before(bound.as_ref().len())?;
            before(name.len())?;
            if bound.as_ref() == name {
                return Ok(Some(value.as_ref()));
            }
        }
    }
    Ok(None)
}

fn required<'n>(node: &'n Node, name: &'static str) -> Result<&'n CheckedTerm, ViewRefusal> {
    argument(node, name).ok_or_else(|| missing(&node.node_id, name))
}

/// The member `name` of the Group `term`.
#[implements("FR-226-AC-13")]
fn group_member_impl<'t>(term: &'t CheckedTerm, name: &str) -> Option<&'t CheckedTerm> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return None;
    };
    binding_member_with(members, name, &mut |_| {
        Ok::<(), core::convert::Infallible>(())
    })
    .expect("the original borrowed Group query has no admission refusal")
}

#[cfg(not(feature = "test-support"))]
pub(crate) fn group_member<'t>(term: &'t CheckedTerm, name: &str) -> Option<&'t CheckedTerm> {
    group_member_impl(term, name)
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn group_member<'t>(term: &'t CheckedTerm, name: &str) -> Option<&'t CheckedTerm> {
    group_member_impl(term, name)
}

pub(crate) fn reference(term: &CheckedTerm) -> Option<&CheckedNodeId> {
    match term {
        CheckedTerm::Reference { target } => Some(target),
        _ => None,
    }
}

pub(crate) fn text(term: &CheckedTerm) -> Option<&str> {
    match term {
        CheckedTerm::Literal {
            value_kind: LiteralKind::Text,
            value,
            ..
        } => value.as_str(),
        _ => None,
    }
}

pub(crate) fn integer(term: &CheckedTerm) -> Option<u64> {
    match term {
        CheckedTerm::Literal {
            value_kind: LiteralKind::Integer,
            value,
            ..
        } => value
            .as_str()
            .filter(|digits| !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit()))
            .and_then(|digits| digits.parse().ok()),
        _ => None,
    }
}

fn members<'t>(
    owner: &Node,
    member: &'static str,
    term: &'t CheckedTerm,
) -> Result<&'t [CheckedTerm], ViewRefusal> {
    match term {
        CheckedTerm::Aggregate { members, .. } => Ok(members),
        _ => Err(malformed(&owner.node_id, member)),
    }
}

/// The references an ordered list or set argument `name` of `node` holds.
fn references<'n>(
    node: &'n Node,
    name: &'static str,
) -> Result<Vec<&'n CheckedNodeId>, ViewRefusal> {
    members(node, name, required(node, name)?)?
        .iter()
        .map(|member| reference(member).ok_or_else(|| malformed(&node.node_id, name)))
        .collect()
}

/// The reference argument `name` of `node`.
fn single<'n>(node: &'n Node, name: &'static str) -> Result<&'n CheckedNodeId, ViewRefusal> {
    reference(required(node, name)?).ok_or_else(|| malformed(&node.node_id, name))
}

/// The optional argument `name`: a Group of no member or one.
fn optional<'n>(
    node: &'n Node,
    name: &'static str,
) -> Result<Option<&'n CheckedTerm>, ViewRefusal> {
    match members(node, name, required(node, name)?)? {
        [] => Ok(None),
        [one] => Ok(Some(one)),
        _ => Err(malformed(&node.node_id, name)),
    }
}

/// The `(label, body)` records of the sorted-records argument `name`.
#[implements("FR-226-AC-13")]
fn records<'n>(
    node: &'n Node,
    name: &'static str,
) -> Result<Vec<(&'n str, &'n CheckedNodeId)>, ViewRefusal> {
    match preparation::Admission(None).records(node, name) {
        Ok(records) => Ok(records),
        Err(ControlSiteFailure::View(original)) => Err(original),
        Err(ControlSiteFailure::Admission(_)) => {
            unreachable!("the ordinary protocol reader has no preparation caller")
        }
    }
}

/// The operator `node`'s body applies.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] when the body is no admitted application
/// naming a profile operator, [`ViewRefusal::MalformedMember`] when it names
/// an operator the protocol profile does not define.
#[implements("FR-226-AC-13")]
pub fn control_operation(node: &CheckedSemanticNodeV2) -> Result<ControlOperation, ViewRefusal> {
    match preparation::Admission(None).operation(node) {
        Ok(operation) => Ok(operation),
        Err(ControlSiteFailure::View(original)) => Err(original),
        Err(ControlSiteFailure::Admission(_)) => {
            unreachable!("the ordinary protocol reader has no preparation caller")
        }
    }
}

/// The catalogued operation identity of `node`'s application body: the
/// `filament.op.protocol.control`, `filament.op.temporal.*` or value operation the
/// node applies.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] when the body is no admitted application.
pub fn operation_identity(node: &CheckedSemanticNodeV2) -> Result<&str, ViewRefusal> {
    let CheckedTerm::Application { operation, .. } = &node.body else {
        return Err(missing(&node.node_id, "operation"));
    };
    operation
        .identity()
        .ok_or_else(|| missing(&node.node_id, "operation"))
}

/// The children of the control `node`, in layout order.
#[implements("FR-226-AC-13")]
fn children(node: &Node) -> Result<Vec<&CheckedNodeId>, ViewRefusal> {
    match preparation::Admission(None).children(node) {
        Ok(children) => Ok(children),
        Err(ControlSiteFailure::View(original)) => Err(original),
        Err(ControlSiteFailure::Admission(_)) => {
            unreachable!("the ordinary protocol reader has no preparation caller")
        }
    }
}

/// The view of the protocol clause `protocol`.
///
/// # Errors
///
/// [`ViewRefusal::UnknownProtocol`] for an absent node or a node that is not
/// a `protocol` node, [`ViewRefusal::NotAProtocolClause`] for a
/// `protocol_reference` carrier or another member form, and a
/// [`ViewRefusal`] naming the member when the clause or a node it lists lacks
/// one.
#[implements("FR-226-AC-9")]
pub fn protocol_view<'p>(
    package: &'p IrCheckedPackage,
    protocol: &CheckedNodeId,
) -> Result<ProtocolView<'p>, ViewRefusal> {
    let index = Index::new(package);
    let clause = index.clause(protocol)?;
    let run = single(clause, "run")?;
    let over = single(clause, "over")?;
    let finish = single(clause, "finish")?;
    let terminal = optional(clause, "terminal")?
        .map(|term| reference(term).ok_or_else(|| malformed(&clause.node_id, "terminal")))
        .transpose()?;
    let scheduling = match optional_text(clause, "scheduling")? {
        None => None,
        Some("adversarial") => Some(Scheduling::Adversarial),
        Some(_) => return Err(malformed(&clause.node_id, "scheduling")),
    };

    let controls = control_tree(&index, clause)?;
    let activation = package
        .protocol_activation_relation()
        .into_iter()
        .filter(|row| &row.clause == protocol)
        .collect();
    Ok(ProtocolView {
        clause: &clause.node_id,
        roles: references(clause, "roles")?,
        channels: references(clause, "channels")?,
        queues: references(clause, "queues")?,
        controls,
        compensations: references(clause, "compensations")?,
        requirements: references(clause, "requirements")?,
        run,
        over,
        finish,
        terminal,
        scheduling,
        activation,
        activation_kind: clause_activation(clause)?,
    })
}

/// The package-native execution structure of `protocol`, derived from its
/// admitted protocol nodes and relations. This accessor is deliberately over
/// `IrCheckedPackage`: callers do not need, and cannot accidentally supply, a
/// source `CheckedProtocol`.
///
/// # Errors
///
/// [`ViewRefusal`] as [`protocol_view`] or [`control_body`].
#[implements("FR-1048-AC-2", "FR-1048-AC-4", "FR-1048-AC-8")]
pub fn protocol_execution_view<'p>(
    package: &'p IrCheckedPackage,
    protocol: &CheckedNodeId,
) -> Result<ProtocolExecutionView<'p>, ViewRefusal> {
    let view = protocol_view(package, protocol)?;
    let nodes: BTreeMap<&CheckedNodeId, &Node> = package
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| (&node.node_id, node))
        .collect();
    let node_list =
        |ids: &[&CheckedNodeId], member: &'static str| -> Result<Vec<&'p Node>, ViewRefusal> {
            ids.iter()
                .map(|id| {
                    nodes
                        .get(id)
                        .copied()
                        .ok_or_else(|| missing(view.clause, member))
                })
                .collect()
        };
    let roles = node_list(view.roles(), "roles")?
        .into_iter()
        .map(|node| {
            Ok(ProtocolRoleView {
                node,
                path: node
                    .declaration
                    .as_ref()
                    .map(|declaration| {
                        declaration
                            .qualified_name
                            .iter()
                            .map(|part| part.to_string())
                            .collect()
                    })
                    .unwrap_or_default(),
                model: role_model(node)?,
                replicated: role_is_replicated(node)?,
                maximum: role_replication_maximum(node)?,
            })
        })
        .collect::<Result<Vec<_>, ViewRefusal>>()?;
    let channels = node_list(view.channels(), "channels")?;
    let queues = node_list(view.queues(), "queues")?;
    let finish_node = nodes
        .get(view.finish())
        .copied()
        .ok_or_else(|| missing(view.clause, "finish"))?;
    let finish_binder = single(finish_node, "binder")?;
    let finish_constraint = argument(finish_node, "constraint")
        .map(|term| reference(term).ok_or_else(|| malformed(&finish_node.node_id, "constraint")))
        .transpose()?;
    let finish = ProtocolFinishView {
        node: finish_node,
        binder: finish_binder,
        constraint: finish_constraint,
    };
    let protocol_path: Vec<String> = nodes
        .get(&view.clause)
        .and_then(|clause| clause.declaration.as_ref())
        .map(|declaration| {
            declaration
                .qualified_name
                .iter()
                .map(ToString::to_string)
                .collect()
        })
        .ok_or_else(|| missing(view.clause, "declaration.qualified_name"))?;
    let name = protocol_path
        .last()
        .cloned()
        .ok_or_else(|| missing(view.clause, "declaration.qualified_name"))?;
    let ordinals = declaration_ordinals(package, &view, &nodes)?;
    let paths = control_site_paths(package, &name, view.clause)?;
    let mut controls = Vec::with_capacity(view.controls.len());
    for (index, id) in view.controls.iter().enumerate() {
        let node = nodes
            .get(id)
            .copied()
            .ok_or_else(|| missing(view.clause, "run"))?;
        controls.push(ProtocolControlView {
            id: ordinals
                .get(*id)
                .copied()
                .unwrap_or(ProtocolNodeId::new(index)),
            node,
            operation: control_operation(node)?,
            path: paths.get(*id).cloned().ok_or_else(|| missing(id, "run"))?,
            memory: control_memory(node)?,
            body: control_body(node)?,
        });
    }
    Ok(ProtocolExecutionView {
        name,
        protocol: view,
        roles,
        channels,
        queues,
        finish,
        controls,
    })
}

/// Recover the runtime declaration numbering from admitted source regions
/// and physical topology. Structural labels have no package node, but each
/// introduces one declaration immediately before its body. No source bytes
/// or checked source representation participate in this projection.
#[implements("FR-1048-AC-4")]
fn declaration_ordinals(
    package: &IrCheckedPackage,
    view: &ProtocolView<'_>,
    nodes: &BTreeMap<&CheckedNodeId, &Node>,
) -> Result<BTreeMap<CheckedNodeId, ProtocolNodeId>, ViewRefusal> {
    let regions = view
        .controls
        .iter()
        .map(|id| {
            package
                .source_map()
                .iter()
                .filter(|entry| {
                    &entry.node_id == *id
                        && entry.role == filament_contract_model::CheckedOccurrenceRole::Declaration
                })
                .flat_map(|entry| &entry.regions)
                .min_by(|left, right| {
                    (&left.source, left.start, left.end).cmp(&(
                        &right.source,
                        right.start,
                        right.end,
                    ))
                })
                .map(|region| ((*id).clone(), (region.source.clone(), region.start)))
        })
        .collect::<Option<BTreeMap<_, _>>>();
    let Some(regions) = regions else {
        return Ok(BTreeMap::new());
    };
    let mut declarations = Vec::new();
    for id in &view.controls {
        let (source, start) = regions.get(*id).ok_or_else(|| missing(id, "source_map"))?;
        declarations.push((source.clone(), *start, true, Some((*id).clone())));
        let node = nodes.get(id).copied().ok_or_else(|| missing(id, "run"))?;
        let labels = match control_body(node)? {
            ControlBody::Choice { cases, .. } => cases,
            ControlBody::Parallel { branches, .. } => branches,
            _ => Vec::new(),
        };
        for (_, body) in labels {
            let (source, start) = regions
                .get(body)
                .ok_or_else(|| missing(body, "source_map"))?;
            declarations.push((source.clone(), *start, false, None));
        }
    }
    declarations.sort();
    Ok(declarations
        .into_iter()
        .enumerate()
        .filter_map(|(index, (_, _, _, node))| {
            node.map(|node| (node, ProtocolNodeId::new(view.compensations.len() + index)))
        })
        .collect())
}

/// The control's slot-site path, including the labelled holders omitted
/// from canonical declaration paths. The admitted run tree must give the
/// control exactly one ancestry; no location row or source text supplies it.
///
/// # Errors
/// Returns the native view refusal for missing members, duplicate ancestry
/// or a control outside the named protocol's run tree.
#[ix_trace_rs::string_edge]
#[implements("FR-1048-AC-2", "FR-1048-AC-4", "FR-1048-AC-8")]
#[implements("FR-226-AC-13")]
pub(crate) fn control_site_path(
    package: &IrCheckedPackage,
    protocol: &str,
    control: &CheckedNodeId,
) -> Result<Vec<String>, ViewRefusal> {
    control_site_paths(package, protocol, control)?
        .remove(control)
        .ok_or_else(|| missing(control, "run"))
}

/// Every static control path, derived once from the admitted run topology.
#[ix_trace_rs::string_edge]
#[implements("FR-1048-AC-2", "FR-1048-AC-4", "FR-1048-AC-8")]
fn control_site_paths(
    package: &IrCheckedPackage,
    protocol: &str,
    locus: &CheckedNodeId,
) -> Result<BTreeMap<CheckedNodeId, Vec<String>>, ViewRefusal> {
    match preparation::control_site_paths(package, protocol, locus) {
        Ok(paths) => Ok(paths),
        Err(ControlSiteFailure::View(original)) => Err(original),
        Err(ControlSiteFailure::Admission(_)) => {
            unreachable!("ordinary topology collection has no preparation caller")
        }
    }
}

/// The original control ancestry under the actual preparation owner.
#[implements("FR-226-AC-13")]
pub(crate) fn control_site_path_with(
    package: &IrCheckedPackage,
    protocol: &str,
    control: &CheckedNodeId,
    caller: &dyn crate::reader_protocol_projection::ReaderProvision,
) -> Result<Vec<String>, ControlSiteFailure> {
    preparation::control_site_path_using(package, protocol, control, Some(caller))
}

#[ix_trace_rs::string_edge]
fn control_memory(
    node: &CheckedSemanticNodeV2,
) -> Result<Option<filament_semantic_value::memory::MemoryModelName>, ViewRefusal> {
    if control_operation(node)? != ControlOperation::Parallel {
        return Ok(None);
    }
    optional_text(node, "memory")?
        .map(|word| match word {
            "sc" => Ok(filament_semantic_value::memory::MemoryModelName::Sc),
            "tso" => Ok(filament_semantic_value::memory::MemoryModelName::Tso),
            "ra" => Ok(filament_semantic_value::memory::MemoryModelName::Ra),
            _ => Err(malformed(&node.node_id, "memory")),
        })
        .transpose()
}

/// The controls of `clause`'s `run` tree in layout order. A control held by two
/// positions is refused: the tree holds each control once (FSpec FR-464
/// "Membership and containment"), and the walk never revisits one.
fn control_tree<'p>(
    index: &Index<'p>,
    clause: &'p Node,
) -> Result<Vec<&'p CheckedNodeId>, ViewRefusal> {
    let mut controls = Vec::new();
    let mut seen = BTreeSet::new();
    let mut pending = vec![single(clause, "run")?];
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            return Err(malformed(&clause.node_id, "run"));
        }
        controls.push(id);
        let node = index.target(&clause.node_id, "run", id)?;
        pending.extend(children(node)?.into_iter().rev());
    }
    Ok(controls)
}

/// The optional text argument `name`.
fn optional_text<'n>(node: &'n Node, name: &'static str) -> Result<Option<&'n str>, ViewRefusal> {
    optional(node, name)?
        .map(|term| text(term).ok_or_else(|| malformed(&node.node_id, name)))
        .transpose()
}

/// The retry bound of the compensation node `compensation`: the `maximum`
/// member of its `attempts` group, a `u64` of at least one that counts the
/// initial attempt (FR-381 `maximum_attempts`).
///
/// # Errors
///
/// [`ViewRefusal::NotACompensation`] for an absent node or a node that is not
/// a compensation, [`ViewRefusal::MissingMember`] naming `attempts.maximum`
/// when the group lacks it, [`ViewRefusal::MalformedMember`] naming
/// `attempts.maximum` when it is not an integer or is zero.
pub fn attempts_maximum(
    package: &IrCheckedPackage,
    compensation: &CheckedNodeId,
) -> Result<u64, ViewRefusal> {
    attempts_over(package, &package.resolved_graph().nodes, compensation)
}

/// [`attempts_maximum`] over the graph nodes themselves.
fn attempts_over_impl(
    package: &IrCheckedPackage,
    nodes: &[CheckedSemanticNodeV2],
    compensation: &CheckedNodeId,
) -> Result<u64, ViewRefusal> {
    let index = Index::with_nodes(package, nodes);
    let node = index
        .nodes
        .get(compensation)
        .copied()
        .filter(|node| {
            index.kind(node) == Some(CheckedNodeKind::Protocol(ProtocolForm::Compensation))
        })
        .ok_or_else(|| ViewRefusal::NotACompensation {
            node: compensation.clone(),
        })?;
    let group = required(node, "attempts")?;
    let maximum =
        group_member(group, "maximum").ok_or_else(|| missing(compensation, "attempts.maximum"))?;
    integer(maximum)
        .filter(|count| *count >= 1)
        .ok_or_else(|| malformed(compensation, "attempts.maximum"))
}

#[cfg(not(feature = "test-support"))]
pub(crate) fn attempts_over(
    package: &IrCheckedPackage,
    nodes: &[CheckedSemanticNodeV2],
    compensation: &CheckedNodeId,
) -> Result<u64, ViewRefusal> {
    attempts_over_impl(package, nodes, compensation)
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn attempts_over(
    package: &IrCheckedPackage,
    nodes: &[CheckedSemanticNodeV2],
    compensation: &CheckedNodeId,
) -> Result<u64, ViewRefusal> {
    attempts_over_impl(package, nodes, compensation)
}

/// The causal relation of the protocol clause `protocol`, derived from its
/// control tree and cross-references by FSpec FR-464 "Derived causal
/// relation".
///
/// # Errors
///
/// As [`protocol_view`].
pub fn causal_relation(
    package: &IrCheckedPackage,
    protocol: &CheckedNodeId,
) -> Result<CausalRelation, ViewRefusal> {
    relation_over(package, &package.resolved_graph().nodes, protocol)
}

/// [`causal_relation`] over the graph nodes themselves.
fn relation_over_impl(
    package: &IrCheckedPackage,
    nodes: &[CheckedSemanticNodeV2],
    protocol: &CheckedNodeId,
) -> Result<CausalRelation, ViewRefusal> {
    let index = Index::with_nodes(package, nodes);
    let clause = index.clause(protocol)?;
    let mut derive = Derive {
        index: &index,
        edges: Vec::new(),
    };
    for control in control_tree(&index, clause)? {
        derive.control(index.target(&clause.node_id, "run", control)?)?;
    }
    let mut edges = derive.edges;
    edges.sort_unstable();
    edges.dedup();
    Ok(CausalRelation { edges })
}

#[cfg(not(feature = "test-support"))]
pub(crate) fn relation_over(
    package: &IrCheckedPackage,
    nodes: &[CheckedSemanticNodeV2],
    protocol: &CheckedNodeId,
) -> Result<CausalRelation, ViewRefusal> {
    relation_over_impl(package, nodes, protocol)
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn relation_over(
    package: &IrCheckedPackage,
    nodes: &[CheckedSemanticNodeV2],
    protocol: &CheckedNodeId,
) -> Result<CausalRelation, ViewRefusal> {
    relation_over_impl(package, nodes, protocol)
}

struct Derive<'a, 'p> {
    index: &'a Index<'p>,
    edges: Vec<ProtocolCausalEdge>,
}

fn port(node: &CheckedNodeId, port: Port) -> PortRef {
    PortRef {
        node: node.clone(),
        port,
    }
}

impl Derive<'_, '_> {
    fn edge(&mut self, kind: EdgeKind, from: PortRef, to: PortRef) {
        self.edges.push(ProtocolCausalEdge { from, to, kind });
    }

    fn control(&mut self, node: &Node) -> Result<(), ViewRefusal> {
        let id = &node.node_id;
        let (enter, exit) = (Port::Enter, Port::Exit);
        match control_operation(node)? {
            ControlOperation::Sequence => {
                let held = references(node, "children")?;
                match (held.first(), held.last()) {
                    (Some(first), Some(last)) => {
                        self.edge(EdgeKind::Sequence, port(id, enter), port(first, enter));
                        for pair in held.windows(2) {
                            self.edge(
                                EdgeKind::Sequence,
                                port(pair[0], exit),
                                port(pair[1], enter),
                            );
                        }
                        self.edge(EdgeKind::Sequence, port(last, exit), port(id, exit));
                    }
                    _ => self.edge(EdgeKind::Sequence, port(id, enter), port(id, exit)),
                }
            }
            ControlOperation::Choice => {
                for (_, body) in records(node, "cases")? {
                    self.edge(EdgeKind::Branch, port(id, enter), port(body, enter));
                    self.edge(EdgeKind::Branch, port(body, exit), port(id, exit));
                }
            }
            ControlOperation::Parallel => {
                let joined = group_texts(node, "joined")?;
                for (label, body) in records(node, "branches")? {
                    self.edge(EdgeKind::Branch, port(id, enter), port(body, enter));
                    if joined.contains(&label) {
                        self.edge(EdgeKind::Join, port(body, exit), port(id, exit));
                    }
                }
            }
            ControlOperation::Repeat => {
                let body = single(node, "body")?;
                self.edge(EdgeKind::RepeatProgress, port(id, enter), port(body, enter));
                self.edge(EdgeKind::RepeatProgress, port(body, exit), port(id, exit));
                if let Some(exhausted) = optional(node, "exhausted")? {
                    let exhausted =
                        reference(exhausted).ok_or_else(|| malformed(id, "exhausted"))?;
                    self.edge(
                        EdgeKind::RepeatProgress,
                        port(id, enter),
                        port(exhausted, enter),
                    );
                    self.edge(
                        EdgeKind::RepeatProgress,
                        port(exhausted, exit),
                        port(id, exit),
                    );
                }
                self.edge(EdgeKind::RepeatBack, port(body, exit), port(body, enter));
            }
            ControlOperation::Await => self.awaiting(node)?,
            ControlOperation::Receive => {
                let sent = single(node, "of")?;
                self.edge(EdgeKind::Message, port(sent, exit), port(id, enter));
            }
            ControlOperation::Effect => {
                let attempt = single(node, "of")?;
                self.edge(EdgeKind::Effect, port(attempt, exit), port(id, enter));
            }
            ControlOperation::Protocol
            | ControlOperation::Role
            | ControlOperation::Channel
            | ControlOperation::Queue
            | ControlOperation::Finish
            | ControlOperation::Terminal
            | ControlOperation::Check
            | ControlOperation::Send
            | ControlOperation::Attempt
            | ControlOperation::Recommend
            | ControlOperation::Event
            | ControlOperation::Commit
            | ControlOperation::Fence
            | ControlOperation::Compensate => {}
        }
        Ok(())
    }

    fn awaiting(&mut self, node: &Node) -> Result<(), ViewRefusal> {
        let id = &node.node_id;
        let (enter, exit) = (Port::Enter, Port::Exit);
        let (event, then, timeout) = (
            single(node, "event")?,
            single(node, "then")?,
            single(node, "timeout")?,
        );
        self.edge(EdgeKind::AwaitSuccess, port(id, enter), port(event, enter));
        self.edge(EdgeKind::AwaitSuccess, port(event, exit), port(then, enter));
        self.edge(EdgeKind::AwaitSuccess, port(then, exit), port(id, exit));
        self.edge(
            EdgeKind::AwaitTimeout,
            port(id, enter),
            port(timeout, enter),
        );
        self.edge(EdgeKind::AwaitTimeout, port(timeout, exit), port(id, exit));

        let AwaitAnchor { kind, target } = await_anchor(node)?;
        match kind {
            AwaitAnchorKind::Event => {
                self.edge(EdgeKind::AwaitAnchor, port(target, exit), port(id, enter));
            }
            AwaitAnchorKind::Compensation => {
                let template = self.index.target(id, "after", target)?;
                let forward = single(template, "forward")?;
                self.edge(EdgeKind::AwaitAnchor, port(forward, enter), port(id, enter));
            }
        }
        Ok(())
    }
}

/// What an `await` clause's `after` anchor names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AwaitAnchorKind {
    /// An `event` control: the await follows it.
    Event,
    /// A `compensation` template: the await follows its forward body.
    Compensation,
}

impl AwaitAnchorKind {
    /// The anchor a wire word names, `None` for any other word.
    #[ix_trace_rs::string_edge]
    fn from_wire(word: &str) -> Option<Self> {
        match word {
            "event" => Some(Self::Event),
            "compensation" => Some(Self::Compensation),
            _ => None,
        }
    }
}

/// The `after` anchor of an `await` control: what kind of node it names and
/// that node's id.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AwaitAnchor<'n> {
    /// What the anchor names.
    pub kind: AwaitAnchorKind,
    /// The `event` control or `compensation` template the await follows.
    pub target: &'n CheckedNodeId,
}

/// The `after` anchor of the `await` control `node`.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `after` when the node has none,
/// [`ViewRefusal::MalformedMember`] when `after` is no `kind`/`target` group
/// of a known kind and a reference.
pub fn await_anchor(node: &CheckedSemanticNodeV2) -> Result<AwaitAnchor<'_>, ViewRefusal> {
    let after = required(node, "after")?;
    let wrong = || malformed(&node.node_id, "after");
    let kind = group_member(after, "kind")
        .and_then(text)
        .and_then(AwaitAnchorKind::from_wire)
        .ok_or_else(wrong)?;
    let target = group_member(after, "target")
        .and_then(reference)
        .ok_or_else(wrong)?;
    Ok(AwaitAnchor { kind, target })
}

/// The exact closed integer deadline carried by an admitted await or compensation.
///
/// # Errors
/// Refuses absent, noninteger, negative, out-of-range or reversed bounds.
pub fn within(node: &CheckedSemanticNodeV2) -> Result<(u64, u64), ViewRefusal> {
    let deadline = required(node, "within")?;
    let bound = |name| {
        group_member(deadline, name)
            .and_then(integer)
            .ok_or_else(|| malformed(&node.node_id, "within"))
    };
    let lower = bound("lower")?;
    let upper = bound("upper")?;
    if lower > upper {
        return Err(malformed(&node.node_id, "within"));
    }
    Ok((lower, upper))
}

/// The authored clock name carried by an admitted await or compensation.
///
/// # Errors
/// Refuses an absent or nontext clock member; no clock is inferred.
pub fn clock_name(node: &CheckedSemanticNodeV2) -> Result<&str, ViewRefusal> {
    text(required(node, "clock")?).ok_or_else(|| malformed(&node.node_id, "clock"))
}

/// The texts of the Group of texts `name` of `node`.
fn group_texts<'n>(node: &'n Node, name: &'static str) -> Result<Vec<&'n str>, ViewRefusal> {
    members(node, name, required(node, name)?)?
        .iter()
        .map(|member| text(member).ok_or_else(|| malformed(&node.node_id, name)))
        .collect()
}

/// A channel's delivery premise (FSpec FR-465 "Channel", FSL FR-509).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Delivery {
    /// `unknown`.
    Unknown,
    /// `at-most-once`.
    AtMostOnce,
    /// `at-least-once`.
    AtLeastOnce,
    /// `exactly-once-premise`.
    ExactlyOncePremise,
    /// `[lower,upper]`: a declared delivery count interval (FSL FR-509), both
    /// bounds inclusive.
    Between {
        /// The least count.
        lower: u64,
        /// The greatest count.
        upper: u64,
    },
}

/// The delivery premise the channel node `channel` carries.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `delivery` when the node has none,
/// [`ViewRefusal::MalformedMember`] when its text is no policy word or
/// interval.
#[ix_trace_rs::string_edge]
pub fn delivery(channel: &CheckedSemanticNodeV2) -> Result<Delivery, ViewRefusal> {
    let word = text(required(channel, "delivery")?)
        .ok_or_else(|| malformed(&channel.node_id, "delivery"))?;
    match word {
        "unknown" => return Ok(Delivery::Unknown),
        "at-most-once" => return Ok(Delivery::AtMostOnce),
        "at-least-once" => return Ok(Delivery::AtLeastOnce),
        "exactly-once-premise" => return Ok(Delivery::ExactlyOncePremise),
        _ => {}
    }
    let bounds = word
        .strip_prefix('[')
        .and_then(|rest| rest.strip_suffix(']'))
        .and_then(|inner| inner.split_once(','))
        .and_then(|(lower, upper)| Some((canonical_u64(lower)?, canonical_u64(upper)?)))
        .filter(|(lower, upper)| lower <= upper);
    bounds
        .map(|(lower, upper)| Delivery::Between { lower, upper })
        .ok_or_else(|| malformed(&channel.node_id, "delivery"))
}

fn canonical_u64(value: &str) -> Option<u64> {
    if value.is_empty()
        || !value.bytes().all(|byte| byte.is_ascii_digit())
        || (value.len() > 1 && value.starts_with('0'))
    {
        return None;
    }
    value.parse().ok()
}

/// The endpoints and message type of a channel (FSpec FR-465 "Channel").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ChannelEndpoints<'n> {
    /// The `role` node that sends.
    pub sender: &'n CheckedNodeId,
    /// The `role` node that receives.
    pub receiver: &'n CheckedNodeId,
    /// The type node of the message the channel carries.
    pub message_type: &'n CheckedNodeId,
}

/// The sender, receiver and message type the channel node `channel` carries.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `from`, `to` or `carries` when the
/// node lacks it, [`ViewRefusal::MalformedMember`] when it is no reference.
pub fn channel_endpoints(
    channel: &CheckedSemanticNodeV2,
) -> Result<ChannelEndpoints<'_>, ViewRefusal> {
    Ok(ChannelEndpoints {
        sender: single(channel, "from")?,
        receiver: single(channel, "to")?,
        message_type: single(channel, "carries")?,
    })
}

/// The systems Connection a channel traverses, when its node carries the
/// optional `connection` reference (FSpec FR-738, FSL FR-897).
///
/// # Errors
///
/// [`ViewRefusal::MalformedMember`] naming `connection` when that argument
/// exists but is not a reference.
pub fn channel_connection(
    channel: &CheckedSemanticNodeV2,
) -> Result<Option<&CheckedNodeId>, ViewRefusal> {
    argument(channel, "connection")
        .map(|term| reference(term).ok_or_else(|| malformed(&channel.node_id, "connection")))
        .transpose()
}

/// A queue's capacity (FSpec FR-465 "Queue").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QueueCapacity<'n> {
    /// A written integer capacity.
    Literal(u64),
    /// A symbolic capacity, by name.
    Symbolic(&'n str),
}

/// The capacity the queue node `queue` carries.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `capacity` when the node has none,
/// [`ViewRefusal::MalformedMember`] when it is neither a literal nor a
/// symbolic capacity.
pub fn queue_capacity(queue: &CheckedSemanticNodeV2) -> Result<QueueCapacity<'_>, ViewRefusal> {
    let group = required(queue, "capacity")?;
    let wrong = || malformed(&queue.node_id, "capacity");
    match group_member(group, "kind").and_then(text) {
        Some("literal") => group_member(group, "value")
            .and_then(|value| integer(value).or_else(|| text(value)?.parse().ok()))
            .map(QueueCapacity::Literal)
            .ok_or_else(wrong),
        Some("symbolic") => group_member(group, "name")
            .and_then(text)
            .map(QueueCapacity::Symbolic)
            .ok_or_else(wrong),
        _ => Err(wrong()),
    }
}

/// A channel's ordering policy (FSpec FR-465 "Channel", FR-054).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ChannelOrdering {
    /// `unordered`.
    Unordered,
    /// `fifo`: receives follow the order of the FIFO key (see [`fifo_key`]).
    Fifo,
}

impl ChannelOrdering {
    /// The ordering a wire word names, `None` for any other word.
    #[ix_trace_rs::string_edge]
    fn from_wire(word: &str) -> Option<Self> {
        match word {
            "unordered" => Some(Self::Unordered),
            "fifo" => Some(Self::Fifo),
            _ => None,
        }
    }
}

/// The ordering policy the channel node `channel` carries.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `ordering` when the node has none,
/// [`ViewRefusal::MalformedMember`] when it is no `kind` group of a known
/// policy.
pub fn channel_ordering(channel: &CheckedSemanticNodeV2) -> Result<ChannelOrdering, ViewRefusal> {
    group_member(required(channel, "ordering")?, "kind")
        .and_then(text)
        .and_then(ChannelOrdering::from_wire)
        .ok_or_else(|| malformed(&channel.node_id, "ordering"))
}

/// A protocol clause's activation (FR-449).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseActivation {
    /// `on origin`: one instance, started with the initial state.
    Origin,
    /// `on each`: one instance per trigger record.
    Each,
}

impl ClauseActivation {
    /// The activation a wire word names, `None` for any other word.
    #[ix_trace_rs::string_edge]
    fn from_wire(word: &str) -> Option<Self> {
        match word {
            "origin" => Some(Self::Origin),
            "each" => Some(Self::Each),
            _ => None,
        }
    }
}

/// The activation the protocol clause node `clause` carries.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `activation` when the node has
/// none, [`ViewRefusal::MalformedMember`] when it is no `kind` group of a
/// known activation.
pub fn clause_activation(clause: &CheckedSemanticNodeV2) -> Result<ClauseActivation, ViewRefusal> {
    group_member(required(clause, "activation")?, "kind")
        .and_then(text)
        .and_then(ClauseActivation::from_wire)
        .ok_or_else(|| malformed(&clause.node_id, "activation"))
}

/// The trigger binder of an `on each` protocol clause, or `None` for
/// `on origin`.
///
/// # Errors
///
/// [`ViewRefusal`] when the clause is unknown or its checked activation is
/// malformed.
pub fn clause_activation_trigger(
    package: &IrCheckedPackage,
    clause: &CheckedNodeId,
) -> Result<Option<CheckedNodeId>, ViewRefusal> {
    let index = Index::new(package);
    let clause_node = index.clause(clause)?;
    let activation = required(clause_node, "activation")?;
    match group_member(activation, "kind").and_then(text) {
        Some("origin") => Ok(None),
        Some("each") => group_member(activation, "trigger")
            .and_then(reference)
            .cloned()
            .map(Some)
            .ok_or_else(|| malformed(clause, "activation.trigger")),
        _ => Err(malformed(clause, "activation")),
    }
}

/// The key of a FIFO channel: the parameter that stands for a message and the
/// `expression` node that reads the key over it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FifoKey<'n> {
    /// The binder node of the message parameter.
    pub binder: &'n CheckedNodeId,
    /// The key expression node.
    pub key: &'n CheckedNodeId,
}

/// The FIFO key the channel node `channel` carries.
///
/// # Errors
///
/// As [`channel_ordering`]; [`ViewRefusal::MalformedMember`] naming
/// `ordering` when the channel is `unordered`, which has no key, or when the
/// `binder` or `key` member is no reference.
pub fn fifo_key(channel: &CheckedSemanticNodeV2) -> Result<FifoKey<'_>, ViewRefusal> {
    let wrong = || malformed(&channel.node_id, "ordering");
    if channel_ordering(channel)? != ChannelOrdering::Fifo {
        return Err(wrong());
    }
    let ordering = required(channel, "ordering")?;
    Ok(FifoKey {
        binder: group_member(ordering, "binder")
            .and_then(reference)
            .ok_or_else(wrong)?,
        key: group_member(ordering, "key")
            .and_then(reference)
            .ok_or_else(wrong)?,
    })
}

/// The selector a wire word names, `None` for any other word.
#[ix_trace_rs::string_edge]
fn loss_selector_from_wire(word: &str) -> Option<LossSelector> {
    match word {
        "head" => Some(LossSelector::Head),
        "tail" => Some(LossSelector::Tail),
        "new" => Some(LossSelector::New),
        _ => None,
    }
}

/// A queue's overflow policy (FSpec FR-465 "Queue").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Overflow {
    /// `reject`: the send is refused.
    Reject,
    /// `block`: the send waits.
    Block,
    /// `loss`: a message is dropped, chosen by the selector.
    Loss(LossSelector),
}

/// The overflow policy the queue node `queue` carries.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `overflow` or `loss` when the node
/// lacks it, [`ViewRefusal::MalformedMember`] naming `overflow` when its word
/// is unknown, or naming `loss` when a `loss` policy carries no known selector
/// or another policy carries one.
pub fn queue_overflow(queue: &CheckedSemanticNodeV2) -> Result<Overflow, ViewRefusal> {
    let word =
        text(required(queue, "overflow")?).ok_or_else(|| malformed(&queue.node_id, "overflow"))?;
    let selector = members(queue, "loss", required(queue, "loss")?)?;
    let selector = match selector {
        [] => None,
        [one] => Some(
            text(one)
                .and_then(loss_selector_from_wire)
                .ok_or_else(|| malformed(&queue.node_id, "loss"))?,
        ),
        _ => return Err(malformed(&queue.node_id, "loss")),
    };
    match (word, selector) {
        ("reject", None) => Ok(Overflow::Reject),
        ("block", None) => Ok(Overflow::Block),
        ("loss", Some(selector)) => Ok(Overflow::Loss(selector)),
        ("reject" | "block", Some(_)) | ("loss", None) => Err(malformed(&queue.node_id, "loss")),
        _ => Err(malformed(&queue.node_id, "overflow")),
    }
}

/// The `channel` node the queue node `queue` belongs to.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `channel` when the node has none,
/// [`ViewRefusal::MalformedMember`] when it is no reference.
pub fn queue_channel(queue: &CheckedSemanticNodeV2) -> Result<&CheckedNodeId, ViewRefusal> {
    single(queue, "channel")
}

/// The choice-visibility evidence of a `choice` control: who decides and which
/// `expression` nodes that role sees at the decision (FSpec FR-466 "choice",
/// FR-172-AC-6). It is not the FR-227 visibility record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChoiceVisibility<'n> {
    /// The `choice` control the evidence belongs to.
    pub choice: &'n CheckedNodeId,
    /// The `protocol` or `role` node that owns the decision.
    pub owner: &'n CheckedNodeId,
    /// The `expression` nodes whose values the owner sees, in the order the
    /// node carries them.
    pub visible: Vec<&'n CheckedNodeId>,
}

/// The owner and visible set of the `choice` control `node`.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `operation` or `operator` when the
/// node is no application of a profile operator (a role or a value, for
/// example), [`ViewRefusal::MalformedMember`] naming `operator` when it names
/// an operator the protocol profile does not define or a control of another
/// operation, [`ViewRefusal::MissingMember`] naming `owner` or `visible` when
/// the node lacks it, [`ViewRefusal::MalformedMember`] naming that member when
/// `owner` is no reference or `visible` is no set of references.
pub fn choice_visibility(
    node: &CheckedSemanticNodeV2,
) -> Result<ChoiceVisibility<'_>, ViewRefusal> {
    if control_operation(node)? != ControlOperation::Choice {
        return Err(malformed(&node.node_id, "operator"));
    }
    Ok(ChoiceVisibility {
        choice: &node.node_id,
        owner: single(node, "owner")?,
        visible: references(node, "visible")?,
    })
}

/// The model selection carried by role `role`.
///
/// # Errors
///
/// [`ViewRefusal`] naming the missing or misshapen `model` member.
#[implements("FR-205-AC-1")]
pub fn role_model(role: &CheckedSemanticNodeV2) -> Result<ProtocolRoleModel<'_>, ViewRefusal> {
    match required(role, "model")? {
        CheckedTerm::Reference { target } => Ok(ProtocolRoleModel::Type(target)),
        term => text(term)
            .map(ProtocolRoleModel::WholeModel)
            .ok_or_else(|| malformed(&role.node_id, "model")),
    }
}

/// Whether the role node `role` is a replicated role, a template of role
/// instances drawn from a population (FSpec FR-465 "Role"): its
/// `replication` Group is not empty.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `replication` when the node has
/// none, [`ViewRefusal::MalformedMember`] when it is no Group.
pub fn role_is_replicated(role: &CheckedSemanticNodeV2) -> Result<bool, ViewRefusal> {
    let replication = required(role, "replication")?;
    Ok(!members(role, "replication", replication)?.is_empty())
}

/// The authored maximum of a replicated role, or `None` for a static role.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `replication` when the node has
/// none, [`ViewRefusal::MalformedMember`] when its replication shape or
/// maximum is malformed.
pub fn role_replication_maximum(role: &CheckedSemanticNodeV2) -> Result<Option<u64>, ViewRefusal> {
    let group = required(role, "replication")?;
    if members(role, "replication", group)?.is_empty() {
        return Ok(None);
    }
    let maximum = group_member(group, "max")
        .and_then(integer)
        .ok_or_else(|| malformed(&role.node_id, "replication.max"))?;
    Ok(Some(maximum))
}

/// A `parallel` control's join policy (FSpec FR-466 "parallel").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParallelJoinPolicy {
    /// `all`.
    All,
    /// `any`.
    Any,
    /// `quorum`.
    Quorum,
    /// `predicate`.
    Predicate,
}

impl ParallelJoinPolicy {
    /// The policy a wire word names, `None` for any other word.
    #[ix_trace_rs::string_edge]
    fn from_wire(word: &str) -> Option<Self> {
        match word {
            "all" => Some(Self::All),
            "any" => Some(Self::Any),
            "quorum" => Some(Self::Quorum),
            "predicate" => Some(Self::Predicate),
            _ => None,
        }
    }

    /// The policy's wire word.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::Any => "any",
            Self::Quorum => "quorum",
            Self::Predicate => "predicate",
        }
    }
}

/// A `parallel` control's join (FSpec FR-466 "parallel").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParallelJoin<'n> {
    /// The join policy.
    pub policy: ParallelJoinPolicy,
    /// The minimum number of finished branches for `quorum`.
    pub quorum: Option<u64>,
    /// The function used by `predicate`.
    pub predicate: Option<&'n CheckedNodeId>,
    /// The branch labels the join awaits, in ascending label order.
    pub joined: Vec<&'n str>,
    /// The `outstanding` policy word when written.
    pub outstanding: Option<&'n str>,
}

/// The structure of a control: what the protocol analysis engine reads of a
/// control's body beyond its causal edges (ADR-036 PA-3, PA-9).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ControlBody<'n> {
    /// A `sequence` and its children in execution order.
    Sequence {
        /// The children.
        children: Vec<&'n CheckedNodeId>,
    },
    /// A `choice`: its owner and its cases in label order.
    Choice {
        /// The owning `protocol` or `role` node.
        owner: &'n CheckedNodeId,
        /// The `(label, body)` cases, ascending by label bytes.
        cases: Vec<(&'n str, &'n CheckedNodeId)>,
    },
    /// A `parallel`: its branches in label order and its join.
    Parallel {
        /// The `(label, body)` branches, ascending by label bytes.
        branches: Vec<(&'n str, &'n CheckedNodeId)>,
        /// The join.
        join: ParallelJoin<'n>,
    },
    /// A `send` on a channel.
    Send {
        /// The `channel` node.
        channel: &'n CheckedNodeId,
        /// The payload binder node.
        binder: &'n CheckedNodeId,
    },
    /// A `receive` of a `send` on a channel.
    Receive {
        /// The `channel` node.
        channel: &'n CheckedNodeId,
        /// The `send` control received.
        of: &'n CheckedNodeId,
        /// The payload binder node.
        binder: &'n CheckedNodeId,
    },
    /// An `attempt`'s checked package references and memory ordering.
    Attempt {
        /// The role that owns the attempt.
        role: &'n CheckedNodeId,
        /// The operation anchor selected by the attempt.
        operation: &'n CheckedNodeId,
        /// The explicit memory ordering, or `None` when omitted.
        ordering: Option<filament_semantic_value::protocol::AccessOrdering>,
        /// The state clauses the attempt contracts, in authored order.
        contracts: Vec<&'n CheckedNodeId>,
        /// The attempt result binder.
        binder: &'n CheckedNodeId,
        /// The optional constraint expression node.
        constraint: Option<&'n CheckedNodeId>,
    },
    /// A recommendation's operation call and result-free constraint.
    Recommend {
        /// The observing role.
        role: &'n CheckedNodeId,
        /// The selected operation anchor.
        operation: &'n CheckedNodeId,
        /// The selected contracts, in authored order.
        contracts: Vec<&'n CheckedNodeId>,
        /// The result-free constraint expression.
        constraint: &'n CheckedNodeId,
    },
    /// An `effect` operation and its enclosing attempt.
    Effect {
        /// The attempt this operation affects.
        attempt: &'n CheckedNodeId,
        /// The result binder.
        binder: &'n CheckedNodeId,
        /// The optional constraint expression node.
        constraint: Option<&'n CheckedNodeId>,
    },
    /// A domain `event` and its admitted result binder.
    Event {
        /// The acting role, when authored.
        role: Option<&'n CheckedNodeId>,
        /// The event record binder.
        binder: &'n CheckedNodeId,
        /// The optional constraint expression node.
        constraint: Option<&'n CheckedNodeId>,
    },
    /// A `commit` and its admitted result binder.
    Commit {
        /// The acting role, when authored.
        role: Option<&'n CheckedNodeId>,
        /// The commit record binder.
        binder: &'n CheckedNodeId,
        /// The optional constraint expression node.
        constraint: Option<&'n CheckedNodeId>,
    },
    /// A `check` condition slot.
    Check {
        /// The optional constraint expression node.
        constraint: Option<&'n CheckedNodeId>,
    },
    /// A `fence` memory ordering.
    Fence {
        /// The fence ordering.
        ordering: filament_semantic_value::protocol::AccessOrdering,
    },
    /// Any other control: the operation names it.
    Other(ControlOperation),
}

/// The structure of the control `node`.
///
/// # Errors
///
/// [`ViewRefusal`] as [`control_operation`], naming the member a control of
/// that operation lacks or holds in another shape.
#[implements("FR-1048-AC-2")]
#[implements("FR-226-AC-7", "FR-940-AC-6")]
pub fn control_body(node: &CheckedSemanticNodeV2) -> Result<ControlBody<'_>, ViewRefusal> {
    Ok(match control_operation(node)? {
        ControlOperation::Sequence => ControlBody::Sequence {
            children: references(node, "children")?,
        },
        ControlOperation::Choice => ControlBody::Choice {
            owner: single(node, "owner")?,
            cases: records(node, "cases")?,
        },
        ControlOperation::Parallel => {
            let join = required(node, "join")?;
            let policy = group_member(join, "policy")
                .and_then(text)
                .and_then(ParallelJoinPolicy::from_wire)
                .ok_or_else(|| malformed(&node.node_id, "join"))?;
            let outstanding = match optional(node, "outstanding")? {
                None => None,
                Some(word) => {
                    Some(text(word).ok_or_else(|| malformed(&node.node_id, "outstanding"))?)
                }
            };
            let quorum = group_member(join, "count").and_then(integer);
            let predicate = group_member(join, "predicate").and_then(reference);
            if (policy == ParallelJoinPolicy::Quorum && quorum.is_none())
                || (policy == ParallelJoinPolicy::Predicate && predicate.is_none())
            {
                return Err(malformed(&node.node_id, "join"));
            }
            ControlBody::Parallel {
                branches: records(node, "branches")?,
                join: ParallelJoin {
                    policy,
                    quorum,
                    predicate,
                    joined: group_texts(node, "joined")?,
                    outstanding,
                },
            }
        }
        ControlOperation::Send => ControlBody::Send {
            channel: single(node, "channel")?,
            binder: single(node, "binder")?,
        },
        ControlOperation::Receive => ControlBody::Receive {
            channel: single(node, "channel")?,
            of: single(node, "of")?,
            binder: single(node, "binder")?,
        },
        ControlOperation::Attempt => ControlBody::Attempt {
            role: single(node, "role")?,
            operation: single(node, "operation")?,
            ordering: optional_ordering(node, "ordering")?,
            contracts: references(node, "contracts")?,
            binder: single(node, "binder")?,
            constraint: Some(single(node, "constraint")?),
        },
        ControlOperation::Recommend => ControlBody::Recommend {
            role: single(node, "role")?,
            operation: single(node, "operation")?,
            contracts: references(node, "contracts")?,
            constraint: single(node, "constraint")?,
        },
        ControlOperation::Effect => ControlBody::Effect {
            attempt: single(node, "of")?,
            binder: single(node, "binder")?,
            constraint: Some(single(node, "constraint")?),
        },
        ControlOperation::Event => ControlBody::Event {
            role: Some(single(node, "role")?),
            binder: single(node, "binder")?,
            constraint: Some(single(node, "constraint")?),
        },
        ControlOperation::Commit => ControlBody::Commit {
            role: Some(single(node, "role")?),
            binder: single(node, "binder")?,
            constraint: Some(single(node, "constraint")?),
        },
        ControlOperation::Check => ControlBody::Check {
            constraint: Some(single(node, "condition")?),
        },
        ControlOperation::Fence => ControlBody::Fence {
            ordering: ordering_word(
                node,
                "ordering",
                text(required(node, "ordering")?)
                    .ok_or_else(|| malformed(&node.node_id, "ordering"))?,
            )?,
        },
        other => ControlBody::Other(other),
    })
}

fn optional_ordering(
    node: &Node,
    member: &'static str,
) -> Result<Option<filament_semantic_value::protocol::AccessOrdering>, ViewRefusal> {
    optional_text(node, member)?
        .map(|word| ordering_word(node, member, word))
        .transpose()
}

#[ix_trace_rs::string_edge]
fn ordering_word(
    node: &Node,
    member: &'static str,
    word: &str,
) -> Result<filament_semantic_value::protocol::AccessOrdering, ViewRefusal> {
    match word {
        "relaxed" => Ok(filament_semantic_value::protocol::AccessOrdering::Relaxed),
        "acquire" => Ok(filament_semantic_value::protocol::AccessOrdering::Acquire),
        "release" => Ok(filament_semantic_value::protocol::AccessOrdering::Release),
        "acq_rel" => Ok(filament_semantic_value::protocol::AccessOrdering::AcqRel),
        "seq_cst" => Ok(filament_semantic_value::protocol::AccessOrdering::SeqCst),
        _ => Err(malformed(&node.node_id, member)),
    }
}

/// Every node the decision facts of the `choice` control `choice` read: the
/// nodes its `visible` expressions reference, followed through the value
/// nodes (expressions) they reference in turn. A receive's payload binder in
/// this set means the choice's outcome is a function of that message's payload
/// (FSpec FR-053-AC-1, FR-466 "Decision facts").
///
/// # Errors
///
/// [`ViewRefusal`] as [`choice_visibility`]; [`ViewRefusal::MissingMember`]
/// naming `visible` when a listed expression is absent from the package.
pub fn decision_reads(
    package: &IrCheckedPackage,
    choice: &CheckedSemanticNodeV2,
) -> Result<BTreeSet<CheckedNodeId>, ViewRefusal> {
    let visible = choice_visibility(choice)?.visible;
    reads_from(&Index::new(package), &choice.node_id, "visible", &visible)
}

/// The binders the `visible` expressions of the `repeat` control `node` read:
/// the guard facts a role that sent or received those messages is told (PA-27,
/// PA-32), as [`decision_reads`] gives for a `choice`.
///
/// # Errors
///
/// [`ViewRefusal`] as [`control_operation`]; [`ViewRefusal::MalformedMember`]
/// naming `operator` when the node is no `repeat`;
/// [`ViewRefusal::MissingMember`] naming `visible` when the node lacks it.
pub fn repeat_decision_reads(
    package: &IrCheckedPackage,
    node: &CheckedSemanticNodeV2,
) -> Result<BTreeSet<CheckedNodeId>, ViewRefusal> {
    if control_operation(node)? != ControlOperation::Repeat {
        return Err(malformed(&node.node_id, "operator"));
    }
    let visible = references(node, "visible")?;
    reads_from(&Index::new(package), &node.node_id, "visible", &visible)
}

/// The original checked role that owns a repeat decision.
///
/// # Errors
///
/// [`ViewRefusal`] naming `operator` when `node` is not a repeat, or `owner`
/// when its original admitted owner is absent or is not a reference.
#[implements("FR-990-AC-12")]
pub fn repeat_owner(node: &CheckedSemanticNodeV2) -> Result<&CheckedNodeId, ViewRefusal> {
    if control_operation(node)? != ControlOperation::Repeat {
        return Err(malformed(&node.node_id, "operator"));
    }
    single(node, "owner")
}

/// Whether the FIFO key of the channel node `channel` reads the message
/// binder: when it does not, every message of the channel carries an equal
/// key value.
///
/// # Errors
///
/// [`ViewRefusal`] as [`fifo_key`]; [`ViewRefusal::MissingMember`] naming
/// `ordering` when the key node is absent from the package.
pub fn fifo_key_reads_message(
    package: &IrCheckedPackage,
    channel: &CheckedSemanticNodeV2,
) -> Result<bool, ViewRefusal> {
    let FifoKey { binder, key } = fifo_key(channel)?;
    let reads = reads_from(&Index::new(package), &channel.node_id, "ordering", &[key])?;
    Ok(reads.contains(binder))
}

/// Every node `root` references, in term pre-order, found from a heap stack.
fn collect_references<'t>(root: &'t CheckedTerm, out: &mut Vec<&'t CheckedNodeId>) {
    let mut pending = vec![root];
    while let Some(term) = pending.pop() {
        match term {
            CheckedTerm::Reference { target } => out.push(target),
            CheckedTerm::Application { arguments, .. } => pending.extend(arguments.iter().rev()),
            CheckedTerm::Aggregate { members, .. } => pending.extend(members.iter().rev()),
            CheckedTerm::Binding { value, .. } => pending.push(value),
            _ => {}
        }
    }
}

/// The nodes referenced from `start`, followed through `value` nodes.
fn reads_from(
    index: &Index<'_>,
    owner: &CheckedNodeId,
    member: &'static str,
    start: &[&CheckedNodeId],
) -> Result<BTreeSet<CheckedNodeId>, ViewRefusal> {
    let mut seen = BTreeSet::new();
    // The start nodes are the expressions themselves and are always read;
    // a node they reference is read through only when it is a value node.
    let mut pending: Vec<(&CheckedNodeId, bool)> = start.iter().map(|id| (*id, true)).collect();
    while let Some((id, forced)) = pending.pop() {
        if !seen.insert(id.clone()) {
            continue;
        }
        let node = index.target(owner, member, id)?;
        if forced || matches!(index.kind(node), Some(CheckedNodeKind::Value(_))) {
            let mut found = Vec::new();
            collect_references(&node.body, &mut found);
            pending.extend(found.into_iter().map(|id| (id, false)));
        }
    }
    Ok(seen)
}

/// A binder a control introduces: its node, name and level (FSpec FR-464
/// "Binders").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Binder<'p> {
    /// The `value`/`parameter` node.
    pub node: &'p CheckedNodeId,
    /// The binder's name.
    pub name: &'p str,
    /// The binder's level.
    pub level: u64,
}

/// The binder the control `control` introduces through its `binder` argument.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `binder` when the control has none
/// or its target is absent, [`ViewRefusal::MalformedMember`] when the target
/// body is no `name`/`level` aggregate.
pub fn binder<'p>(
    package: &'p IrCheckedPackage,
    control: &'p CheckedSemanticNodeV2,
) -> Result<Binder<'p>, ViewRefusal> {
    let target = single(control, "binder")?;
    let node = Index::new(package).target(&control.node_id, "binder", target)?;
    let name = group_member(&node.body, "name").and_then(text);
    let level = group_member(&node.body, "level").and_then(integer);
    name.zip(level)
        .map(|(name, level)| Binder {
            node: &node.node_id,
            name,
            level,
        })
        .ok_or_else(|| malformed(&control.node_id, "binder"))
}

/// The model declaration node owning the clause `clause`.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `owner_model` when the clause has no
/// edge.
pub fn owner_model(clause: &CheckedSemanticNodeV2) -> Result<&CheckedNodeId, ViewRefusal> {
    clause
        .owner_model
        .as_ref()
        .ok_or_else(|| missing(&clause.node_id, "owner_model"))
}

/// The declaration `node` makes: its identity triple (`node_id`) and its
/// qualified name.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `declaration` when the node has none.
pub fn declaration(
    node: &CheckedSemanticNodeV2,
) -> Result<(&CheckedNodeId, &[Box<str>]), ViewRefusal> {
    node.declaration
        .as_ref()
        .map(|declared| (&node.node_id, declared.qualified_name.as_slice()))
        .ok_or_else(|| missing(&node.node_id, "declaration"))
}

/// The source-map entries of the node `node`: its locus.
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `source_map` when the map holds no
/// entry of the node.
pub fn locus<'p>(
    source_map: &'p [CheckedSourceMapEntry],
    node: &CheckedNodeId,
) -> Result<Vec<&'p CheckedSourceMapEntry>, ViewRefusal> {
    let found: Vec<_> = source_map
        .iter()
        .filter(|entry| &entry.node_id == node)
        .collect();
    if found.is_empty() {
        Err(missing(node, "source_map"))
    } else {
        Ok(found)
    }
}

/// The clock binding row of the temporal clause `clause` among the package's
/// `temporal_bindings` rows (`IrCheckedPackage::temporal_bindings`).
///
/// # Errors
///
/// [`ViewRefusal::MissingMember`] naming `temporal_bindings` when `rows` has no
/// row of the clause.
pub fn temporal_binding<'p>(
    rows: &'p [TemporalBinding],
    clause: &CheckedNodeId,
) -> Result<&'p TemporalBinding, ViewRefusal> {
    rows.iter()
        .find(|row| &row.declaration == clause)
        .ok_or_else(|| missing(clause, "temporal_bindings"))
}

/// The dependency selection of the library `identity`.
///
/// # Errors
///
/// [`ViewRefusal::MissingSelection`] naming `dependency_selections`.
pub fn dependency<'l>(
    lock: &'l CheckedPackageLock,
    identity: &str,
) -> Result<&'l CheckedDependencySelection, ViewRefusal> {
    lock.dependency_selections
        .iter()
        .find(|selection| &*selection.identity == identity)
        .ok_or_else(|| ViewRefusal::MissingSelection {
            member: "dependency_selections",
            name: identity.to_owned(),
        })
}

/// The locked source document of `identity`.
///
/// # Errors
///
/// [`ViewRefusal::MissingSelection`] naming `sources`.
pub fn source<'l>(
    lock: &'l CheckedPackageLock,
    identity: &str,
) -> Result<&'l CheckedSourceRef, ViewRefusal> {
    lock.sources
        .iter()
        .find(|locked| &*locked.identity == identity)
        .ok_or_else(|| ViewRefusal::MissingSelection {
            member: "sources",
            name: identity.to_owned(),
        })
}

/// The selection the lock makes for `role`: the profile selection a node's law
/// names (`{ authority, identity }` of the definition only).
///
/// # Errors
///
/// [`ViewRefusal::MissingSelection`] naming `profile_selections`.
pub fn selection(
    lock: &CheckedPackageLock,
    role: CheckedSelectionRole,
) -> Result<&CheckedArtifactRef, ViewRefusal> {
    lock.profile_selections
        .iter()
        .find(|selected| selected.role == role)
        .map(|selected| &selected.definition)
        .ok_or_else(|| ViewRefusal::MissingSelection {
            member: "profile_selections",
            name: format!("{role:?}"),
        })
}

/// Builds the typed refusal for a missing protocol-view member.
fn malformed(node: &CheckedNodeId, member: &'static str) -> ViewRefusal {
    ViewRefusal::MalformedMember {
        node: node.clone(),
        member,
    }
}

/// The protocol clause nodes of `package` in package order, each with its
/// execution view. The position in this list is the protocol index a step
/// read and a step position share on the package route.
#[implements("FSpec-FR-828-AC-3")]
fn protocol_views(package: &IrCheckedPackage) -> impl Iterator<Item = ProtocolExecutionView<'_>> {
    package
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| {
            package.node_kind(&node.node_id)
                == Some(filament_contract_model::CheckedNodeKind::Protocol(
                    filament_contract_model::ProtocolForm::ProtocolClause,
                ))
        })
        .filter_map(|node| protocol_execution_view(package, &node.node_id).ok())
}

/// The protocol index and control id of the control node `target`: the
/// numbering a protocol step read (`NodeKind::StepRead`) and a protocol step
/// position (`StepPosition`) share on the package route (FSpec FR-828 "Values
/// at a position"). `None` for a node that is no control of any protocol.
#[must_use]
#[implements("FSpec-FR-828-AC-3")]
pub fn step_read_site(
    package: &IrCheckedPackage,
    target: &CheckedNodeId,
) -> Option<(usize, ProtocolNodeId)> {
    protocol_views(package)
        .enumerate()
        .find_map(|(protocol, view)| {
            view.controls
                .iter()
                .find(|control| &control.node.node_id == target)
                .map(|control| (protocol, control.id))
        })
}

/// The index of the protocol named `name` among the protocols of `package`,
/// the protocol index of its step positions.
#[must_use]
#[implements("FSpec-FR-828-AC-3")]
pub fn protocol_index(package: &IrCheckedPackage, name: &str) -> Option<usize> {
    protocol_views(package).position(|view| view.name == name)
}

#[cfg(test)]
mod stack_safety {
    use super::*;
    use crate::term_scan::deep::{
        aggregate_chain, binding_chain, dismantle, id, on_small_stack, DEPTH,
    };

    /// The recursive form this module replaced.
    fn recursive_collect<'t>(term: &'t CheckedTerm, out: &mut Vec<&'t CheckedNodeId>) {
        match term {
            CheckedTerm::Reference { target } => out.push(target),
            CheckedTerm::Application { arguments, .. } => {
                arguments
                    .iter()
                    .for_each(|argument| recursive_collect(argument, out));
            }
            CheckedTerm::Aggregate { members, .. } => {
                members.iter().for_each(|held| recursive_collect(held, out));
            }
            CheckedTerm::Binding { value, .. } => recursive_collect(value, out),
            _ => {}
        }
    }

    /// The references come out in the recursive form's order.
    #[test]
    fn collect_references_matches_the_recursive_form() {
        let term = CheckedTerm::aggregate(vec![
            CheckedTerm::reference(id(1)),
            CheckedTerm::binding(
                "b",
                CheckedTerm::aggregate(vec![
                    CheckedTerm::reference(id(2)),
                    CheckedTerm::literal_text(id(9), "x"),
                    CheckedTerm::reference(id(3)),
                ]),
            ),
            CheckedTerm::reference(id(4)),
        ]);
        let (mut found, mut expected) = (Vec::new(), Vec::new());
        collect_references(&term, &mut found);
        recursive_collect(&term, &mut expected);
        assert_eq!(found, expected);
        assert_eq!(found, [&id(1), &id(2), &id(3), &id(4)]);
    }

    /// A reference under 100,000 nested aggregates and bindings is found on a
    /// 512 KiB stack.
    #[test]
    fn collect_references_walks_a_deep_term_on_a_small_stack() {
        on_small_stack(|| {
            let term = aggregate_chain(
                DEPTH,
                binding_chain(DEPTH, "b", CheckedTerm::reference(id(5))),
            );
            let mut found = Vec::new();
            collect_references(&term, &mut found);
            assert_eq!(found, [&id(5)]);
            dismantle(term);
        });
    }
}
