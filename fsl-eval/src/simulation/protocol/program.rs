// SPDX-License-Identifier: AGPL-3.0-or-later
//! The static structure a protocol system walks, read once from the checked
//! protocol clause: each control's kind, name, path, parent and children;
//! each attempt's operation and selected contracts; each join's policy;
//! each `choice`'s cases, `repeat`'s parts, `await`'s parts and `check`'s
//! condition; each event, `send` and `receive` node's record and channel;
//! each channel's premises; each binder's slot and readers; and each
//! control's place in the tree and its innermost enclosing `repeat` body,
//! from which a rest point's reachable readers follow (ADR-027 PS-3, PS-5,
//! PS-6, PS-7, FO-1).
//!
//! Every walk keeps its own explicit order (tree order, or its reverse), so a
//! control tree of any depth is read without recursion.

use filament_checked::model::protocol::{
    CheckedActivation, CheckedCommit, CheckedJoinPolicy, CheckedLifetime, CheckedOrdering,
    CheckedOutstanding, CheckedProtocol, CheckedTerminalMember, ControlStep, EdgeKind, Port,
};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::ControlFlow;

use filament_checked::key::DeclarationKey;
use filament_checked::model::protocol::CaptureOwner;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{EffectiveId, NodeKey, StorageBox, ValueType};

use crate::context::EvalContext;
use filament_semantic_value::protocol::{
    AccessOrdering, ChannelDelivery, ChannelOverflow, LossSelector,
};

use filament_checked::CheckedBody;
use ix_trace_rs::implements;

use super::{Capacities, ProtocolRefusal, Unsupported};
use crate::simulation::model::ModelSystem;

/// The source or package predicate that classifies a stopped live instance.
pub(super) enum Terminal<'a> {
    None,
    Any,
    SourceWhen(&'a CheckedBody),
    PackageWhen(crate::value::ProtocolSlot),
}

/// One control of the `run` tree.
pub(super) struct Control {
    pub(super) step: ControlStep,
    pub(super) name: String,
    /// The static declaration path (FSpec FR-425 `<node>`).
    pub(super) text: String,
    pub(super) parent: Option<ProtocolNodeId>,
    pub(super) children: Vec<ProtocolNodeId>,
}

/// One `attempt`: its operation and the clauses its `contracts` select.
pub(super) struct Attempt<'a> {
    pub(super) declaring: EffectiveId,
    pub(super) operation: String,
    pub(super) receiver: EffectiveId,
    pub(super) contracts: std::sync::Arc<BTreeSet<NodeKey>>,
    pub(super) constraint: Option<&'a CheckedBody>,
    /// The binder's slot when the operation's result is a value of the
    /// binder's type: the attempt binds its result (ADR-027 ST-1).
    pub(super) binds: Option<usize>,
}

/// One checked recommendation's operation call and result-free constraint.
pub(super) struct Recommendation<'a> {
    pub(super) role: String,
    pub(super) declaring: EffectiveId,
    pub(super) operation: String,
    pub(super) receiver: EffectiveId,
    pub(super) contracts: std::sync::Arc<BTreeSet<NodeKey>>,
    pub(super) constraint: Option<&'a CheckedBody>,
}

/// One `parallel`'s join (ADR-027 ST-6, ST-7).
pub(super) struct Join {
    pub(super) policy: CheckedJoinPolicy,
    pub(super) joined: Vec<String>,
    pub(super) outstanding: Option<CheckedOutstanding>,
    /// Each branch's label and body, in authored order.
    pub(super) branches: Vec<(String, ProtocolNodeId)>,
}

/// One `repeat` (ADR-027 PS-6, FO-1): its body, its `exhausted` control,
/// its iteration maximum and its guard.
pub(super) struct Loop<'a> {
    pub(super) body: ProtocolNodeId,
    pub(super) exhausted: Option<ProtocolNodeId>,
    pub(super) max: Option<u64>,
    pub(super) post_test: bool,
    pub(super) guard: LoopGuard<'a>,
    /// The checked proof attached to this repeat, when present.
    pub(super) proof: Option<LoopProof<'a>>,
}

/// The native proof authority retained by a repeat on either input route.
#[derive(Clone)]
pub(super) enum LoopProof<'a> {
    Source(&'a filament_checked::model::protocol::CheckedLoopProof),
    Package(StorageBox<super::package_program::PackageLoopProof>),
}

/// The admitted expression used at a repeat decision.
pub(super) enum LoopGuard<'a> {
    Source(&'a CheckedBody),
    Package,
}

/// A choice case's guard, retaining the selected route's native expression authority.
pub(super) enum ChoiceGuard<'a> {
    Source(&'a CheckedBody),
    Package(crate::value::ProtocolSlot),
}

/// One `await` (ADR-027 ST-8): its matched event node, its `then` control
/// and its `timeout` control.
pub(super) struct Await {
    pub(super) event: ProtocolNodeId,
    pub(super) then: ProtocolNodeId,
    pub(super) timeout: ProtocolNodeId,
}

/// The record a node's step binds (ADR-027 ST-2 to ST-4): its constraint,
/// the binder's slot and the record type it ranges over.
pub(super) struct Record<'a> {
    pub(super) constraint: Option<&'a CheckedBody>,
    pub(super) slot: usize,
    pub(super) record_type: ValueType,
}

/// One checked `related by` premise of an event step (FR-731).
pub(super) struct Related<'a> {
    pub(super) relationship: DeclarationKey,
    pub(super) alias: &'a str,
    pub(super) ends: RelatedEnds<'a>,
}

/// Correlation ends retain the admitted route's expression authority.
pub(super) enum RelatedEnds<'a> {
    Source([&'a CheckedBody; 2]),
    Package([crate::value::ProtocolSlot; 2]),
}

/// An ordinary runtime expression and the authority for its stage's binder frame.
#[derive(Clone)]
pub(super) enum Expression<'a> {
    Source(&'a CheckedBody),
    Package {
        slot: crate::value::ProtocolSlot,
        binders: Vec<filament_contract_model::CheckedNodeId>,
        binder_keys: Vec<NodeKey>,
    },
}

/// One `send` or `receive` (ADR-027 ST-3, ST-4): its record, its channel
/// and, for a `receive`, the `send` node its `of` names.
pub(super) struct Message<'a> {
    pub(super) record: Record<'a>,
    pub(super) channel: usize,
    pub(super) from: Option<ProtocolNodeId>,
}

/// One channel (ADR-027 PS-7, FSpec FR-170): its qualified name and its
/// premises, the `fifo` key included.
pub(super) struct Channel<'a> {
    pub(super) name: String,
    pub(super) capacity: usize,
    pub(super) overflow: ChannelOverflow,
    pub(super) delivery: ChannelDelivery,
    /// Whether the queue is a sequence in send order: an `unordered` channel
    /// whose overflow is `loss head` or `loss tail` (PS-7). Delivery from it
    /// still takes any entry (ST-4).
    pub(super) send_ordered: bool,
    /// The `fifo` key over the message binder; `None` for `unordered`.
    pub(super) key: Option<ChannelKey<'a>>,
}

/// A source body or admitted package slot for the channel's FIFO key.
pub(super) enum ChannelKey<'a> {
    Source(&'a CheckedBody),
    Package {
        binder: filament_contract_model::CheckedNodeId,
        slot: crate::value::ProtocolSlot,
    },
}

impl Channel<'_> {
    /// Whether the delivery premise admits `duplicate` (ST-5).
    pub(super) fn duplicates(&self) -> bool {
        matches!(
            self.delivery,
            ChannelDelivery::Unknown | ChannelDelivery::AtLeastOnce
        )
    }

    /// Whether the delivery premise admits `lose` (ST-5).
    pub(super) fn loses(&self) -> bool {
        matches!(
            self.delivery,
            ChannelDelivery::Unknown | ChannelDelivery::AtMostOnce
        )
    }
}

/// The `finish` node.
pub(super) struct Finish<'a> {
    pub(super) node: ProtocolNodeId,
    pub(super) text: String,
    pub(super) constraint: Option<&'a CheckedBody>,
    /// The binder's slot and type.
    pub(super) binder: (usize, ValueType),
}

/// One `compensate` template (ADR-027 CP-1 to CP-5, FR-381): its qualified
/// name, its forward effect, its operation, its trigger type and guard, its
/// captures by stage, its authored attempt count, its retry relation, its
/// commit node and its recovery predicate.
///
/// Each expression reads the slots FR-381's stage table binds, in the order
/// the checker binds them (`P` the protocol captures, `A` the activation
/// binder when the protocol activates `on each`): a registration capture
/// `[forward, over, A, P, earlier registration captures]`; the trigger guard
/// `[trigger, P, registration captures, over]`; an activation capture
/// `[trigger, over, P, registration captures, earlier activation captures]`;
/// the retry relation `[earlier, later, P, registration captures, activation
/// captures, over]`; the recovery predicate `[recovery, P, registration
/// captures, activation captures, over]`.
#[derive(Clone)]
pub(super) struct Template<'a> {
    /// The admitted template root for package-side bounds and diagnostics.
    pub(super) identity: Option<NodeKey>,
    /// `<protocol>::<template>`, as a channel is named (PS-7).
    pub(super) name: String,
    pub(super) effect: ProtocolNodeId,
    pub(super) declaring: EffectiveId,
    pub(super) operation: String,
    pub(super) trigger: StorageBox<ValueType>,
    pub(super) guard: Expression<'a>,
    /// The registration captures, then the activation captures, by name.
    pub(super) registration: Vec<(String, Expression<'a>)>,
    pub(super) activation: Vec<(String, Expression<'a>)>,
    /// The authored `attempts n`, at least 1.
    pub(super) attempts: u64,
    /// The template's attempt type: each `cattempt` takes one record of it
    /// (ST-11).
    pub(super) attempt_type: StorageBox<ValueType>,
    /// Whether the retry relation reads its `earlier` binder, so that the
    /// thread keeps its attempt record (PS-8).
    pub(super) keeps_attempt: bool,
    pub(super) retry: Expression<'a>,
    pub(super) commit: Option<ProtocolNodeId>,
    /// The recovery binder's finite record type.
    pub(super) recovery_type: StorageBox<ValueType>,
    /// Whether the predicate reads its recovery binder.
    pub(super) reads_recovery: bool,
    pub(super) recover: Expression<'a>,
    /// The replicated role (an index into [`Program::replicated`]) that
    /// owns the template's compensation attempt, if it is replicated.
    pub(super) role: Option<usize>,
}

/// A replicated role's lifetime (ADR-027 RR-4).
pub(super) enum Lifetime<'a> {
    /// The instance retires when its protocol instance finishes.
    Workflow,
    /// The instance retires in the step after which no live thread can
    /// reach any node the role owns.
    Scope,
    /// `retire(r, o)` is a step once the predicate holds; it reads `[over,
    /// activation binder, role instance]`, the binders of `C0` and the
    /// role's own.
    Until(Expression<'a>),
}

/// One replicated role `role r each T from pop max n lifetime L` (ADR-027
/// RR-1 to RR-4).
pub(super) struct Replicated<'a> {
    pub(super) name: String,
    /// The object type the role's instances are objects of.
    pub(super) object: EffectiveId,
    pub(super) max: u64,
    pub(super) lifetime: Lifetime<'a>,
    /// The nodes the role owns, in node order: where the role acts and
    /// decides.
    pub(super) owns: Vec<ProtocolNodeId>,
}

/// `activation on each (x: T) when {g}` (ADR-027 AE-1, ST-13).
pub(super) struct ProtocolActivation<'a> {
    /// The trigger record's type.
    pub(super) record_type: ValueType,
    /// The authored guard; `None` when no guard was written.
    pub(super) guard: Option<ActivationGuard<'a>>,
}

/// The route's own activation predicate and binder authority.
pub(super) enum ActivationGuard<'a> {
    Source(&'a CheckedBody),
    Package(crate::value::ProtocolSlot),
}

/// Where a thread rests (ADR-027 PS-3), by node identity.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Rest {
    /// An event node: an `attempt`, `send`, `receive`, domain `event` or
    /// `commit`.
    Node(ProtocolNodeId),
    /// An `await`, whose matched event or `timeout` steps.
    Await(ProtocolNodeId),
    /// A `check` whose value is false.
    Check(ProtocolNodeId),
    /// A `parallel` waiting to fork.
    Fork(ProtocolNodeId),
    /// The join of a `parallel` the thread forked.
    Join(ProtocolNodeId),
    /// The `finish` node (root threads only).
    Finish,
    /// A compensation thread at its compensation attempt, by its template's
    /// index (ADR-027 CP-3).
    Compensate(usize),
    /// A compensation thread at its retry point, by its template's index.
    Retry(usize),
    /// The end of a branch body.
    End,
}

/// What a settling can do, whatever its guards decide.
#[derive(Default)]
pub(super) struct SettleWalk {
    /// Whether it can end a branch body.
    pub(super) ends: bool,
    /// Whether settling reaches another explicit protocol step first.
    pub(super) stops: bool,
    /// The `choice`, `repeat` and `check` nodes whose guards it can read.
    pub(super) guards: BTreeSet<ProtocolNodeId>,
}

/// Where settling starts (ADR-027 FO-1).
#[derive(Clone, Copy, Debug)]
pub(super) enum Cursor {
    /// Entering a control.
    Enter(ProtocolNodeId),
    /// Leaving a control.
    Exit(ProtocolNodeId),
    /// At a `repeat`'s guard: on entry and after each pass of its body.
    Guard(ProtocolNodeId),
}

/// The structure of one checked protocol clause.
pub(super) struct Program<'a> {
    pub(super) root: ProtocolNodeId,
    pub(super) controls: BTreeMap<ProtocolNodeId, Control>,
    pub(super) attempts: BTreeMap<ProtocolNodeId, Attempt<'a>>,
    pub(super) recommendations: BTreeMap<ProtocolNodeId, Recommendation<'a>>,
    pub(super) joins: BTreeMap<ProtocolNodeId, Join>,
    pub(super) loops: BTreeMap<ProtocolNodeId, Loop<'a>>,
    /// Each choice's cases and guards, in its native definition's order.
    pub(super) choices: BTreeMap<ProtocolNodeId, Vec<(ProtocolNodeId, ChoiceGuard<'a>)>>,
    pub(super) awaits: BTreeMap<ProtocolNodeId, Await>,
    /// Each `check`'s condition.
    pub(super) checks: BTreeMap<ProtocolNodeId, &'a CheckedBody>,
    /// Each `fence`'s ordering, by its label (ADR-027 TS-2).
    pub(super) fences: BTreeMap<ProtocolNodeId, AccessOrdering>,
    /// Each `effect`, domain `event` and `commit` node's record.
    pub(super) events: BTreeMap<ProtocolNodeId, Record<'a>>,
    /// Each event step's relationship premises, in source order.
    pub(super) related: BTreeMap<ProtocolNodeId, Vec<Related<'a>>>,
    pub(super) messages: BTreeMap<ProtocolNodeId, Message<'a>>,
    /// Execution lookup for a message's route-independent declaration path.
    message_nodes: BTreeMap<String, ProtocolNodeId>,
    pub(super) channels: Vec<Channel<'a>>,
    pub(super) finish: Finish<'a>,
    /// Each binder slot's node, `None` for the `over` input.
    pub(super) slots: Vec<Option<ProtocolNodeId>>,
    /// Package binder node ids aligned to `slots`, `None` on the source route.
    pub(super) package_binders: Vec<Option<filament_contract_model::CheckedNodeId>>,
    /// Original exact binder keys produced during the package constructor's
    /// existing reader derivation. Source has no package key column. The
    /// constructor moves this actual product; diagnostics never remints it.
    pub(super) package_binder_keys: Vec<Option<NodeKey>>,
    /// Each binder slot's readers.
    pub(super) readers: Vec<BTreeSet<ProtocolNodeId>>,
    /// The binder slot of each node that has one.
    pub(super) binder_of: BTreeMap<ProtocolNodeId, usize>,
    /// Each binder slot's declared type.
    binder_types: Vec<ValueType>,
    /// The protocol's `terminal` member.
    pub(super) terminal: Terminal<'a>,
    /// The `compensate` templates, in source order.
    pub(super) templates: Vec<Template<'a>>,
    /// Each `effect` node's attempt, from the `Effect` edges (ST-2).
    pub(super) effects: BTreeMap<ProtocolNodeId, ProtocolNodeId>,
    /// Each control's place in the `run` tree.
    spans: BTreeMap<ProtocolNodeId, Span>,
    /// Each binder slot's readers by tree position.
    reader_positions: Vec<ReaderPositions>,
    /// Each control's innermost enclosing `repeat` whose body holds it.
    loop_of: BTreeMap<ProtocolNodeId, ProtocolNodeId>,
    /// The replicated roles, in source order.
    pub(super) replicated: Vec<Replicated<'a>>,
    /// The replicated role (an index into `replicated`) that owns each
    /// event, `attempt`, `send` or `receive` node it owns.
    pub(super) acting: BTreeMap<ProtocolNodeId, usize>,
    /// The activation of an `activation on each` clause.
    pub(super) activation: Option<ProtocolActivation<'a>>,
    /// The binder slot of the activation binder.
    pub(super) activation_slot: Option<usize>,
    /// Whether anything reads the activation binder after the instance
    /// starts, so that the trigger record is part of the state key.
    pub(super) trigger_read: bool,
    /// The protocol's captures in source order.
    pub(super) captures: Vec<Capture<'a>>,
    /// The binder slot of each capture, index-aligned with `captures`.
    pub(super) capture_slots: Vec<usize>,
}

/// One protocol capture (FR-381): evaluated when its instance starts over
/// `[over, activation binder, earlier captures]`, then frozen (ADR-027
/// ST-13).
pub(super) struct Capture<'a> {
    pub(super) name: String,
    pub(super) initializer: CaptureInitializer<'a>,
}

pub(super) enum CaptureInitializer<'a> {
    Source(&'a CheckedBody),
    Package(crate::value::ProtocolSlot),
}

/// A control's place in the `run` tree: its preorder position, the last
/// position of its subtree, and the last position of its scope (its nearest
/// enclosing `branch`, else the whole tree).
struct Span {
    first: usize,
    last: usize,
    scope_first: usize,
    scope_last: usize,
    /// Whether its scope is the root thread's, which ends at `finish`.
    root_scope: bool,
}

/// One binder slot's readers: the preorder positions of the controls among
/// them, and whether the `finish` node reads it.
#[derive(Default)]
struct ReaderPositions {
    controls: BTreeSet<usize>,
    finish: bool,
}

fn unsupported(construct: Unsupported) -> ProtocolRefusal {
    ProtocolRefusal::Unsupported(construct)
}

/// The constructs this protocol system steps: `sequence`, `parallel` and its
/// branches, `choice`, `repeat`, `check`, `await`, `attempt`, `send`,
/// `receive`, `effect`, domain `event`, `commit`, `fence` and `finish`,
/// channels with a literal or bound capacity (FSpec FR-785), `compensate` templates with their
/// captures, replicated roles and `activation on each` (ADR-027 §9
/// sequencing steps 3 to 5). Which memory model each `parallel` runs under
/// is the subject's resolved model, read when the system is built.
fn refuse_unsupported(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    ctx: &EvalContext<'_>,
) -> Result<(), ProtocolRefusal> {
    // The pre-check (TS-5) has already refused an unbounded record type.
    refuse_unenumerable_records(
        model,
        ctx,
        protocol
            .slots()
            .scopes()
            .binders()
            .iter()
            .filter(|binder| binder.ranged())
            .map(|binder| binder.value_type()),
    )
}

#[implements("FR-1048-AC-2", "FR-1048-AC-5")]
fn refuse_unenumerable_records<'a>(
    model: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
    records: impl Iterator<Item = &'a ValueType>,
) -> Result<(), ProtocolRefusal> {
    for value_type in records {
        if !model
            .enumerates(value_type, ctx)
            .map_err(ProtocolRefusal::from)?
        {
            return Err(unsupported(Unsupported::UnenumerableRecord));
        }
    }
    Ok(())
}

/// A copy of `value_type` retained under `ctx`.
///
/// # Errors
///
/// Returns the stop of copying or retaining the type under `ctx`.
pub(super) fn retained_type(
    value_type: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<StorageBox<ValueType>, filament_exact::Stop> {
    let copy = value_type.checked_copy(ctx.bounds(), ctx.builder())?;
    StorageBox::admitted(copy, ctx.bounds(), ctx.builder())
}

/// Each `compensate` template of `protocol` (FR-427).
#[implements("FR-1048-AC-3")]
fn templates<'p>(
    protocol: &'p CheckedProtocol,
    replicated: &[(usize, Replicated<'p>)],
    ctx: &EvalContext<'_>,
) -> Result<Vec<Template<'p>>, ProtocolRefusal> {
    let obligations = &protocol.obligations();
    let captures = |indices: &[usize]| -> Result<Vec<(String, Expression<'_>)>, ProtocolRefusal> {
        indices
            .iter()
            .map(|index| {
                obligations
                    .captures()
                    .get(*index)
                    .map(|capture| {
                        (
                            capture.name().to_owned(),
                            Expression::Source(capture.initializer()),
                        )
                    })
                    .ok_or_else(|| ProtocolRefusal::fault("a-template-capture-is-a-capture"))
            })
            .collect()
    };
    let mut templates = Vec::with_capacity(obligations.compensations().len());
    for template in obligations.compensations() {
        let relation = &template.retry().relation();
        let name = format!("{}::{}", protocol.name(), template.name());
        templates.push(Template {
            identity: None,
            name,
            effect: template.effect(),
            declaring: template.operation().declaring().clone(),
            operation: template.operation().declaration().name().to_owned(),
            trigger: retained_type(template.trigger().value_type(), ctx)?,
            guard: Expression::Source(template.guard()),
            registration: captures(template.registration_captures())?,
            activation: captures(template.activation_captures())?,
            attempts: template.maximum_attempts(),
            attempt_type: retained_type(template.attempt_type(), ctx)?,
            keeps_attempt: relation.reads_local(0),
            retry: Expression::Source(relation),
            commit: match template.commit() {
                CheckedCommit::Never => None,
                CheckedCommit::Node(node) => Some(node),
            },
            recovery_type: retained_type(template.recover().binder().value_type(), ctx)?,
            reads_recovery: template.recover().predicate().reads_local(0),
            recover: Expression::Source(template.recover().predicate()),
            role: replicated
                .iter()
                .position(|(role, _)| *role == template.role()),
        });
    }
    Ok(templates)
}

/// Project admitted compensation facts and each stage's explicit binder frame.
#[implements("FR-1048-AC-3", "FR-1048-AC-5", "FR-940-AC-74")]
pub(super) fn package_templates<'a>(
    package: &super::PackageProtocolProgram<'a>,
    admitted: &filament_contract_model::CheckedPackageV2,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Template<'a>>, super::PackageProgramRefusal> {
    use super::package_program::member;
    use super::PackageProgramRefusal;
    use filament_contract_model::CheckedTerm;

    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let nodes = fsl_package_read::protocol_view::compensation_declarations(admitted, &package.form)
        .map_err(|_| {
            PackageProgramRefusal::MissingIdentity(package.form.protocol.clause().clone())
        })?;
    let protocol_captures = package
        .captures
        .iter()
        .map(|capture| capture.binder.clone())
        .collect::<Vec<_>>();
    let mut templates = Vec::with_capacity(nodes.len());
    for node in nodes {
        let id = &node.node_id;
        let absent = || PackageProgramRefusal::MissingIdentity(id.clone());
        let reference = |term: Option<&CheckedTerm>| match term {
            Some(CheckedTerm::Reference { target }) => Ok(target.clone()),
            _ => Err(absent()),
        };
        let field = |name| reference(member(&node.body, name));
        let nested = |name, field| {
            reference(member(&node.body, name).and_then(|group| member(group, field)))
        };
        let value_type = |binder: &filament_contract_model::CheckedNodeId| {
            let value_type = package
                .evaluator
                .package_protocol_parameter_type(binder, bounds, storage)
                .map_err(|failure| {
                    PackageProgramRefusal::parameter_type(admitted.name(), binder, failure)
                })?;
            Ok::<_, PackageProgramRefusal>(StorageBox::admitted(value_type, bounds, storage)?)
        };
        let name_of = |binder: &filament_contract_model::CheckedNodeId| {
            let term = admitted
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| &node.node_id == binder)
                .and_then(|node| member(&node.body, "name"))
                .ok_or_else(absent)?;
            match term
                .literal_read(bounds, storage)?
                .map(|literal| literal.value)
            {
                Some(filament_contract_model::CheckedLiteralValue::Text(name)) => {
                    Ok(name.to_owned())
                }
                _ => Err(absent()),
            }
        };
        let expression = |member, index, binders: Vec<filament_contract_model::CheckedNodeId>| {
            let slot = package
                .evaluator
                .package_protocol_slot(id, member, index, bounds, storage)?
                .ok_or_else(absent)?;
            // Resolve now so an unavailable expression never becomes a partial program.
            package.slot_binders(&slot, ctx)?;
            let binder_keys = binders
                .iter()
                .map(|binder| {
                    package
                        .evaluator
                        .package_node_key(binder, bounds, storage)?
                        .ok_or_else(|| PackageProgramRefusal::MissingIdentity(binder.clone()))
                })
                .collect::<Result<_, _>>()?;
            Ok::<_, PackageProgramRefusal>(Expression::Package {
                slot,
                binders,
                binder_keys,
            })
        };
        let captures = |name: &str| {
            let Some(CheckedTerm::Aggregate { members, .. }) = member(&node.body, name) else {
                return Err(absent());
            };
            members
                .iter()
                .map(|row| reference(member(row, "binder")))
                .collect::<Result<Vec<_>, _>>()
        };
        let registration_binders = captures("registration_captures")?;
        let activation_binders = captures("activation_captures")?;
        let forward = field("forward_binder")?;
        let trigger = nested("trigger", "binder")?;
        let earlier = nested("retry", "earlier")?;
        let later = nested("retry", "later")?;
        let recovery = nested("recovery", "binder")?;
        let control = |target: &filament_contract_model::CheckedNodeId| {
            package
                .form
                .controls
                .iter()
                .find(|control| &control.node.node_id == target)
                .map(|control| control.id)
                .ok_or_else(absent)
        };
        let effect = control(&field("forward")?)?;
        let commit = match member(&node.body, "commit") {
            Some(CheckedTerm::Aggregate { members, .. }) if members.is_empty() => None,
            Some(CheckedTerm::Aggregate { members, .. }) if members.len() == 1 => {
                Some(control(&reference(members.first())?)?)
            }
            _ => return Err(absent()),
        };
        let operation = field("operation")?;
        let (declaring, operation) = package
            .evaluator
            .package_protocol_operation(&operation, bounds, storage)?
            .ok_or_else(absent)?;
        let mut registration = Vec::new();
        for (index, binder) in registration_binders.iter().enumerate() {
            let mut frame = vec![forward.clone(), package.over.clone()];
            frame.extend(
                package
                    .activation
                    .iter()
                    .map(|activation| activation.binder.clone()),
            );
            frame.extend(protocol_captures.iter().cloned());
            frame.extend(registration_binders[..index].iter().cloned());
            registration.push((
                name_of(binder)?,
                expression("registration_captures", Some(index), frame)?,
            ));
        }
        let mut activation = Vec::new();
        for (index, binder) in activation_binders.iter().enumerate() {
            let mut frame = vec![trigger.clone(), package.over.clone()];
            frame.extend(protocol_captures.iter().cloned());
            frame.extend(registration_binders.iter().cloned());
            frame.extend(activation_binders[..index].iter().cloned());
            activation.push((
                name_of(binder)?,
                expression("activation_captures", Some(index), frame)?,
            ));
        }
        let mut guard_frame = vec![trigger.clone()];
        guard_frame.extend(protocol_captures.iter().cloned());
        guard_frame.extend(registration_binders.iter().cloned());
        guard_frame.push(package.over.clone());
        let mut retry_frame = vec![earlier.clone(), later];
        retry_frame.extend(protocol_captures.iter().cloned());
        retry_frame.extend(registration_binders.iter().cloned());
        retry_frame.extend(activation_binders.iter().cloned());
        retry_frame.push(package.over.clone());
        let mut recovery_frame = vec![recovery.clone()];
        recovery_frame.extend(protocol_captures.iter().cloned());
        recovery_frame.extend(registration_binders);
        recovery_frame.extend(activation_binders);
        recovery_frame.push(package.over.clone());
        let retry = expression("retry.relation", None, retry_frame)?;
        let recover = expression("recovery.predicate", None, recovery_frame)?;
        let reads = |expression: &Expression<'_>, binder| match expression {
            Expression::Package { slot, .. } => {
                let Some(key) = package
                    .evaluator
                    .package_node_key(binder, bounds, storage)?
                else {
                    return Ok(false);
                };
                match package.slot_binders(slot, ctx) {
                    Ok(reads) => Ok(reads.contains(&key)),
                    Err(refusal @ PackageProgramRefusal::Stopped(_))
                    | Err(refusal @ PackageProgramRefusal::Allocation { .. })
                    | Err(refusal @ PackageProgramRefusal::Fault(_))
                    | Err(refusal @ PackageProgramRefusal::CatalogFault(_)) => Err(refusal),
                    Err(_) => Ok(false),
                }
            }
            Expression::Source(_) => Ok(false),
        };
        let role = field("role")?;
        let name = node
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.qualified_name.last())
            .ok_or_else(absent)?;
        templates.push(Template {
            identity: Some(
                package
                    .evaluator
                    .package_node_key(id, bounds, storage)?
                    .ok_or_else(absent)?,
            ),
            name: format!("{}::{name}", package.name),
            effect,
            declaring,
            operation,
            trigger: value_type(&trigger)?,
            guard: expression("trigger.guard", None, guard_frame)?,
            registration,
            activation,
            attempts: fsl_package_read::protocol_view::attempts_maximum(admitted, id)
                .map_err(|_| absent())?,
            attempt_type: value_type(&earlier)?,
            keeps_attempt: reads(&retry, &earlier)?,
            retry,
            commit,
            recovery_type: value_type(&recovery)?,
            reads_recovery: reads(&recover, &recovery)?,
            recover,
            role: package
                .roles
                .iter()
                .filter(|role| role.replicated)
                .position(|candidate| candidate.node == role),
        });
    }
    Ok(templates)
}

/// The replicated roles of `protocol`, each with its index among the
/// protocol's roles (ADR-027 RR-1, RR-4).
#[implements("FR-1048-AC-5")]
fn replicated_roles(
    protocol: &CheckedProtocol,
) -> Result<Vec<(usize, Replicated<'_>)>, ProtocolRefusal> {
    protocol
        .slots()
        .replicated_roles()
        .iter()
        .map(|checked| {
            let role = protocol
                .roles()
                .get(checked.role())
                .ok_or_else(|| ProtocolRefusal::fault("a-replicated-role-is-a-role"))?;
            let object = role
                .context()
                .cloned()
                .ok_or_else(|| ProtocolRefusal::fault("a-replicated-role-has-an-object-type"))?;
            Ok((
                checked.role(),
                Replicated {
                    name: role.name().to_owned(),
                    object,
                    max: checked.max(),
                    lifetime: match &checked.lifetime() {
                        CheckedLifetime::Workflow => Lifetime::Workflow,
                        CheckedLifetime::Scope(_) => Lifetime::Scope,
                        CheckedLifetime::Until { predicate, .. } => {
                            Lifetime::Until(Expression::Source(predicate))
                        }
                    },
                    owns: protocol
                        .owners()
                        .iter()
                        .filter(|owner| owner.role() == checked.role())
                        .map(|owner| owner.node())
                        .collect(),
                },
            ))
        })
        .collect()
}

/// Resolve an admitted free parameter against the binders readable at its
/// execution site. Canonical parameter nodes may be shared by disjoint
/// scopes; ownership comes from control flow, rather than key order.
#[implements("FR-1048-AC-1", "FR-1048-AC-2", "FR-1048-AC-4", "FR-1048-AC-8")]
fn package_binder_scopes(
    package: &super::PackageProtocolProgram<'_>,
    controls: &BTreeMap<ProtocolNodeId, Control>,
    binder_of: &BTreeMap<ProtocolNodeId, usize>,
    joins: &BTreeMap<ProtocolNodeId, Join>,
    clause: &BTreeSet<usize>,
    finish: (ProtocolNodeId, usize),
) -> Result<BTreeMap<ProtocolNodeId, BTreeSet<usize>>, ProtocolRefusal> {
    let control = |node: &ProtocolNodeId| {
        controls
            .get(node)
            .ok_or_else(|| ProtocolRefusal::fault("a-package-binder-scope-has-a-control"))
    };
    let mut additions = BTreeMap::<ProtocolNodeId, BTreeSet<usize>>::new();
    let mut pending = vec![(package.root, false)];
    while let Some((node, leaving)) = pending.pop() {
        let held = control(&node)?;
        if !leaving {
            pending.push((node, true));
            pending.extend(held.children.iter().rev().map(|child| (*child, false)));
            continue;
        }
        let propagates = match held.step {
            ControlStep::Sequence | ControlStep::Branch | ControlStep::Case => true,
            ControlStep::Parallel => joins
                .get(&node)
                .is_some_and(|join| join.policy == CheckedJoinPolicy::All),
            _ => false,
        };
        let mut added = BTreeSet::new();
        if propagates {
            for child in &held.children {
                added.extend(
                    additions.get(child).ok_or_else(|| {
                        ProtocolRefusal::fault("a-child-binder-scope-is-projected")
                    })?,
                );
            }
        }
        added.extend(binder_of.get(&node).copied());
        additions.insert(node, added);
    }
    let mut scopes = BTreeMap::new();
    let mut pending = vec![(package.root, clause.clone())];
    while let Some((node, incoming)) = pending.pop() {
        let held = control(&node)?;
        let mut readable = incoming.clone();
        readable.extend(binder_of.get(&node).copied());
        if let Some(repeat) = package.loops.get(&node) {
            // Admission checks the visible facts and distinguishes a guard's
            // first decision from its back edge. Both checker premises may
            // retain facts produced by the body at the next decision.
            readable.extend(additions.get(&repeat.body).into_iter().flatten().copied());
        }
        scopes.insert(node, readable);
        match held.step {
            ControlStep::Sequence => {
                let mut incoming = incoming;
                for child in &held.children {
                    pending.push((*child, incoming.clone()));
                    incoming.extend(additions.get(child).into_iter().flatten().copied());
                }
            }
            ControlStep::Await => {
                let awaited = package.awaits.get(&node).ok_or_else(|| {
                    ProtocolRefusal::fault("an-await-binder-scope-has-continuations")
                })?;
                let mut success = incoming.clone();
                success.extend(additions.get(&awaited.event).into_iter().flatten().copied());
                pending.push((awaited.event, incoming.clone()));
                pending.push((awaited.then, success));
                pending.push((awaited.timeout, incoming));
            }
            _ => pending.extend(held.children.iter().map(|child| (*child, incoming.clone()))),
        }
    }
    let mut terminal = clause.clone();
    terminal.extend(additions.get(&package.root).into_iter().flatten().copied());
    terminal.insert(finish.1);
    scopes.insert(finish.0, terminal);
    Ok(scopes)
}

impl<'a> Program<'a> {
    /// The structure of `protocol`, or the refusal of a construct this
    /// system does not step.
    #[implements("FR-1048-AC-3", "FR-1048-AC-5")]
    #[implements("FR-226-AC-9")]
    pub(super) fn new(
        model: &ModelSystem<'_>,
        protocol: &'a CheckedProtocol,
        capacities: &Capacities,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ProtocolRefusal> {
        refuse_unsupported(model, protocol, ctx)?;
        let tree = protocol.controls().controls();
        let root = tree
            .first()
            .map(|control| control.node())
            .ok_or_else(|| ProtocolRefusal::fault("a-protocol-has-a-run-control"))?;
        let mut controls: BTreeMap<ProtocolNodeId, Control> = BTreeMap::new();
        for control in tree {
            controls.insert(
                control.node(),
                Control {
                    step: control.step(),
                    name: control.name().to_owned(),
                    text: control.path().join("/"),
                    parent: None,
                    children: control.children().to_vec(),
                },
            );
        }
        for control in tree {
            for child in control.children() {
                if let Some(entry) = controls.get_mut(child) {
                    entry.parent = Some(control.node());
                }
            }
        }

        let (slots, binder_of, readers) = protocol_slots(protocol)?;
        let package_binders = vec![None; slots.len()];
        // Slot 0 is the `over` input. Any other binder with no node (the
        // activation binder, a capture) has no value this system binds, so a
        // slot that reads one is refused before any state is built.
        let activation = match &protocol.obligations().activation() {
            CheckedActivation::Origin => None,
            CheckedActivation::OnEach {
                record_type, guard, ..
            } => Some(ProtocolActivation {
                record_type: record_type.checked_copy(ctx.bounds(), ctx.builder())?,
                guard: guard.as_ref().map(ActivationGuard::Source),
            }),
        };
        // The activation binder has no node: its value is the trigger record
        // of the instance that reads it.
        let activation_slot = match &protocol.obligations().activation() {
            CheckedActivation::Origin => None,
            CheckedActivation::OnEach { binder, .. } => Some(
                protocol
                    .slots()
                    .scopes()
                    .binders()
                    .iter()
                    .position(|candidate| candidate.node().is_none() && candidate.name() == *binder)
                    .ok_or_else(|| ProtocolRefusal::fault("an-activation-binder-has-a-slot"))?,
            ),
        };
        let captures: Vec<Capture<'_>> = protocol
            .obligations()
            .captures()
            .iter()
            .filter(|capture| capture.owner() == CaptureOwner::Protocol)
            .map(|capture| Capture {
                name: capture.name().to_owned(),
                initializer: CaptureInitializer::Source(capture.initializer()),
            })
            .collect();
        let capture_slots = captures
            .iter()
            .map(|capture| {
                protocol
                    .slots()
                    .scopes()
                    .binders()
                    .iter()
                    .position(|candidate| {
                        candidate.node().is_none() && candidate.name() == capture.name
                    })
                    .ok_or_else(|| ProtocolRefusal::fault("a-protocol-capture-has-a-slot"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let body_of = |node: ProtocolNodeId| {
            protocol
                .slots()
                .bodies()
                .iter()
                .find(|body| body.node() == node)
                .map(|body| body.body())
        };

        let mut attempts = BTreeMap::new();
        for attempt in protocol.attempts() {
            let node = ProtocolNodeId::new(attempt.declaration());
            let binder = binder_of.get(&node).copied();
            let binds = binder.filter(|slot| {
                protocol
                    .slots()
                    .scopes()
                    .binders()
                    .get(*slot)
                    .is_some_and(|binder| {
                        attempt.operation().declaration().result() == Some(binder.value_type())
                    })
            });
            attempts.insert(
                node,
                Attempt {
                    declaring: attempt.operation().declaring().clone(),
                    operation: attempt.operation().declaration().name().to_owned(),
                    receiver: attempt.receiver().clone(),
                    contracts: std::sync::Arc::new(attempt.contracts().iter().cloned().collect()),
                    constraint: body_of(node),
                    binds,
                },
            );
        }

        let mut recommendations = BTreeMap::new();
        for recommendation in protocol.recommendations() {
            let node = ProtocolNodeId::new(recommendation.declaration());
            recommendations.insert(
                node,
                Recommendation {
                    role: recommendation.role().to_owned(),
                    declaring: recommendation.operation().declaring().clone(),
                    operation: recommendation.operation().declaration().name().to_owned(),
                    receiver: recommendation.receiver().clone(),
                    contracts: std::sync::Arc::new(
                        recommendation.contracts().iter().cloned().collect(),
                    ),
                    constraint: body_of(node),
                },
            );
        }

        let mut joins = BTreeMap::new();
        for parallel in protocol.parallels() {
            let control = controls
                .get(&parallel.node())
                .ok_or_else(|| ProtocolRefusal::fault("a-parallel-is-a-control"))?;
            let mut branches = Vec::with_capacity(control.children.len());
            for branch in &control.children {
                let label = controls
                    .get(branch)
                    .ok_or_else(|| ProtocolRefusal::fault("a-branch-is-a-control"))?;
                let [body] = label.children[..] else {
                    return Err(ProtocolRefusal::fault("a-branch-has-one-body"));
                };
                branches.push((label.name.clone(), body));
            }
            joins.insert(
                parallel.node(),
                Join {
                    policy: parallel.policy().clone(),
                    joined: parallel.joined().to_vec(),
                    outstanding: parallel.outstanding(),
                    branches,
                },
            );
        }

        let edge_to = |kind: EdgeKind, from: ProtocolNodeId, port: Port| {
            protocol
                .edges()
                .iter()
                .find(|edge| {
                    edge.kind() == kind && edge.from().node() == from && edge.from().port() == port
                })
                .map(|edge| edge.to().node())
        };
        let child_of = |node: &ProtocolNodeId| controls.get(node).map(|c| c.children.clone());

        let mut loops = BTreeMap::new();
        for repeat in protocol.slots().repeats() {
            let children = child_of(&repeat.node())
                .ok_or_else(|| ProtocolRefusal::fault("a-repeat-is-a-control"))?;
            // The body is the child the back edge returns to.
            let body = children
                .iter()
                .copied()
                .find(|child| {
                    protocol.edges().iter().any(|edge| {
                        edge.kind() == EdgeKind::RepeatBack
                            && edge.from().node() == *child
                            && edge.to().node() == *child
                    })
                })
                .ok_or_else(|| ProtocolRefusal::fault("a-repeat-has-a-body"))?;
            let exhausted = children.iter().copied().find(|child| *child != body);
            loops.insert(
                repeat.node(),
                Loop {
                    body,
                    exhausted,
                    max: repeat.maximum(),
                    post_test: repeat.post_test(),
                    guard: LoopGuard::Source(repeat.guard()),
                    proof: repeat.loop_proof().map(LoopProof::Source),
                },
            );
        }

        let mut choices = BTreeMap::new();
        for choice in protocol.slots().choices() {
            let children = child_of(&choice.node())
                .ok_or_else(|| ProtocolRefusal::fault("a-choice-is-a-control"))?;
            let mut cases = Vec::with_capacity(choice.cases().len());
            for case in choice.cases() {
                let node = children
                    .iter()
                    .copied()
                    .find(|child| controls.get(child).is_some_and(|c| c.name == case.name()))
                    .ok_or_else(|| ProtocolRefusal::fault("a-case-is-a-child-of-its-choice"))?;
                cases.push((node, ChoiceGuard::Source(case.guard())));
            }
            choices.insert(choice.node(), cases);
        }

        let mut awaits = BTreeMap::new();
        for awaited in protocol.awaits() {
            let event = edge_to(EdgeKind::AwaitSuccess, awaited.node(), Port::Enter)
                .ok_or_else(|| ProtocolRefusal::fault("an-await-has-an-event"))?;
            let then = edge_to(EdgeKind::AwaitSuccess, event, Port::Exit)
                .ok_or_else(|| ProtocolRefusal::fault("an-await-has-a-then"))?;
            let timeout = edge_to(EdgeKind::AwaitTimeout, awaited.node(), Port::Enter)
                .ok_or_else(|| ProtocolRefusal::fault("an-await-has-a-timeout"))?;
            awaits.insert(
                awaited.node(),
                Await {
                    event,
                    then,
                    timeout,
                },
            );
        }

        let record = |node: ProtocolNodeId| -> Result<Record<'a>, ProtocolRefusal> {
            let slot = binder_of
                .get(&node)
                .copied()
                .ok_or_else(|| ProtocolRefusal::fault("an-event-node-has-a-binder"))?;
            let record_type = protocol
                .slots()
                .scopes()
                .binders()
                .get(slot)
                .map(|binder| {
                    binder
                        .value_type()
                        .checked_copy(ctx.bounds(), ctx.builder())
                })
                .transpose()?
                .ok_or_else(|| ProtocolRefusal::fault("an-event-binder-has-a-type"))?;
            Ok(Record {
                constraint: body_of(node),
                slot,
                record_type,
            })
        };
        let mut checks = BTreeMap::new();
        let mut events = BTreeMap::new();
        for (node, control) in &controls {
            match control.step {
                ControlStep::Check => {
                    let condition = body_of(*node)
                        .ok_or_else(|| ProtocolRefusal::fault("a-check-has-a-condition"))?;
                    checks.insert(*node, condition);
                }
                ControlStep::Event => {
                    events.insert(*node, record(*node)?);
                }
                _ => {}
            }
        }
        let mut related = BTreeMap::<ProtocolNodeId, Vec<Related<'a>>>::new();
        for clause in protocol.slots().related() {
            let relationship = protocol
                .relationships()
                .get(clause.relationship())
                .ok_or_else(|| ProtocolRefusal::fault("a-related-clause-has-a-relationship"))?;
            related.entry(clause.node()).or_default().push(Related {
                relationship: relationship.key().clone(),
                alias: relationship.name(),
                ends: RelatedEnds::Source([&clause.ends()[0], &clause.ends()[1]]),
            });
        }

        let mut channels = Vec::with_capacity(protocol.channels().len());
        for channel in protocol.channels() {
            let capacity_value = channel.capacity().clone();
            let capacity = capacities
                .resolve(&capacity_value)
                .map_err(ProtocolRefusal::Capacity)?;
            let overflow = channel.overflow();
            let delivery = channel.delivery();
            channels.push(Channel {
                name: format!("{}::{}", protocol.name(), channel.name()),
                // A capacity past the address space admits every queue a run
                // can hold.
                capacity: usize::try_from(capacity).unwrap_or(usize::MAX),
                overflow,
                delivery,
                send_ordered: matches!(channel.ordering(), CheckedOrdering::Unordered)
                    && matches!(
                        overflow,
                        ChannelOverflow::Loss(LossSelector::Head | LossSelector::Tail)
                    ),
                key: match channel.ordering() {
                    CheckedOrdering::Unordered => None,
                    CheckedOrdering::Fifo(fifo) => Some(ChannelKey::Source(fifo.key())),
                },
            });
        }
        let mut messages = BTreeMap::new();
        for via in protocol.vias() {
            let channel = protocol
                .channels()
                .iter()
                .position(|channel| channel.name() == via.channel())
                .ok_or_else(|| ProtocolRefusal::fault("a-message-names-a-channel"))?;
            let from = protocol
                .edges()
                .iter()
                .find(|edge| edge.kind() == EdgeKind::Message && edge.to().node() == via.node())
                .map(|edge| edge.from().node());
            messages.insert(
                via.node(),
                Message {
                    record: record(via.node())?,
                    channel,
                    from,
                },
            );
        }

        let (finish_node, finish_name) = protocol
            .finish()
            .ok_or_else(|| ProtocolRefusal::fault("a-protocol-has-a-finish"))?;
        let finish_slot = binder_of
            .get(&finish_node)
            .copied()
            .ok_or_else(|| ProtocolRefusal::fault("a-finish-has-a-binder"))?;
        let finish_type = protocol
            .slots()
            .scopes()
            .binders()
            .get(finish_slot)
            .map(|binder| {
                binder
                    .value_type()
                    .checked_copy(ctx.bounds(), ctx.builder())
            })
            .transpose()?
            .ok_or_else(|| ProtocolRefusal::fault("a-finish-binder-has-a-type"))?;
        let finish = Finish {
            node: finish_node,
            text: finish_name.to_owned(),
            constraint: body_of(finish_node),
            binder: (finish_slot, finish_type),
        };

        let replicated = replicated_roles(protocol)?;
        let templates = templates(protocol, &replicated, ctx)?;
        let acting = protocol
            .owners()
            .iter()
            .filter_map(|owner| {
                let index = replicated
                    .iter()
                    .position(|(role, _)| *role == owner.role())?;
                let steps = controls.get(&owner.node()).is_some_and(|control| {
                    matches!(
                        control.step,
                        ControlStep::Attempt
                            | ControlStep::Send
                            | ControlStep::Receive
                            | ControlStep::Event
                    )
                });
                steps.then_some((owner.node(), index))
            })
            .collect();
        // Of a template's stages only a registration capture reads the
        // activation binder (FR-381's stage table), at frame position 2 after
        // the forward binder and `over`.
        let trigger_read = activation_slot.is_some_and(|slot| {
            templates.iter().any(|template| {
                template
                    .registration
                    .iter()
                    .any(|(_, initializer)| matches!(initializer, Expression::Source(body) if body.reads_local(2)))
            })
                || readers.get(slot).is_some_and(|readers| !readers.is_empty())
                || replicated.iter().any(|(_, role)| {
                    matches!(&role.lifetime, Lifetime::Until(Expression::Source(until)) if until.reads_local(slot))
                })
        });
        let mut program = Self {
            root,
            controls,
            attempts,
            recommendations,
            joins,
            loops,
            choices,
            awaits,
            checks,
            fences: protocol
                .memory()
                .fences()
                .iter()
                .map(|fence| (fence.node(), fence.ordering()))
                .collect(),
            events,
            related,
            messages,
            message_nodes: BTreeMap::new(),
            channels,
            finish,
            slots,
            package_binders,
            package_binder_keys: Vec::new(),
            readers,
            binder_of,
            binder_types: protocol
                .slots()
                .scopes()
                .binders()
                .iter()
                .map(|binder| {
                    binder
                        .value_type()
                        .checked_copy(ctx.bounds(), ctx.builder())
                })
                .collect::<Result<_, _>>()?,
            terminal: match &protocol.terminal() {
                CheckedTerminalMember::None => Terminal::None,
                CheckedTerminalMember::Any => Terminal::Any,
                CheckedTerminalMember::When { predicate, .. } => Terminal::SourceWhen(predicate),
            },
            templates,
            effects: protocol
                .edges()
                .iter()
                .filter(|edge| edge.kind() == EdgeKind::Effect)
                .map(|edge| (edge.to().node(), edge.from().node()))
                .collect(),
            spans: BTreeMap::new(),
            reader_positions: Vec::new(),
            loop_of: BTreeMap::new(),
            replicated: replicated.into_iter().map(|(_, role)| role).collect(),
            acting,
            activation,
            activation_slot,
            trigger_read,
            captures,
            capture_slots,
        };
        program.index_message_nodes()?;
        program.spans = program.spans()?;
        program.loop_of = program.enclosing_loops()?;
        // An effect keeps its attempt's binder as a reader does: its ST-2
        // enabledness reads it.
        let mut keepers = program.readers.clone();
        for (effect, attempt) in &program.effects {
            if let Some(slot) = program.binder_of.get(attempt) {
                if let Some(readers) = keepers.get_mut(*slot) {
                    readers.insert(*effect);
                }
            }
        }
        program.reader_positions = keepers
            .iter()
            .map(|readers| ReaderPositions {
                controls: readers
                    .iter()
                    .filter_map(|node| program.spans.get(node).map(|span| span.first))
                    .collect(),
                finish: readers.contains(&program.finish.node),
            })
            .collect();
        Ok(program)
    }

    /// Build the sequence/parallel/attempt/recommend/check/send/receive/repeat/await program from the admitted
    /// package form. Package execution keeps expression slots out of the
    /// source `CheckedBody` fields; callers evaluate them through the package
    /// evaluator.
    #[implements(
        "FR-1048-AC-1",
        "FR-1048-AC-2",
        "FR-1048-AC-3",
        "FR-1048-AC-4",
        "FR-1048-AC-5",
        "FR-1048-AC-6",
        "FR-1048-AC-7",
        "FR-1048-AC-8",
        "FR-208-AC-1",
        "FR-208-AC-3",
        "FR-208-AC-6",
        "FR-940-AC-6"
    )]
    #[implements("FR-226-AC-7", "FR-226-AC-9", "FR-940-AC-6")]
    pub(super) fn new_package(
        model: &ModelSystem<'_>,
        package: &super::PackageProtocolProgram<'a>,
        capacities: &super::Capacities,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ProtocolRefusal> {
        use fsl_package_read::protocol_view::ControlOperation;
        refuse_unenumerable_records(
            model,
            ctx,
            package
                .controls
                .values()
                .filter(|control| {
                    matches!(
                        control.operation,
                        ControlOperation::Effect
                            | ControlOperation::Event
                            | ControlOperation::Commit
                            | ControlOperation::Send
                            | ControlOperation::Receive
                    )
                })
                .filter_map(|control| control.binder_type.as_deref())
                .chain(
                    package
                        .activation
                        .iter()
                        .map(|activation| &activation.value_type),
                )
                .chain(std::iter::once(&package.finish_binder_type)),
        )?;
        // A control's text includes each structural branch or case label,
        // which the package's declaration path omits.
        let texts = package_control_texts(package);
        let mut controls = BTreeMap::new();
        for control in package.controls.values() {
            let step = match control.operation {
                fsl_package_read::protocol_view::ControlOperation::Sequence => {
                    ControlStep::Sequence
                }
                fsl_package_read::protocol_view::ControlOperation::Parallel => {
                    ControlStep::Parallel
                }
                fsl_package_read::protocol_view::ControlOperation::Choice => ControlStep::Choice,
                fsl_package_read::protocol_view::ControlOperation::Attempt => ControlStep::Attempt,
                fsl_package_read::protocol_view::ControlOperation::Recommend
                | fsl_package_read::protocol_view::ControlOperation::Effect
                | fsl_package_read::protocol_view::ControlOperation::Event
                | fsl_package_read::protocol_view::ControlOperation::Commit => ControlStep::Event,
                fsl_package_read::protocol_view::ControlOperation::Fence => ControlStep::Fence,
                fsl_package_read::protocol_view::ControlOperation::Check => ControlStep::Check,
                fsl_package_read::protocol_view::ControlOperation::Send => ControlStep::Send,
                fsl_package_read::protocol_view::ControlOperation::Receive => ControlStep::Receive,
                fsl_package_read::protocol_view::ControlOperation::Repeat => ControlStep::Repeat,
                fsl_package_read::protocol_view::ControlOperation::Await => ControlStep::Await,
                operation => {
                    return Err(ProtocolRefusal::Unsupported(
                        super::Unsupported::PackageControl(operation),
                    ));
                }
            };
            controls.insert(
                control.id,
                Control {
                    step,
                    name: control.name.clone(),
                    text: texts[&control.id].clone(),
                    parent: control.parent,
                    children: control.children.clone(),
                },
            );
        }

        // Admitted branch and case entries name their bodies. The execution
        // tree retains a structural label control between each holder and
        // body, so settling and parent walks follow the same native topology.
        let mut next_synthetic_id = controls
            .keys()
            .map(|node| node.index())
            .max()
            .unwrap_or(0)
            .saturating_add(1);
        let mut choices = BTreeMap::new();
        for parallel in package.controls.values().filter(|control| {
            matches!(
                control.operation,
                fsl_package_read::protocol_view::ControlOperation::Parallel
                    | fsl_package_read::protocol_view::ControlOperation::Choice
            )
        }) {
            let is_choice =
                parallel.operation == fsl_package_read::protocol_view::ControlOperation::Choice;
            let mut branch_ids = Vec::with_capacity(parallel.branches.len());
            for (label, body) in &parallel.branches {
                let branch = ProtocolNodeId::new(next_synthetic_id);
                next_synthetic_id = next_synthetic_id.saturating_add(1);
                let body_control = controls
                    .get_mut(body)
                    .ok_or_else(|| ProtocolRefusal::fault("a-package-branch-has-a-body"))?;
                body_control.parent = Some(branch);
                controls.insert(
                    branch,
                    Control {
                        step: if is_choice {
                            ControlStep::Case
                        } else {
                            ControlStep::Branch
                        },
                        name: label.clone(),
                        text: format!("{}/{}", texts[&parallel.id], label),
                        parent: Some(parallel.id),
                        children: vec![*body],
                    },
                );
                branch_ids.push(branch);
                if is_choice {
                    let guard = package
                        .choices
                        .get(&parallel.id)
                        .and_then(|cases| cases.iter().find(|(case, _)| case == body))
                        .map(|(_, slot)| slot.clone())
                        .ok_or_else(|| ProtocolRefusal::fault("a-package-case-has-a-guard"))?;
                    choices
                        .entry(parallel.id)
                        .or_insert_with(Vec::new)
                        .push((branch, ChoiceGuard::Package(guard)));
                }
            }
            let parallel_control = controls
                .get_mut(&parallel.id)
                .ok_or_else(|| ProtocolRefusal::fault("a-package-parallel-is-a-control"))?;
            parallel_control.children = branch_ids;
        }

        let mut attempts = BTreeMap::new();
        let mut recommendations = BTreeMap::new();
        for control in package.controls.values().filter(|control| {
            control.operation == fsl_package_read::protocol_view::ControlOperation::Recommend
        }) {
            let operation = package
                .operation_ref(control.id)
                .map_err(|_| ProtocolRefusal::fault("a-package-recommendation-resolves"))?;
            let role = package
                .roles
                .iter()
                .find(|role| Some(&role.node) == control.role.as_ref())
                .ok_or_else(|| ProtocolRefusal::fault("a-package-recommendation-has-a-role"))?;
            recommendations.insert(
                control.id,
                Recommendation {
                    role: role.name.clone(),
                    declaring: operation.declaring,
                    operation: operation.name.to_owned(),
                    receiver: operation.receiver,
                    contracts: std::sync::Arc::new(control.contract_keys.iter().cloned().collect()),
                    constraint: None,
                },
            );
        }
        let mut slots = vec![None];
        let mut package_binders = vec![Some(package.over.clone())];
        let copy = |value_type: &ValueType| value_type.checked_copy(ctx.bounds(), ctx.builder());
        let mut binder_types = vec![copy(&package.over_type)?];
        let activation_slot = match package.activation.as_ref() {
            Some(activation) => {
                let slot = slots.len();
                slots.push(None);
                package_binders.push(Some(activation.binder.clone()));
                binder_types.push(copy(&activation.value_type)?);
                Some(slot)
            }
            None => None,
        };
        let activation = package
            .activation
            .as_ref()
            .map(|activation| {
                Ok::<_, filament_exact::Stop>(ProtocolActivation {
                    record_type: copy(&activation.value_type)?,
                    guard: activation.guard.clone().map(ActivationGuard::Package),
                })
            })
            .transpose()?;
        let mut capture_slots = Vec::new();
        let captures = package
            .captures
            .iter()
            .map(|capture| {
                capture_slots.push(slots.len());
                slots.push(None);
                package_binders.push(Some(capture.binder.clone()));
                binder_types.push(copy(&capture.value_type)?);
                Ok(Capture {
                    name: capture.name.clone(),
                    initializer: CaptureInitializer::Package(capture.initializer.clone()),
                })
            })
            .collect::<Result<_, filament_exact::Stop>>()?;
        let mut binder_of = BTreeMap::new();
        let mut events = BTreeMap::new();
        let mut effects = BTreeMap::new();
        for control in package.controls.values().filter(|control| {
            matches!(
                control.operation,
                fsl_package_read::protocol_view::ControlOperation::Attempt
                    | fsl_package_read::protocol_view::ControlOperation::Send
                    | fsl_package_read::protocol_view::ControlOperation::Receive
                    | fsl_package_read::protocol_view::ControlOperation::Effect
                    | fsl_package_read::protocol_view::ControlOperation::Event
                    | fsl_package_read::protocol_view::ControlOperation::Commit
            )
        }) {
            let binds = if let (Some(binder), Some(binder_type)) =
                (&control.binder, &control.binder_type)
            {
                let slot = slots.len();
                slots.push(Some(control.id));
                package_binders.push(Some(binder.clone()));
                binder_types.push(copy(binder_type)?);
                binder_of.insert(control.id, slot);
                Some(slot)
            } else {
                None
            };
            if control.operation == fsl_package_read::protocol_view::ControlOperation::Attempt {
                let operation = package
                    .operation_ref(control.id)
                    .map_err(|_| ProtocolRefusal::fault("a-package-attempt-resolves"))?;
                let binds = binds.filter(|slot| {
                    model
                        .input()
                        .operations
                        .declared_by(operation.declaring.clone())
                        .iter()
                        .find(|declaration| declaration.name() == operation.name)
                        .is_some_and(|declaration| declaration.result() == binder_types.get(*slot))
                });
                attempts.insert(
                    control.id,
                    Attempt {
                        declaring: operation.declaring,
                        operation: operation.name.to_owned(),
                        receiver: operation.receiver,
                        contracts: std::sync::Arc::new(
                            control.contract_keys.iter().cloned().collect(),
                        ),
                        constraint: None,
                        binds,
                    },
                );
            }
            if matches!(
                control.operation,
                fsl_package_read::protocol_view::ControlOperation::Effect
                    | fsl_package_read::protocol_view::ControlOperation::Event
                    | fsl_package_read::protocol_view::ControlOperation::Commit
            ) {
                events.insert(
                    control.id,
                    Record {
                        constraint: None,
                        slot: binds.ok_or_else(|| {
                            ProtocolRefusal::fault("a-package-event-has-a-binder")
                        })?,
                        record_type: control
                            .binder_type
                            .as_deref()
                            .map(copy)
                            .transpose()?
                            .ok_or_else(|| {
                                ProtocolRefusal::fault("a-package-event-has-a-record-type")
                            })?,
                    },
                );
                if control.operation == fsl_package_read::protocol_view::ControlOperation::Effect {
                    effects.insert(
                        control.id,
                        control.from.ok_or_else(|| {
                            ProtocolRefusal::fault("a-package-effect-has-an-attempt")
                        })?,
                    );
                }
            }
        }

        let channels = package
            .channels
            .iter()
            .map(|channel| {
                Ok(Channel {
                    name: channel.name.clone(),
                    capacity: usize::try_from(
                        capacities
                            .resolve(&channel.capacity)
                            .map_err(ProtocolRefusal::Capacity)?,
                    )
                    .unwrap_or(usize::MAX),
                    overflow: channel.overflow,
                    delivery: channel.delivery,
                    send_ordered: channel.key.is_none()
                        && matches!(
                            channel.overflow,
                            ChannelOverflow::Loss(LossSelector::Head | LossSelector::Tail)
                        ),
                    key: channel.key.as_ref().map(|key| ChannelKey::Package {
                        binder: key.binder.clone(),
                        slot: key.slot.clone(),
                    }),
                })
            })
            .collect::<Result<Vec<_>, ProtocolRefusal>>()?;
        let mut messages = BTreeMap::new();
        for control in package.controls.values().filter(|control| {
            matches!(
                control.operation,
                fsl_package_read::protocol_view::ControlOperation::Send
                    | fsl_package_read::protocol_view::ControlOperation::Receive
            )
        }) {
            let channel = package
                .channels
                .iter()
                .position(|channel| Some(&channel.node) == control.channel.as_ref())
                .ok_or_else(|| ProtocolRefusal::fault("a-package-send-names-a-channel"))?;
            let slot = binder_of
                .get(&control.id)
                .copied()
                .ok_or_else(|| ProtocolRefusal::fault("a-package-send-has-a-binder"))?;
            let record_type = control
                .binder_type
                .as_deref()
                .map(copy)
                .transpose()?
                .ok_or_else(|| ProtocolRefusal::fault("a-package-send-has-a-payload-type"))?;
            messages.insert(
                control.id,
                Message {
                    record: Record {
                        constraint: None,
                        slot,
                        record_type,
                    },
                    channel,
                    from: control.from,
                },
            );
        }

        let mut joins = BTreeMap::new();
        for control in package.controls.values().filter(|control| {
            control.operation == fsl_package_read::protocol_view::ControlOperation::Parallel
        }) {
            let join = control
                .join
                .as_ref()
                .ok_or_else(|| ProtocolRefusal::fault("a-package-parallel-has-its-join"))?;
            joins.insert(
                control.id,
                Join {
                    policy: join.policy.clone(),
                    joined: join.joined.clone(),
                    outstanding: join.outstanding,
                    branches: control.branches.clone(),
                },
            );
        }

        let finish_node = ProtocolNodeId::new(next_synthetic_id);
        let finish_slot = slots.len();
        slots.push(Some(finish_node));
        package_binders.push(Some(package.finish_binder.clone()));
        binder_types.push(copy(&package.finish_binder_type)?);
        let finish_name = package
            .form
            .finish
            .node
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.qualified_name.get(2))
            .ok_or_else(|| ProtocolRefusal::fault("a-package-finish-is-named"))?;
        let finish = Finish {
            node: finish_node,
            text: finish_name.to_string(),
            constraint: None,
            binder: (finish_slot, copy(&package.finish_binder_type)?),
        };
        let mut readers = vec![BTreeSet::new(); slots.len()];
        let mut clause_binders = BTreeSet::from([0]);
        clause_binders.extend(activation_slot);
        clause_binders.extend(capture_slots.iter().copied());
        let readable = package_binder_scopes(
            package,
            &controls,
            &binder_of,
            &joins,
            &clause_binders,
            (finish_node, finish_slot),
        )?;
        let binder_keys = package_binders
            .iter()
            .map(|binder| match binder {
                Some(binder) => {
                    model
                        .evaluator()
                        .package_node_key(binder, ctx.bounds(), ctx.builder())
                }
                None => Ok(None),
            })
            .collect::<Result<Vec<_>, _>>()?;
        for (node, slot) in package
            .controls
            .values()
            .filter_map(|control| control.constraint.as_ref().map(|slot| (control.id, slot)))
            .chain(
                package
                    .choices
                    .iter()
                    .flat_map(|(choice, cases)| cases.iter().map(move |(_, slot)| (*choice, slot))),
            )
            .chain(package.finish.as_ref().map(|slot| (finish_node, slot)))
            .chain(package.related.iter().flat_map(|(node, clauses)| {
                clauses
                    .iter()
                    .flat_map(move |clause| clause.ends.iter().map(move |slot| (*node, slot)))
            }))
        {
            for binder in package
                .slot_binders(slot, ctx)
                .map_err(super::PackageProgramRefusal::into_protocol)?
            {
                let mut found = false;
                for (position, key) in binder_keys.iter().enumerate() {
                    if key.as_ref() == Some(&binder)
                        && readable
                            .get(&node)
                            .is_some_and(|scope| scope.contains(&position))
                    {
                        readers[position].insert(node);
                        found = true;
                    }
                }
                if !found {
                    return Err(ProtocolRefusal::fault(
                        "a-package-slot-reads-a-declared-binder",
                    ));
                }
            }
        }
        for (node, repeat) in &package.loops {
            if let Some(LoopProof::Package(proof)) = &repeat.proof {
                for source in proof
                    .invariant
                    .sources()
                    .iter()
                    .chain(proof.variant.sources())
                {
                    let mut found = false;
                    for (position, key) in binder_keys.iter().enumerate() {
                        if key.as_ref() == Some(source.binder())
                            && readable
                                .get(node)
                                .is_some_and(|scope| scope.contains(&position))
                        {
                            readers[position].insert(*node);
                            found = true;
                        }
                    }
                    if !found {
                        return Err(ProtocolRefusal::fault(
                            "a-package-proof-reads-an-admitted-binder",
                        ));
                    }
                }
            }
        }
        let mut events = BTreeMap::new();
        let mut effects = BTreeMap::new();
        let mut fences = BTreeMap::new();
        for control in package.controls.values() {
            use fsl_package_read::protocol_view::{ControlBody, ControlOperation};
            if matches!(
                control.operation,
                ControlOperation::Effect | ControlOperation::Event | ControlOperation::Commit
            ) {
                let slot = *binder_of
                    .get(&control.id)
                    .ok_or_else(|| ProtocolRefusal::fault("a-package-event-has-a-binder"))?;
                let record_type = binder_types
                    .get(slot)
                    .map(|value_type| value_type.checked_copy(ctx.bounds(), ctx.builder()))
                    .transpose()?
                    .ok_or_else(|| ProtocolRefusal::fault("a-package-event-has-a-record-type"))?;
                events.insert(
                    control.id,
                    Record {
                        constraint: None,
                        slot,
                        record_type,
                    },
                );
            }
            if control.operation == ControlOperation::Fence {
                fences.insert(
                    control.id,
                    control
                        .ordering
                        .ok_or_else(|| ProtocolRefusal::fault("a-package-fence-has-an-ordering"))?,
                );
            }
            if let Some(admitted) = package
                .form
                .controls
                .iter()
                .find(|admitted| admitted.id == control.id)
            {
                if let ControlBody::Effect { attempt, .. } = &admitted.body {
                    let attempt = package
                        .form
                        .controls
                        .iter()
                        .find(|candidate| &candidate.node.node_id == *attempt)
                        .ok_or_else(|| ProtocolRefusal::fault("a-package-effect-has-an-attempt"))?;
                    effects.insert(control.id, attempt.id);
                    if let Some(slot) = binder_of.get(&attempt.id) {
                        readers[*slot].insert(control.id);
                    }
                }
            }
        }
        let trigger_read = activation_slot.is_some_and(|slot| !readers[slot].is_empty());
        let mut program = Self {
            root: package.root,
            controls,
            attempts,
            recommendations,
            related: package
                .related
                .iter()
                .map(|(node, clauses)| {
                    (
                        *node,
                        clauses
                            .iter()
                            .map(|clause| Related {
                                relationship: clause.relationship.clone(),
                                alias: &clause.authored.alias,
                                ends: RelatedEnds::Package(clause.ends.clone()),
                            })
                            .collect(),
                    )
                })
                .collect(),
            joins,
            loops: package
                .loops
                .iter()
                .map(|(node, repeat)| {
                    (
                        *node,
                        Loop {
                            body: repeat.body,
                            exhausted: repeat.exhausted,
                            max: repeat.max,
                            post_test: repeat.post_test,
                            guard: LoopGuard::Package,
                            proof: repeat.proof.clone(),
                        },
                    )
                })
                .collect(),
            choices,
            awaits: package
                .awaits
                .iter()
                .map(|(node, awaited)| {
                    (
                        *node,
                        Await {
                            event: awaited.event,
                            then: awaited.then,
                            timeout: awaited.timeout,
                        },
                    )
                })
                .collect(),
            checks: BTreeMap::new(),
            fences,
            events,
            messages,
            message_nodes: BTreeMap::new(),
            channels,
            finish,
            slots,
            package_binders,
            package_binder_keys: binder_keys,
            readers,
            binder_of,
            binder_types,
            terminal: match &package.terminal {
                super::package_program::PackageTerminal::None => Terminal::None,
                super::package_program::PackageTerminal::Any => Terminal::Any,
                super::package_program::PackageTerminal::When(slot) => {
                    Terminal::PackageWhen(slot.clone())
                }
            },
            templates: package.templates.clone(),
            effects,
            spans: BTreeMap::new(),
            reader_positions: Vec::new(),
            loop_of: BTreeMap::new(),
            replicated: package
                .roles
                .iter()
                .filter(|role| role.replicated)
                .map(|role| {
                    let owns = package
                        .controls
                        .values()
                        .filter(|control| control.role.as_ref() == Some(&role.node))
                        .map(|control| control.id)
                        .collect();
                    Ok(Replicated {
                        name: role.name.clone(),
                        object: role.model_identity.clone().ok_or_else(|| {
                            ProtocolRefusal::fault("a-package-replicated-role-has-a-model")
                        })?,
                        max: role.maximum.ok_or_else(|| {
                            ProtocolRefusal::fault("a-package-replicated-role-has-a-maximum")
                        })?,
                        lifetime: match &role.lifetime {
                            super::package_program::PackageLifetime::Workflow => Lifetime::Workflow,
                            super::package_program::PackageLifetime::Scope => Lifetime::Scope,
                            super::package_program::PackageLifetime::Until(slot) => {
                                let mut binders = vec![package.over.clone()];
                                binders.extend(
                                    package
                                        .activation
                                        .iter()
                                        .map(|activation| activation.binder.clone()),
                                );
                                binders.extend(
                                    package
                                        .captures
                                        .iter()
                                        .map(|capture| capture.binder.clone()),
                                );
                                binders.push(role.binder.clone().ok_or_else(|| {
                                    ProtocolRefusal::fault("an-until-role-has-a-binder")
                                })?);
                                let binder_keys = binders
                                    .iter()
                                    .map(|binder| {
                                        package
                                            .evaluator
                                            .package_node_key(binder, ctx.bounds(), ctx.builder())?
                                            .ok_or_else(|| {
                                                ProtocolRefusal::fault(
                                                    "an-until-binder-has-its-identity",
                                                )
                                            })
                                    })
                                    .collect::<Result<_, _>>()?;
                                Lifetime::Until(Expression::Package {
                                    slot: slot.clone(),
                                    binders,
                                    binder_keys,
                                })
                            }
                        },
                        owns,
                    })
                })
                .collect::<Result<Vec<_>, ProtocolRefusal>>()?,
            acting: BTreeMap::new(),
            activation,
            activation_slot,
            trigger_read,
            captures,
            capture_slots,
        };
        let trigger_key = match package.activation.as_ref() {
            Some(activation) => model.evaluator().package_node_key(
                &activation.binder,
                ctx.bounds(),
                ctx.builder(),
            )?,
            None => None,
        };
        program.trigger_read = match trigger_key {
            None => false,
            Some(key) => {
                let reads = |expression: &Expression<'_>| match expression {
                    Expression::Package { slot, .. } => match package.slot_binders(slot, ctx) {
                        Ok(reads) => Ok(reads.contains(&key)),
                        Err(super::PackageProgramRefusal::Stopped(stop)) => {
                            Err(ProtocolRefusal::Stopped(stop))
                        }
                        Err(super::PackageProgramRefusal::Allocation { requested_bytes }) => {
                            Err(ProtocolRefusal::Allocation { requested_bytes })
                        }
                        Err(super::PackageProgramRefusal::Fault(fault)) => {
                            Err(ProtocolRefusal::Fault(fault))
                        }
                        Err(super::PackageProgramRefusal::CatalogFault(code)) => {
                            Err(ProtocolRefusal::CatalogFault(code))
                        }
                        Err(_) => Ok(false),
                    },
                    Expression::Source(_) => Ok(false),
                };
                let mut read =
                    activation_slot.is_some_and(|slot| !program.readers[slot].is_empty());
                for template in &program.templates {
                    for (_, initializer) in &template.registration {
                        read = read || reads(initializer)?;
                    }
                }
                for role in &program.replicated {
                    if let Lifetime::Until(until) = &role.lifetime {
                        read = read || reads(until)?;
                    }
                }
                read
            }
        };
        program.index_message_nodes()?;
        for (index, role) in program.replicated.iter().enumerate() {
            for node in &role.owns {
                program.acting.insert(*node, index);
            }
        }
        program.spans = program.spans()?;
        program.loop_of = program.enclosing_loops()?;
        // Enabledness consumes the actual attempt result even when the
        // effect's authored predicate does not read it.
        let mut keepers = program.readers.clone();
        for (effect, attempt) in &program.effects {
            if let Some(slot) = program.binder_of.get(attempt) {
                if let Some(readers) = keepers.get_mut(*slot) {
                    readers.insert(*effect);
                }
            }
        }
        program.reader_positions = keepers
            .iter()
            .map(|readers| ReaderPositions {
                controls: readers
                    .iter()
                    .filter_map(|node| program.spans.get(node).map(|span| span.first))
                    .collect(),
                finish: readers.contains(&program.finish.node),
            })
            .collect();
        Ok(program)
    }

    /// The control `node`.
    pub(super) fn control(&self, node: ProtocolNodeId) -> Result<&Control, ProtocolRefusal> {
        self.controls
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-node-is-a-control"))
    }

    /// The structural continuation after an exited control, using the same
    /// parent and child identities on either native route. Repeat state cleanup
    /// belongs to the caller before requesting this continuation.
    #[implements("FR-206-AC-1", "FR-206-AC-5")]
    pub(super) fn continue_after(
        &self,
        node: ProtocolNodeId,
    ) -> Result<ControlFlow<Rest, Cursor>, ProtocolRefusal> {
        let Some(parent) = self.parent(node)? else {
            return Ok(ControlFlow::Break(Rest::Finish));
        };
        let holder = self.control(parent)?;
        let cursor = match holder.step {
            ControlStep::Sequence => {
                let position = holder
                    .children
                    .iter()
                    .position(|child| *child == node)
                    .ok_or_else(|| ProtocolRefusal::fault("a-child-of-its-parent"))?;
                match holder.children.get(position.saturating_add(1)) {
                    Some(next) => Cursor::Enter(*next),
                    None => Cursor::Exit(parent),
                }
            }
            ControlStep::Branch => return Ok(ControlFlow::Break(Rest::End)),
            ControlStep::Case | ControlStep::Choice => Cursor::Exit(parent),
            ControlStep::Repeat => {
                if self.repeat(parent)?.body == node {
                    Cursor::Guard(parent)
                } else {
                    Cursor::Exit(parent)
                }
            }
            ControlStep::Await => {
                let awaited = self.awaited(parent)?;
                if awaited.event == node {
                    Cursor::Enter(awaited.then)
                } else {
                    Cursor::Exit(parent)
                }
            }
            ControlStep::Parallel
            | ControlStep::Attempt
            | ControlStep::Check
            | ControlStep::Send
            | ControlStep::Receive
            | ControlStep::Event
            | ControlStep::Fence
            | ControlStep::Finish
            | ControlStep::CompensationTemplate => {
                return Err(ProtocolRefusal::fault("a-parent-holds-controls"));
            }
        };
        Ok(ControlFlow::Continue(cursor))
    }

    /// The static declaration path of `node`, the `finish` node's included.
    pub(super) fn text(&self, node: ProtocolNodeId) -> Result<&str, ProtocolRefusal> {
        if node == self.finish.node {
            return Ok(&self.finish.text);
        }
        Ok(&self.control(node)?.text)
    }

    fn index_message_nodes(&mut self) -> Result<(), ProtocolRefusal> {
        for node in self.messages.keys() {
            let path = self.text(*node)?.to_owned();
            if self.message_nodes.insert(path, *node).is_some() {
                return Err(ProtocolRefusal::fault(
                    "a-message-declaration-path-is-unique",
                ));
            }
        }
        Ok(())
    }

    /// The control whose static declaration path is `text`.
    pub(super) fn node_of_text(&self, text: &str) -> Option<ProtocolNodeId> {
        self.controls
            .iter()
            .find_map(|(node, control)| (control.text == text).then_some(*node))
    }

    /// Resolve a message identity's static path within this execution program.
    pub(super) fn message_node(&self, path: &str) -> Option<ProtocolNodeId> {
        self.message_nodes.get(path).copied()
    }

    /// The control `node`'s parent, `None` for the `run` root.
    pub(super) fn parent(
        &self,
        node: ProtocolNodeId,
    ) -> Result<Option<ProtocolNodeId>, ProtocolRefusal> {
        Ok(self.control(node)?.parent)
    }

    /// Whether some `effect` names the attempt `attempt` (ST-2).
    pub(super) fn effected(&self, attempt: ProtocolNodeId) -> bool {
        self.effects.values().any(|of| *of == attempt)
    }

    /// Borrow every original slot descriptor, including over/activation and
    /// captures that have no event-node binder. No native descriptor is copied.
    #[implements("FR-226-AC-13")]
    pub(super) fn try_for_each_binder_type_with_work<'s, E>(
        &'s self,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        visit: &mut impl FnMut(&'s ValueType) -> Result<(), E>,
    ) -> Result<(), E> {
        work(1)?;
        let mut types = self.binder_types.iter();
        loop {
            work(1)?;
            let Some(value_type) = types.next() else {
                return Ok(());
            };
            visit(value_type)?;
        }
    }

    /// The declared type of `node`'s binder, when it has one.
    pub(super) fn binder_type(&self, node: ProtocolNodeId) -> Option<&ValueType> {
        self.binder_of
            .get(&node)
            .and_then(|slot| self.binder_types.get(*slot))
    }

    /// The template at index `template`.
    pub(super) fn template(&self, template: usize) -> Result<&Template<'a>, ProtocolRefusal> {
        self.templates
            .get(template)
            .ok_or_else(|| ProtocolRefusal::fault("a-template-index-is-a-template"))
    }

    /// The `repeat` `node`.
    pub(super) fn repeat(&self, node: ProtocolNodeId) -> Result<&Loop<'a>, ProtocolRefusal> {
        self.loops
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-repeat-node-is-a-repeat"))
    }

    /// The ordering of the `fence` `node`.
    pub(super) fn fence_ordering(
        &self,
        node: ProtocolNodeId,
    ) -> Result<AccessOrdering, ProtocolRefusal> {
        self.fences
            .get(&node)
            .copied()
            .ok_or_else(|| ProtocolRefusal::fault("a-fence-has-an-ordering"))
    }

    /// The `await` `node`.
    pub(super) fn awaited(&self, node: ProtocolNodeId) -> Result<&Await, ProtocolRefusal> {
        self.awaits
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("an-await-node-is-an-await"))
    }

    /// The index into `captures` of the capture bound at binder slot `slot`.
    pub(super) fn capture_of(&self, slot: usize) -> Option<usize> {
        self.capture_slots
            .iter()
            .position(|candidate| *candidate == slot)
    }

    /// Whether the node `reader`'s slots read binder slot `slot`.
    pub(super) fn reads(&self, slot: usize, reader: ProtocolNodeId) -> bool {
        self.readers
            .get(slot)
            .is_some_and(|readers| readers.contains(&reader))
    }

    /// Whether a thread resting at `rest` can still reach a node that reads
    /// binder slot `slot` before its step binds the slot again (ADR-027
    /// PS-5).
    ///
    /// A thread reaches the controls of its own body from where it rests to
    /// the end of its scope: the nearest enclosing `branch`, or the whole
    /// `run` tree and then `finish` for a root thread. In tree order that is
    /// one interval. Every reader of a binder follows its node in tree order
    /// and inside the innermost `repeat` body that holds the node (a
    /// `repeat` adds nothing past itself, FSpec FR-466), and every path into
    /// a reader passes the node first. So a thread resting at or before the
    /// node reaches no reader of the current binding; one past the node
    /// reaches the readers from its rest point to the end of that `repeat`
    /// body, and, through the back edge of each `repeat` that encloses it
    /// inside that body and inside its scope, every reader of that
    /// `repeat`'s body too.
    pub(super) fn reads_from(&self, rest: Rest, slot: usize) -> bool {
        let Some(readers) = self.reader_positions.get(slot) else {
            return false;
        };
        let Some(bound) = self.slots.get(slot).copied().flatten() else {
            return false;
        };
        let (at, start) = match rest {
            Rest::Finish => return readers.finish,
            Rest::End | Rest::Check(_) | Rest::Compensate(_) | Rest::Retry(_) => return false,
            Rest::Node(node) | Rest::Fork(node) | Rest::Await(node) => {
                match self.spans.get(&node) {
                    Some(span) => (node, span.first),
                    None => return false,
                }
            }
            Rest::Join(node) => match self.spans.get(&node) {
                Some(span) => (node, span.last.saturating_add(1)),
                None => return false,
            },
        };
        let (Some(here), Some(binding)) = (self.spans.get(&at), self.spans.get(&bound)) else {
            return false;
        };
        if start <= binding.first {
            return false;
        }
        let innermost = self.loop_of.get(&bound).copied();
        let mut end = here.scope_last;
        let mut finish = here.root_scope;
        if let Some(repeat) = innermost {
            let Some(body) = self
                .loops
                .get(&repeat)
                .and_then(|lp| self.spans.get(&lp.body))
            else {
                return false;
            };
            if here.first < body.first || here.first > body.last {
                return false;
            }
            end = end.min(body.last);
            finish = false;
        }
        let mut start = start;
        let mut enclosing = self.loop_of.get(&at).copied();
        while let Some(repeat) = enclosing {
            if Some(repeat) == innermost {
                break;
            }
            let Some(span) = self.spans.get(&repeat) else {
                break;
            };
            if span.first < here.scope_first {
                break;
            }
            start = start.min(span.first);
            enclosing = self.loop_of.get(&repeat).copied();
        }
        (finish && readers.finish)
            || (start <= end && readers.controls.range(start..=end).next().is_some())
    }

    /// Whether a thread resting at `rest` can still reach one of the controls
    /// `targets` (ADR-027 RR-4): from its rest point to the end of its scope,
    /// the nearest enclosing `branch` or, for a root thread, the whole `run`
    /// tree, and, through the back edge of each `repeat` that encloses its
    /// rest point inside that scope, every control of that `repeat`'s body.
    /// A `check` that is false is never passed, and a compensation thread
    /// and the end of a body reach no control.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn reaches_any(&self, rest: Rest, targets: &[ProtocolNodeId]) -> bool {
        match self.reaches_any_with_work(rest, targets, &mut |_| {
            Ok::<(), core::convert::Infallible>(())
        }) {
            Ok(reachable) => reachable,
            Err(never) => match never {},
        }
    }

    /// The SAME original scope/back-edge query, admitting primitive native
    /// node-index comparisons before each original map lookup and traversal.
    /// No control/state/counter or target identity is rewritten.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn reaches_any_with_work<E>(
        &self,
        rest: Rest,
        targets: &[ProtocolNodeId],
        work: &mut impl FnMut(usize) -> Result<(), E>,
    ) -> Result<bool, E> {
        work(1)?;
        let lookup = self.spans.len().saturating_add(1);
        let (at, start) = match rest {
            Rest::Finish | Rest::End | Rest::Check(_) | Rest::Compensate(_) | Rest::Retry(_) => {
                return Ok(false);
            }
            Rest::Node(node) | Rest::Fork(node) | Rest::Await(node) => {
                work(lookup)?;
                match self.spans.get(&node) {
                    Some(span) => (node, span.first),
                    None => return Ok(false),
                }
            }
            Rest::Join(node) => {
                work(lookup)?;
                match self.spans.get(&node) {
                    Some(span) => (node, span.last.saturating_add(1)),
                    None => return Ok(false),
                }
            }
        };
        work(lookup)?;
        let Some(here) = self.spans.get(&at) else {
            return Ok(false);
        };
        let mut start = start;
        work(self.loop_of.len().saturating_add(1))?;
        let mut enclosing = self.loop_of.get(&at).copied();
        while let Some(repeat) = enclosing {
            work(lookup)?;
            let Some(span) = self.spans.get(&repeat) else {
                break;
            };
            if span.first < here.scope_first {
                break;
            }
            start = start.min(span.first);
            work(self.loop_of.len().saturating_add(1))?;
            enclosing = self.loop_of.get(&repeat).copied();
        }
        for target in targets {
            work(lookup)?;
            if self
                .spans
                .get(target)
                .is_some_and(|span| (start..=here.scope_last).contains(&span.first))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Where settling from `from` can go, whatever the guards and `check`s
    /// it passes decide: a walk of FO-1's structural moves that takes every
    /// move a guard could choose and stops at each rest point. It gives
    /// whether the settling can end a branch body (ADR-027 FT-1 "when the
    /// step ends a branch") and every guard and `check` it can read.
    pub(super) fn settle_walk(&self, from: Cursor) -> Result<SettleWalk, ProtocolRefusal> {
        let mut walk = SettleWalk::default();
        let mut seen: BTreeSet<(u8, ProtocolNodeId)> = BTreeSet::new();
        let mut pending = vec![from];
        while let Some(cursor) = pending.pop() {
            let key = match cursor {
                Cursor::Enter(node) => (0, node),
                Cursor::Exit(node) => (1, node),
                Cursor::Guard(node) => (2, node),
            };
            if !seen.insert(key) {
                continue;
            }
            match cursor {
                Cursor::Enter(node) => {
                    let control = self.control(node)?;
                    match control.step {
                        ControlStep::Sequence => pending.push(
                            control
                                .children
                                .first()
                                .map_or(Cursor::Exit(node), |first| Cursor::Enter(*first)),
                        ),
                        ControlStep::Branch | ControlStep::Case => {
                            pending
                                .extend(control.children.iter().map(|child| Cursor::Enter(*child)));
                        }
                        ControlStep::Choice => {
                            walk.guards.insert(node);
                            pending
                                .extend(control.children.iter().map(|child| Cursor::Enter(*child)));
                        }
                        ControlStep::Check => {
                            walk.guards.insert(node);
                            pending.push(Cursor::Exit(node));
                        }
                        ControlStep::Repeat => pending.push(Cursor::Guard(node)),
                        ControlStep::Parallel => {}
                        ControlStep::Attempt
                        | ControlStep::Send
                        | ControlStep::Receive
                        | ControlStep::Event
                        | ControlStep::Fence
                        | ControlStep::Await
                        | ControlStep::Finish
                        | ControlStep::CompensationTemplate => walk.stops = true,
                    }
                }
                Cursor::Guard(node) => {
                    let repeat = self.repeat(node)?;
                    walk.guards.insert(node);
                    pending.push(Cursor::Exit(node));
                    pending.push(Cursor::Enter(repeat.body));
                    if let Some(exhausted) = repeat.exhausted {
                        pending.push(Cursor::Enter(exhausted));
                    }
                }
                Cursor::Exit(node) => {
                    let Some(parent) = self.parent(node)? else {
                        continue;
                    };
                    let holder = self.control(parent)?;
                    match holder.step {
                        ControlStep::Sequence => {
                            let position = holder
                                .children
                                .iter()
                                .position(|child| *child == node)
                                .ok_or_else(|| ProtocolRefusal::fault("a-child-of-its-parent"))?;
                            pending.push(
                                holder
                                    .children
                                    .get(position.saturating_add(1))
                                    .map_or(Cursor::Exit(parent), |next| Cursor::Enter(*next)),
                            );
                        }
                        ControlStep::Branch => walk.ends = true,
                        ControlStep::Case | ControlStep::Choice => {
                            pending.push(Cursor::Exit(parent));
                        }
                        ControlStep::Repeat => pending.push(if self.repeat(parent)?.body == node {
                            Cursor::Guard(parent)
                        } else {
                            Cursor::Exit(parent)
                        }),
                        ControlStep::Await => {
                            let awaited = self.awaited(parent)?;
                            pending.push(if awaited.event == node {
                                Cursor::Enter(awaited.then)
                            } else {
                                Cursor::Exit(parent)
                            });
                        }
                        ControlStep::Parallel
                        | ControlStep::Attempt
                        | ControlStep::Check
                        | ControlStep::Send
                        | ControlStep::Receive
                        | ControlStep::Event
                        | ControlStep::Fence
                        | ControlStep::Finish
                        | ControlStep::CompensationTemplate => {
                            return Err(ProtocolRefusal::fault("a-parent-holds-controls"));
                        }
                    }
                }
            }
        }
        Ok(walk)
    }

    /// Whether the control `inner` lies in the subtree of the control
    /// `outer`, `outer` itself included.
    pub(super) fn encloses(
        &self,
        outer: ProtocolNodeId,
        inner: ProtocolNodeId,
    ) -> Result<bool, ProtocolRefusal> {
        match (self.spans.get(&outer), self.spans.get(&inner)) {
            (Some(outer), Some(inner)) => Ok((outer.first..=outer.last).contains(&inner.first)),
            _ => Err(ProtocolRefusal::fault("a-control-is-in-the-run-tree")),
        }
    }

    /// Whether the binder of `node` is in S3's `Out` of the branch whose body
    /// is `body` (ADR-027 PS-5): `node` lies in `body`, and not below an
    /// inner `parallel` joined by a policy other than `all`, in a `choice`
    /// case, in a `repeat` body or in an `await`, whose binders do not
    /// escape them.
    pub(super) fn escapes(
        &self,
        body: ProtocolNodeId,
        node: ProtocolNodeId,
    ) -> Result<bool, ProtocolRefusal> {
        if !self.encloses(body, node)? {
            return Ok(false);
        }
        let mut at = node;
        while at != body {
            let Some(parent) = self.parent(at)? else {
                return Err(ProtocolRefusal::fault("a-branch-body-encloses-its-nodes"));
            };
            let escapes = match self.control(parent)?.step {
                ControlStep::Case | ControlStep::Await => false,
                ControlStep::Repeat => self.repeat(parent)?.body != at,
                ControlStep::Branch => {
                    let parallel = self
                        .parent(parent)?
                        .ok_or_else(|| ProtocolRefusal::fault("a-branch-has-its-parallel"))?;
                    self.joins
                        .get(&parallel)
                        .is_some_and(|join| join.policy == CheckedJoinPolicy::All)
                }
                ControlStep::Sequence
                | ControlStep::Parallel
                | ControlStep::Choice
                | ControlStep::Attempt
                | ControlStep::Check
                | ControlStep::Send
                | ControlStep::Receive
                | ControlStep::Event
                | ControlStep::Fence
                | ControlStep::Finish
                | ControlStep::CompensationTemplate => true,
            };
            if !escapes {
                return Ok(false);
            }
            at = parent;
        }
        Ok(true)
    }

    /// Whether the subtree of the control `node` holds a `parallel`, so a
    /// thread running it can fork threads of its own.
    pub(super) fn forks_within(&self, node: ProtocolNodeId) -> Result<bool, ProtocolRefusal> {
        let span = self
            .spans
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-control-is-in-the-run-tree"))?;
        Ok(self.controls.iter().any(|(inner, control)| {
            control.step == ControlStep::Parallel
                && self
                    .spans
                    .get(inner)
                    .is_some_and(|at| (span.first..=span.last).contains(&at.first))
        }))
    }

    /// Each control's innermost enclosing `repeat` whose body holds it, from
    /// a preorder walk of the `run` tree.
    fn enclosing_loops(&self) -> Result<BTreeMap<ProtocolNodeId, ProtocolNodeId>, ProtocolRefusal> {
        let mut loop_of = BTreeMap::new();
        let mut stack: Vec<(ProtocolNodeId, Option<ProtocolNodeId>)> = vec![(self.root, None)];
        while let Some((node, enclosing)) = stack.pop() {
            if let Some(repeat) = enclosing {
                loop_of.insert(node, repeat);
            }
            let control = self.control(node)?;
            let body = self.loops.get(&node).map(|lp| lp.body);
            for child in &control.children {
                let inner = if body == Some(*child) {
                    Some(node)
                } else {
                    enclosing
                };
                stack.push((*child, inner));
            }
        }
        Ok(loop_of)
    }

    /// Each control's [`Span`], from a preorder walk of the `run` tree.
    fn spans(&self) -> Result<BTreeMap<ProtocolNodeId, Span>, ProtocolRefusal> {
        let mut order: Vec<(ProtocolNodeId, Option<ProtocolNodeId>)> = Vec::new();
        let mut stack = vec![(self.root, None)];
        while let Some((node, scope)) = stack.pop() {
            if order.len() >= self.controls.len() {
                return Err(ProtocolRefusal::fault("the-run-controls-form-a-tree"));
            }
            order.push((node, scope));
            let control = self.control(node)?;
            let inner = if matches!(control.step, ControlStep::Branch) {
                Some(node)
            } else {
                scope
            };
            stack.extend(control.children.iter().rev().map(|child| (*child, inner)));
        }
        let first: BTreeMap<ProtocolNodeId, usize> = order
            .iter()
            .enumerate()
            .map(|(position, (node, _))| (*node, position))
            .collect();
        let mut size: BTreeMap<ProtocolNodeId, usize> = BTreeMap::new();
        for (node, _) in order.iter().rev() {
            let children = self.control(*node)?.children.iter();
            let below: usize = children.filter_map(|child| size.get(child)).sum();
            size.insert(*node, below + 1);
        }
        let at = |node: ProtocolNodeId| -> Result<usize, ProtocolRefusal> {
            first
                .get(&node)
                .copied()
                .ok_or_else(|| ProtocolRefusal::fault("a-control-is-in-the-run-tree"))
        };
        let last = |node: ProtocolNodeId| -> Result<usize, ProtocolRefusal> {
            match (first.get(&node), size.get(&node)) {
                (Some(first), Some(size)) => Ok(first + size - 1),
                _ => Err(ProtocolRefusal::fault("a-control-is-in-the-run-tree")),
            }
        };
        let mut spans = BTreeMap::new();
        for (position, (node, scope)) in order.iter().enumerate() {
            spans.insert(
                *node,
                Span {
                    first: position,
                    last: last(*node)?,
                    scope_first: at(scope.unwrap_or(self.root))?,
                    scope_last: last(scope.unwrap_or(self.root))?,
                    root_scope: scope.is_none(),
                },
            );
        }
        Ok(spans)
    }
}

type ProtocolSlots = (
    Vec<Option<ProtocolNodeId>>,
    BTreeMap<ProtocolNodeId, usize>,
    Vec<BTreeSet<ProtocolNodeId>>,
);

#[implements("FR-1048-AC-1", "FR-1048-AC-2", "FR-1048-AC-3", "FR-1048-AC-4")]
#[implements("FR-1048-AC-5", "FR-1048-AC-6", "FR-1048-AC-7", "FR-1048-AC-8")]
#[implements("FR-208-AC-1", "FR-208-AC-3", "FR-208-AC-6", "FR-940-AC-6")]
#[implements("FR-1048-AC-3", "FR-1048-AC-5", "FR-226-AC-9")]
fn protocol_slots(protocol: &CheckedProtocol) -> Result<ProtocolSlots, ProtocolRefusal> {
    let slots: Vec<Option<ProtocolNodeId>> = protocol
        .slots()
        .scopes()
        .binders()
        .iter()
        .map(|binder| binder.node())
        .collect();
    let binder_of = slots
        .iter()
        .enumerate()
        .filter_map(|(slot, node)| node.map(|node| (node, slot)))
        .collect();
    let readers: Vec<BTreeSet<ProtocolNodeId>> = protocol
        .slots()
        .scopes()
        .readers()
        .iter()
        .map(|readers| readers.1.iter().copied().collect())
        .collect();
    if readers.len() != slots.len() {
        return Err(ProtocolRefusal::fault("readers-align-with-binders"));
    }
    Ok((slots, binder_of, readers))
}

#[implements("FR-1048-AC-1", "FR-1048-AC-2", "FR-1048-AC-3", "FR-1048-AC-4")]
#[implements("FR-1048-AC-5", "FR-1048-AC-6", "FR-1048-AC-7", "FR-1048-AC-8")]
#[implements("FR-208-AC-1", "FR-208-AC-3", "FR-208-AC-6", "FR-940-AC-6")]
#[implements("FR-226-AC-7", "FR-226-AC-9")]
fn package_control_texts(
    package: &super::PackageProtocolProgram<'_>,
) -> BTreeMap<ProtocolNodeId, String> {
    let mut by_depth: Vec<_> = package.controls.values().collect();
    by_depth.sort_by_key(|control| control.path.len());
    let mut texts = BTreeMap::new();
    for control in by_depth {
        let text = match control
            .parent
            .and_then(|parent| package.controls.get(&parent).zip(texts.get(&parent)))
        {
            Some((parent, parent_text)) => {
                let own = control.path.last().map_or("", String::as_str);
                match parent.branches.iter().find(|(_, body)| *body == control.id) {
                    Some((label, _)) => format!("{parent_text}/{label}/{own}"),
                    None => format!("{parent_text}/{own}"),
                }
            }
            None => control.path.join("/"),
        };
        texts.insert(control.id, text);
    }
    texts
}

#[cfg(test)]
pub(super) mod run_tree {
    //! Programs built in code for the tests of walks over the `run` tree.

    use super::*;

    /// A program that holds only a `run` tree: its controls, `repeat`s,
    /// `await`s and `fence` orderings, with no binders, attempts' operations,
    /// messages or obligations, at a depth no checked source reaches cheaply.
    pub(in crate::simulation::protocol) fn program(
        root: ProtocolNodeId,
        controls: BTreeMap<ProtocolNodeId, Control>,
        loops: BTreeMap<ProtocolNodeId, Loop<'static>>,
        awaits: BTreeMap<ProtocolNodeId, Await>,
        fences: BTreeMap<ProtocolNodeId, AccessOrdering>,
    ) -> Program<'static> {
        Program {
            root,
            controls,
            attempts: BTreeMap::new(),
            recommendations: BTreeMap::new(),
            joins: BTreeMap::new(),
            loops,
            choices: BTreeMap::new(),
            awaits,
            checks: BTreeMap::new(),
            fences,
            events: BTreeMap::new(),
            related: BTreeMap::new(),
            messages: BTreeMap::new(),
            message_nodes: BTreeMap::new(),
            channels: Vec::new(),
            finish: Finish {
                node: root,
                text: String::new(),
                constraint: None,
                binder: (0, ValueType::Boolean),
            },
            slots: Vec::new(),
            package_binders: Vec::new(),
            package_binder_keys: Vec::new(),
            readers: Vec::new(),
            binder_of: BTreeMap::new(),
            binder_types: Vec::new(),
            terminal: Terminal::None,
            templates: Vec::new(),
            effects: BTreeMap::new(),
            spans: BTreeMap::new(),
            reader_positions: Vec::new(),
            loop_of: BTreeMap::new(),
            replicated: Vec::new(),
            acting: BTreeMap::new(),
            activation: None,
            activation_slot: None,
            trigger_read: false,
            captures: Vec::new(),
            capture_slots: Vec::new(),
        }
    }
}
