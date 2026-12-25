// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-466's step-control nodes: the `protocol`/`control` node each `sequence`,
//! `send`, `receive`, `attempt`, `effect`, `event`, `commit`, `check`,
//! `fence`, `await`, `parallel`, `choice` and `repeat` of a protocol's `run`
//! tree emits, with the argument
//! layout of FSpec FR-466 "Control layouts" (FR-383-AC-7).
//!
//! A control is its own node, declared at `P`, `run` and the control names
//! from the root down (FSpec FR-464 "Operator catalog"), and a control that
//! introduces a binder takes the number of binders readable at its entry as
//! the binder's level (FSpec FR-464 "Binders", FR-466 "Binder scope"). The
//! readable sets are the ones S3 checked every slot against
//! ([`CheckedSlots::entries`](crate::check::protocol_slots::CheckedSlots)),
//! so a body is lowered over exactly the binders it was checked over.
//!
//! A node is keyed after every node it names: its children, and the control
//! a `receive`, an `effect` or an `await` is anchored at (or, for an `await`
//! after a compensation, the template's forward effect and commit control),
//! which may follow it
//! in the tree. A `parallel`, a `choice` and a `repeat` are written with
//! FR-466's layouts, except a `parallel` whose join is a predicate, which
//! names a function, and a post-test `repeat`, whose guard reads its body's
//! binders where FR-466 reads only the repeat's entry
//! ([`ProtocolConstruct`](crate::check::refusal::ProtocolConstruct)).
//! A `branch` or a `case` is no node: its body is held by its `parallel` or
//! `choice`, and is declared at that control's declaration followed by its
//! own name (FSpec FR-464 "Control tree").

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use filament_exact::node_wire::NodeWireText;
use filament_exact::{Integer, NodeKey};
use filament_semantic_value::protocol::ProtocolNodeKind;
use fsl_forms::{
    AnchorSite, AttemptForm, AwaitForm, ChoiceForm, FenceForm, JoinPolicy, Outstanding,
    ParallelForm, RepeatForm,
};
use ix_trace_rs::implements;

use super::super::{fault, Binder, Binders, Lowering, NodeRef};
use super::{
    checked_slot_names, empty_group, identifier, member, protocol_location, protocol_site, sorted,
    ProtocolInput, ProtocolSite, RelatedSide,
};
use crate::check::family::OccurrenceRole;
use crate::check::lookup::{step, FirstBy};
use crate::check::node_key::{
    BindingValue, BodyTerm, GroupMember, GroupTerm, LeafTerm, MemberTerm, NodeTag, Operation,
    OperationLaw, TupleMember, TupleTerm,
};
use crate::check::protocol_slots::RelatedDraft;
use crate::check::refusal::{KeyFault, SemanticCheckRefusal};
use crate::value::member::Member;
use filament_checked::model::protocol::{
    CheckedAwait, CheckedChoice, CheckedCommit, CheckedCompensation, CheckedControl,
    CheckedControlTree, CheckedNodeBody, CheckedRepeat, CheckedVia, ProtocolNodeId,
};
use filament_checked::model::semantic_graph::Operator;
use filament_checked::CheckedBody;

/// The nodes one protocol `attempt` names, which are keyed after the
/// functions: its operation's `operation_anchor` (no execution point, FSpec
/// FR-464 "operation anchors") and the `state_clause` nodes of its
/// `contracts` list (FR-114 "Outputs").
#[derive(Clone, Debug)]
pub(crate) struct AttemptNodes {
    /// The index of the attempt's declaration among the protocol's
    /// declarations.
    pub(crate) declaration: usize,
    /// The operation's `operation_anchor` node.
    pub(crate) anchor: NodeKey,
    /// The state clauses the attempt lists.
    pub(crate) contracts: Vec<NodeRef>,
}

/// The operation anchor of a checked compensation template.
#[derive(Clone, Debug)]
pub(crate) struct CompensationNodes {
    /// The template's index among checked compensation declarations.
    pub(crate) declaration: usize,
    /// The operation's `operation_anchor` node.
    pub(crate) anchor: NodeKey,
}

/// What [`Lowering::run_nodes`] reads of the nodes written before the `run`
/// tree.
pub(super) struct RunInputs<'a> {
    /// The package's `protocol_profile` law.
    pub(super) law: &'a OperationLaw,
    /// Each role's name and node.
    pub(super) roles: &'a [(String, NodeKey)],
    /// Each channel's name and node.
    pub(super) channels: &'a [(String, NodeKey)],
    /// The nodes each `attempt` names.
    pub(super) attempts: &'a [AttemptNodes],
    /// The `compensate` operation of the clause's compensation templates.
    pub(super) compensate: &'a Operation,
    /// The operation anchor of each compensation template.
    pub(super) compensation_anchors: &'a [CompensationNodes],
    /// The binders readable at the clause (`C0`).
    pub(super) clause_binders: &'a [Binder],
    /// The `Boolean` scalar type node.
    pub(super) boolean: NodeKey,
}

/// The `run` tree as written: the root's key and the binders readable after
/// it, which `finish` reads.
pub(super) struct Run {
    pub(super) root: NodeRef,
    pub(super) readable: Vec<Binder>,
    /// Every control's node, by its declaration.
    pub(super) nodes: BTreeMap<ProtocolNodeId, NodeRef>,
    /// The compensation templates an `await` read while the tree was keyed,
    /// by their index among the checked templates.
    pub(super) compensations: BTreeMap<usize, NodeKey>,
}

/// What the lowering of one control reads of its protocol.
struct Controls<'a, 'p> {
    protocol: &'a ProtocolInput<'p>,
    inputs: &'a RunInputs<'a>,
    /// Every binder introduced so far, by its slot.
    binders: BTreeMap<usize, Binder>,
    /// The binder each control introduces.
    own: BTreeMap<ProtocolNodeId, Binder>,
    /// The control each `receive` and `effect` is anchored at, and the
    /// control or compensation template each `await` is anchored at.
    anchored: BTreeMap<ProtocolNodeId, ProtocolNodeId>,
    /// The checked body of each control that has one, with its slot names.
    bodies: BTreeMap<ProtocolNodeId, &'a CheckedNodeBody>,
    /// The name each slot was bound under.
    slot_names: Vec<String>,
    index: ControlIndex<'a>,
}

/// The forms and S3 facts of one protocol, each by what a control reads it
/// by: a control's node is its declaration's index.
struct ControlIndex<'a> {
    awaited: FirstBy<usize, &'a CheckedAwait>,
    vias: FirstBy<usize, &'a CheckedVia>,
    channels: FirstBy<&'a str, &'a (String, NodeKey)>,
    roles: FirstBy<&'a str, &'a (String, NodeKey)>,
    fences: FirstBy<usize, &'a FenceForm>,
    attempts: FirstBy<usize, &'a AttemptForm>,
    /// The attempts written `recommend`.
    recommendations: FirstBy<usize, &'a AttemptForm>,
    attempt_nodes: FirstBy<usize, &'a AttemptNodes>,
    awaits: FirstBy<usize, &'a AwaitForm>,
    parallels: FirstBy<usize, &'a ParallelForm>,
    choices: FirstBy<usize, &'a ChoiceForm>,
    checked_choices: FirstBy<usize, &'a CheckedChoice>,
    repeats: FirstBy<usize, &'a RepeatForm>,
    checked_repeats: FirstBy<usize, &'a CheckedRepeat>,
    /// Each predicate join's control and its function's index.
    joins: FirstBy<usize, (usize, usize)>,
    /// Each compensation template's name and index.
    templates: FirstBy<&'a str, (usize, &'a CheckedCompensation)>,
    /// Each node's `related` clauses, in source order.
    related: HashMap<usize, Vec<&'a RelatedDraft>>,
}

impl<'a> ControlIndex<'a> {
    fn new(protocol: &'a ProtocolInput<'_>, inputs: &'a RunInputs<'a>) -> Self {
        let form = protocol.form;
        let checked = protocol.checked;
        let mut related: HashMap<usize, Vec<&'a RelatedDraft>> = HashMap::new();
        for clause in &checked.slots.related {
            step();
            related.entry(clause.node.index()).or_default().push(clause);
        }
        Self {
            awaited: FirstBy::new(&checked.awaits, |awaited| awaited.node().index()),
            vias: FirstBy::new(&checked.vias, |via| via.node().index()),
            channels: FirstBy::new(inputs.channels, |(name, _)| name.as_str()),
            roles: FirstBy::new(inputs.roles, |(name, _)| name.as_str()),
            fences: FirstBy::new(&form.fences, |fence| fence.declaration),
            attempts: FirstBy::new(&form.attempts, |attempt| attempt.declaration),
            recommendations: FirstBy::new(
                form.attempts
                    .iter()
                    .filter(|attempt| attempt.recommendation),
                |attempt| attempt.declaration,
            ),
            attempt_nodes: FirstBy::new(inputs.attempts, |nodes| nodes.declaration),
            awaits: FirstBy::new(&form.awaits, |awaited| awaited.declaration),
            parallels: FirstBy::new(&form.parallels, |parallel| parallel.declaration),
            choices: FirstBy::new(&form.choices, |choice| choice.declaration),
            checked_choices: FirstBy::new(&checked.slots.choices, |choice| choice.node().index()),
            repeats: FirstBy::new(&form.repeats, |repeat| repeat.declaration),
            checked_repeats: FirstBy::new(&checked.slots.repeats, |repeat| repeat.node().index()),
            joins: FirstBy::new(
                checked
                    .pending_predicate_joins
                    .iter()
                    .map(|join| (join.node.index(), join.function)),
                |(node, _)| node,
            ),
            templates: FirstBy::new(
                checked.obligations.compensations().iter().enumerate(),
                |(_, template)| template.name(),
            ),
            related,
        }
    }
}

impl Lowering<'_> {
    /// The control nodes of `protocol`'s `run` tree (FR-466 "Control
    /// layouts"), each declared at `P`, `run` and the names from the root
    /// down, with the root's key and the binders readable after it.
    #[implements("FR-1048-AC-2")]
    #[implements("FR-383-AC-70")]
    pub(super) fn run_nodes(
        &mut self,
        protocol: &ProtocolInput<'_>,
        inputs: &RunInputs<'_>,
    ) -> Result<Run, SemanticCheckRefusal> {
        let name = protocol.form.name.name.as_str();
        let checked = protocol.checked;
        let tree = &checked.controls;
        let slots = &checked.slots;
        let unchecked = || fault(&protocol.location(), KeyFault::UncheckedProtocolFact);
        let root = tree.root().ok_or_else(unchecked)?;

        let mut controls = Controls {
            protocol,
            inputs,
            index: ControlIndex::new(protocol, inputs),
            binders: inputs
                .clause_binders
                .iter()
                .map(|binder| (binder.slot, binder.clone()))
                .collect(),
            own: BTreeMap::new(),
            anchored: BTreeMap::new(),
            bodies: slots
                .bodies
                .iter()
                .map(|body| (body.node(), body))
                .collect(),
            slot_names: slots
                .binders
                .iter()
                .map(|binder| binder.name().to_owned())
                .collect(),
        };
        for (anchor, target) in protocol
            .form
            .scoped_anchors
            .iter()
            .zip(&checked.resolved_anchors)
        {
            match anchor.site {
                AnchorSite::ReceiveOf
                | AnchorSite::EffectOf
                | AnchorSite::AwaitAfter
                | AnchorSite::EventFor => {
                    controls
                        .anchored
                        .insert(ProtocolNodeId::new(anchor.owner), *target);
                }
                // These anchors name a `compensate` template's own members,
                // which the protocol clause carries.
                AnchorSite::CompensateFor | AnchorSite::CompensateCommit => {}
            }
        }

        // Each introducing construct's binder, in source order (FR-383-AC-9:
        // a binder node has one `expression` occurrence for each).
        let introduced: BTreeMap<ProtocolNodeId, usize> = slots
            .binders
            .iter()
            .enumerate()
            .filter_map(|(slot, binder)| binder.node().map(|node| (node, slot)))
            .collect();
        for control in tree.controls() {
            let Some(&slot) = introduced.get(&control.node()) else {
                continue;
            };
            let location = protocol_location(name, ProtocolSite::Control(control.path()));
            let level = slots
                .entries
                .get(&control.node())
                .ok_or_else(unchecked)?
                .len();
            let declared = slots.binders.get(slot).ok_or_else(unchecked)?;
            let binder = self.protocol_binder(declared, slot, level, &location)?;
            controls.binders.insert(slot, binder.clone());
            controls.own.insert(control.node(), binder);
        }

        let declarations = control_declarations(name, tree);
        let mut keys: BTreeMap<ProtocolNodeId, NodeRef> = BTreeMap::new();
        let mut compensations: BTreeMap<usize, NodeKey> = BTreeMap::new();
        for node in controls.build_order()? {
            let control = tree.control(node).ok_or_else(unchecked)?;
            // A branch's or a case's body is held by its `parallel` or its
            // `choice`, which reads it.
            if matches!(
                control.kind(),
                ProtocolNodeKind::Branch | ProtocolNodeKind::Case
            ) {
                continue;
            }
            let location = protocol_location(name, ProtocolSite::Control(control.path()));
            let declaration = declarations
                .get(&node)
                .ok_or_else(unchecked)?
                .iter()
                .map(|segment| identifier(segment, &location, self.exact()))
                .collect::<Result<Vec<_>, _>>()?;
            // An `await` after a compensation reads the template, which is
            // written once its forward effect and commit control are keyed.
            if let Some(index) = controls.template_of(node) {
                if let Entry::Vacant(slot) = compensations.entry(index) {
                    let template = self.compensation_node(
                        protocol,
                        inputs.compensate,
                        inputs.roles,
                        &keys,
                        inputs.clause_binders,
                        inputs.boolean.clone(),
                        inputs.compensation_anchors,
                        index,
                    )?;
                    slot.insert(template);
                }
            }
            let (operator, arguments) =
                self.control_arguments(&controls, node, &keys, &compensations, &location)?;
            let operation = Operation {
                laws: vec![inputs.law.clone()],
                member: Some(Member::ProfileOperator {
                    operator: identifier(operator, &location, self.exact())?,
                }),
                ..Operation::plain("filament.op.protocol.control")
            };
            let body = if control.kind() == ProtocolNodeKind::Await {
                let profile = controls
                    .index
                    .awaited
                    .get(&node.index())
                    .and_then(|awaited| awaited.profile())
                    .ok_or_else(unchecked)?;
                BodyTerm::temporal_application(
                    operation,
                    inputs.boolean.clone(),
                    arguments,
                    profile,
                )
            } else {
                BodyTerm::application(
                    Operator::ProtocolControl,
                    operation,
                    inputs.boolean.clone(),
                    arguments,
                )
            };
            let key = self.protocol_member_ref(
                &location,
                "control",
                inputs.boolean.clone(),
                declaration,
                None,
                body,
            )?;
            keys.insert(node, key);
        }

        let readable = slots
            .root_out
            .iter()
            .map(|slot| controls.binders.get(slot).cloned().ok_or_else(unchecked))
            .collect::<Result<Vec<_>, _>>()?;
        let root = keys.get(&root.node()).cloned().ok_or_else(unchecked)?;
        Ok(Run {
            root,
            readable,
            nodes: keys,
            compensations,
        })
    }

    /// The operator of the control `node` and its arguments, in the order of
    /// FR-466 "Control layouts". `keys` holds every control keyed so far.
    #[implements("FR-1048-AC-2")]
    fn control_arguments(
        &mut self,
        controls: &Controls<'_, '_>,
        node: ProtocolNodeId,
        keys: &BTreeMap<ProtocolNodeId, NodeRef>,
        compensations: &BTreeMap<usize, NodeKey>,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<(&'static str, Vec<MemberTerm>), SemanticCheckRefusal> {
        let protocol = controls.protocol;
        let form = protocol.form;
        let checked = protocol.checked;
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let control = checked.controls.control(node).ok_or_else(unchecked)?;
        let declaration = form.declarations.get(node.index()).ok_or_else(unchecked)?;
        let key_of = |target: &ProtocolNodeId| keys.get(target).cloned().ok_or_else(unchecked);
        let anchor_of = || {
            controls
                .anchored
                .get(&node)
                .ok_or_else(unchecked)
                .and_then(key_of)
        };
        let binder = || {
            controls.own.get(&node).ok_or_else(unchecked).map(|binder| {
                MemberTerm::bound("binder", LeafTerm::reference_node(binder.parameter.clone()))
            })
        };
        let role = |name: Option<&str>| {
            let name = name.ok_or_else(unchecked)?;
            controls
                .role(name)
                .map(|key| MemberTerm::bound("role", LeafTerm::reference(key)))
                .ok_or_else(unchecked)
        };
        let channel = || {
            let via = controls
                .index
                .vias
                .get(&node.index())
                .ok_or_else(unchecked)?;
            controls
                .index
                .channels
                .get(via.channel())
                .map(|(_, key)| MemberTerm::bound("channel", LeafTerm::reference(key.clone())))
                .ok_or_else(unchecked)
        };
        let entry = checked.slots.entries.get(&node).ok_or_else(unchecked)?;
        let related = self.related_arguments(controls, node, entry, location)?;

        let mut result = match control.kind() {
            ProtocolNodeKind::Sequence => {
                let children = control
                    .children()
                    .iter()
                    .map(key_of)
                    .collect::<Result<Vec<_>, _>>()?;
                (
                    "sequence",
                    vec![MemberTerm::binding(
                        "children",
                        BindingValue::Group(GroupTerm::references_nodes(children)),
                    )],
                )
            }
            ProtocolNodeKind::Check => {
                let condition = self.control_body(controls, node, entry, false, location)?;
                ("check", vec![MemberTerm::bound("condition", condition)])
            }
            ProtocolNodeKind::Fence => {
                let fence = controls
                    .index
                    .fences
                    .get(&node.index())
                    .ok_or_else(unchecked)?;
                let ordering = self.text_literal(fence.ordering.value.label(), location)?;
                ("fence", vec![MemberTerm::bound("ordering", ordering)])
            }
            ProtocolNodeKind::Send => {
                let constraint = self.control_body(controls, node, entry, true, location)?;
                (
                    "send",
                    vec![
                        channel()?,
                        binder()?,
                        related,
                        MemberTerm::bound("constraint", constraint),
                    ],
                )
            }
            ProtocolNodeKind::Receive => {
                let constraint = self.control_body(controls, node, entry, true, location)?;
                (
                    "receive",
                    vec![
                        channel()?,
                        MemberTerm::bound("of", LeafTerm::reference_node(anchor_of()?)),
                        binder()?,
                        related,
                        MemberTerm::bound("constraint", constraint),
                    ],
                )
            }
            ProtocolNodeKind::Attempt => {
                let attempt = controls
                    .index
                    .attempts
                    .get(&node.index())
                    .ok_or_else(unchecked)?;
                let nodes = controls
                    .index
                    .attempt_nodes
                    .get(&node.index())
                    .ok_or_else(unchecked)?;
                let ordering = match &attempt.ordering {
                    None => empty_group(),
                    Some(ordering) => BindingValue::Group(GroupTerm::new(vec![GroupMember::Leaf(
                        self.text_literal(ordering.value.label(), location)?,
                    )])),
                };
                let constraint = self.control_body(controls, node, entry, true, location)?;
                (
                    "attempt",
                    vec![
                        role(Some(&attempt.role.name))?,
                        MemberTerm::bound("operation", LeafTerm::reference(nodes.anchor.clone())),
                        MemberTerm::binding("ordering", ordering),
                        MemberTerm::binding(
                            "contracts",
                            BindingValue::Group(GroupTerm::references_nodes(sorted_node_refs(
                                nodes.contracts.iter().cloned(),
                            ))),
                        ),
                        binder()?,
                        related,
                        MemberTerm::bound("constraint", constraint),
                    ],
                )
            }
            ProtocolNodeKind::Effect => {
                let constraint = self.control_body(controls, node, entry, true, location)?;
                (
                    "effect",
                    vec![
                        MemberTerm::bound("of", LeafTerm::reference_node(anchor_of()?)),
                        binder()?,
                        related,
                        MemberTerm::bound("constraint", constraint),
                    ],
                )
            }
            ProtocolNodeKind::Event
                if controls.index.recommendations.get(&node.index()).is_some() =>
            {
                let form = controls
                    .index
                    .recommendations
                    .get(&node.index())
                    .ok_or_else(unchecked)?;
                let nodes = controls
                    .index
                    .attempt_nodes
                    .get(&node.index())
                    .ok_or_else(unchecked)?;
                let constraint = self.control_body(controls, node, entry, true, location)?;
                (
                    "recommend",
                    vec![
                        role(Some(&form.role.name))?,
                        MemberTerm::bound("operation", LeafTerm::reference(nodes.anchor.clone())),
                        MemberTerm::binding(
                            "contracts",
                            BindingValue::Group(GroupTerm::references_nodes(sorted_node_refs(
                                nodes.contracts.iter().cloned(),
                            ))),
                        ),
                        binder()?,
                        related,
                        MemberTerm::bound("constraint", constraint),
                    ],
                )
            }
            ProtocolNodeKind::Event => {
                let constraint = self.control_body(controls, node, entry, true, location)?;
                let compensation = match controls.template_of(node) {
                    Some(index) => BindingValue::Group(GroupTerm::references([compensations
                        .get(&index)
                        .cloned()
                        .ok_or_else(unchecked)?])),
                    None => empty_group(),
                };
                (
                    "event",
                    vec![
                        role(declaration.role.as_ref().map(|role| role.name.as_str()))?,
                        MemberTerm::binding("compensation", compensation),
                        binder()?,
                        related,
                        MemberTerm::bound("constraint", constraint),
                    ],
                )
            }
            ProtocolNodeKind::Commit => {
                let constraint = self.control_body(controls, node, entry, true, location)?;
                (
                    "commit",
                    vec![
                        role(declaration.role.as_ref().map(|role| role.name.as_str()))?,
                        binder()?,
                        MemberTerm::bound("constraint", constraint),
                    ],
                )
            }
            ProtocolNodeKind::Await => {
                let parts = controls
                    .index
                    .awaits
                    .get(&node.index())
                    .and_then(|awaiting| AwaitParts::of(form, awaiting, control))
                    .ok_or_else(unchecked)?;
                let awaited = controls
                    .index
                    .awaited
                    .get(&node.index())
                    .ok_or_else(unchecked)?;
                let (kind, target) = match controls.template_of(node) {
                    Some(index) => (
                        "compensation",
                        compensations
                            .get(&index)
                            .cloned()
                            .map(NodeRef::Admitted)
                            .ok_or_else(unchecked)?,
                    ),
                    None => ("event", anchor_of()?),
                };
                let after = GroupTerm::new(vec![
                    member("kind", self.text_literal(kind, location)?),
                    member("target", LeafTerm::reference_node(target)),
                ]);
                let clock = self.text_literal(awaited.clock(), location)?;
                let within = GroupTerm::new(vec![
                    member(
                        "lower",
                        self.integer_literal(Integer::from(awaited.within().lower()), location)?,
                    ),
                    member(
                        "upper",
                        self.integer_literal(Integer::from(awaited.within().upper()), location)?,
                    ),
                ]);
                (
                    "await",
                    vec![
                        MemberTerm::binding("after", BindingValue::Group(after)),
                        MemberTerm::bound("clock", clock),
                        MemberTerm::binding("within", BindingValue::Group(within)),
                        MemberTerm::bound("event", LeafTerm::reference_node(key_of(&parts.event)?)),
                        MemberTerm::bound("then", LeafTerm::reference_node(key_of(&parts.then)?)),
                        MemberTerm::bound(
                            "timeout",
                            LeafTerm::reference_node(key_of(&parts.timeout)?),
                        ),
                    ],
                )
            }
            ProtocolNodeKind::Parallel => (
                "parallel",
                self.parallel_arguments(controls, control, keys, location)?,
            ),
            ProtocolNodeKind::Choice => (
                "choice",
                self.choice_arguments(controls, control, entry, keys, location)?,
            ),
            ProtocolNodeKind::Repeat => (
                "repeat",
                self.repeat_arguments(controls, control, entry, keys, location)?,
            ),
            // Not written yet: refused before any node is built.
            ProtocolNodeKind::Branch
            | ProtocolNodeKind::Case
            | ProtocolNodeKind::Finish
            | ProtocolNodeKind::CompensateTemplate => return Err(unchecked()),
        };
        if control.observe_only() {
            result.1.push(MemberTerm::bound(
                "boundary",
                self.text_literal("observe-only", location)?,
            ));
        }
        Ok(result)
    }

    /// The arguments of the `parallel` `control` (FR-466 "Control layouts"):
    /// the `memory` the source writes, the `branches` sorted by label as
    /// UTF-8 bytes, each with its body's key in `keys`, the `join` Group,
    /// the `joined` labels in ascending order, and the written
    /// `outstanding` rule. An absent optional is the empty Group.
    fn parallel_arguments(
        &mut self,
        controls: &Controls<'_, '_>,
        control: &CheckedControl,
        keys: &BTreeMap<ProtocolNodeId, NodeRef>,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<Vec<MemberTerm>, SemanticCheckRefusal> {
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let protocol = controls.protocol;
        let form = controls
            .index
            .parallels
            .get(&control.node().index())
            .ok_or_else(unchecked)?;
        let mut branches: Vec<(&str, NodeRef)> = Vec::with_capacity(control.children().len());
        for branch in control.children() {
            let branch = protocol
                .checked
                .controls
                .control(*branch)
                .filter(|branch| branch.kind() == ProtocolNodeKind::Branch)
                .ok_or_else(unchecked)?;
            let [body] = branch.children()[..] else {
                return Err(unchecked());
            };
            let body = keys.get(&body).cloned().ok_or_else(unchecked)?;
            branches.push((branch.name(), body));
        }
        branches.sort_by(|left, right| left.0.as_bytes().cmp(right.0.as_bytes()));
        let mut records = Vec::with_capacity(branches.len());
        for (label, body) in branches {
            records.push(TupleMember::Group(GroupTerm::new(vec![
                member("label", self.text_literal(label, location)?),
                member("body", LeafTerm::reference_node(body)),
            ])));
        }
        let mut join = vec![member(
            "policy",
            self.text_literal(join_text(&form.join.value), location)?,
        )];
        match &form.join.value {
            JoinPolicy::All | JoinPolicy::Any => {}
            JoinPolicy::Quorum(count) => join.push(member(
                "count",
                self.integer_literal(Integer::from(*count), location)?,
            )),
            // FR-466 "Control layouts": a reference to the `function` node,
            // keyed before the protocol (FR-093). S3 checked its arity and
            // types: one Boolean parameter per joined label, a Boolean
            // result.
            JoinPolicy::Predicate(_) => {
                let function = controls
                    .index
                    .joins
                    .get(&control.node().index())
                    .and_then(|(_, function)| self.functions.get(function).cloned().flatten())
                    .ok_or_else(unchecked)?;
                join.push(member("predicate", LeafTerm::reference_node(function)));
            }
        }
        let mut joined: Vec<&str> = form
            .labels
            .iter()
            .map(|label| label.name.as_str())
            .collect();
        joined.sort_by(|left, right| left.as_bytes().cmp(right.as_bytes()));
        joined.dedup();
        let joined = joined
            .into_iter()
            .map(|label| self.text_literal(label, location).map(GroupMember::Leaf))
            .collect::<Result<Vec<_>, _>>()?;
        let memory = match &form.memory {
            None => empty_group(),
            Some(memory) => BindingValue::Group(GroupTerm::new(vec![GroupMember::Leaf(
                self.text_literal(memory.value.label(), location)?,
            )])),
        };
        let outstanding = match &form.outstanding {
            None => empty_group(),
            Some(outstanding) => BindingValue::Group(GroupTerm::new(vec![GroupMember::Leaf(
                self.text_literal(outstanding_text(outstanding.value), location)?,
            )])),
        };
        Ok(vec![
            MemberTerm::binding("memory", memory),
            MemberTerm::binding("branches", BindingValue::Tuple(TupleTerm::new(records))),
            MemberTerm::binding("join", BindingValue::Group(GroupTerm::new(join))),
            MemberTerm::binding("joined", BindingValue::Group(GroupTerm::new(joined))),
            MemberTerm::binding("outstanding", outstanding),
        ])
    }

    /// The arguments of the `choice` `control` (FR-466 "Control layouts"):
    /// its owning role, its `visible` entries as a set of nodes, and its
    /// `cases` sorted by label as UTF-8 bytes, each with its guard and its
    /// body's key in `keys`. The entries and guards are lowered over the
    /// binders readable at the choice's entry, so a guard that reads an
    /// entry names that entry's node.
    fn choice_arguments(
        &mut self,
        controls: &Controls<'_, '_>,
        control: &CheckedControl,
        entry: &BTreeSet<usize>,
        keys: &BTreeMap<ProtocolNodeId, NodeRef>,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<Vec<MemberTerm>, SemanticCheckRefusal> {
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let protocol = controls.protocol;
        let form = controls
            .index
            .choices
            .get(&control.node().index())
            .ok_or_else(unchecked)?;
        let checked = controls
            .index
            .checked_choices
            .get(&control.node().index())
            .ok_or_else(unchecked)?;
        let guards = FirstBy::new(checked.cases(), |case| case.name());
        let owner = controls.role(&form.owner.name).ok_or_else(unchecked)?;
        let visible = self.visible_entries(controls, checked.visible(), entry, location)?;
        let mut cases: Vec<(&str, LeafTerm, NodeRef)> =
            Vec::with_capacity(control.children().len());
        for case in control.children() {
            let case = protocol
                .checked
                .controls
                .control(*case)
                .filter(|case| case.kind() == ProtocolNodeKind::Case)
                .ok_or_else(unchecked)?;
            let [body] = case.children()[..] else {
                return Err(unchecked());
            };
            let body = keys.get(&body).cloned().ok_or_else(unchecked)?;
            let guard = guards.get(case.name()).ok_or_else(unchecked)?;
            let guard = self.scoped_body(controls, guard.guard(), entry, location)?;
            cases.push((case.name(), guard, body));
        }
        cases.sort_by(|left, right| left.0.as_bytes().cmp(right.0.as_bytes()));
        let mut records = Vec::with_capacity(cases.len());
        for (label, guard, body) in cases {
            records.push(TupleMember::Group(GroupTerm::new(vec![
                member("label", self.text_literal(label, location)?),
                member("guard", guard),
                member("body", LeafTerm::reference_node(body)),
            ])));
        }
        Ok(vec![
            MemberTerm::bound("owner", LeafTerm::reference(owner)),
            MemberTerm::binding("visible", visible),
            MemberTerm::binding("cases", BindingValue::Tuple(TupleTerm::new(records))),
        ])
    }

    /// The arguments of the `repeat` `control` (FR-466 "Control layouts"):
    /// its owning role, its `visible` entries, the written `maximum`, the
    /// `proof` Group (empty, or `invariant` and `variant`), the `while`
    /// guard, the body's key and the `exhausted` control's key, present
    /// exactly when a maximum is. The entries, guard and proof are lowered
    /// over the binders readable at the repeat's entry; a post-test repeat,
    /// whose guard reads its body's binders, is refused before this.
    fn repeat_arguments(
        &mut self,
        controls: &Controls<'_, '_>,
        control: &CheckedControl,
        entry: &BTreeSet<usize>,
        keys: &BTreeMap<ProtocolNodeId, NodeRef>,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<Vec<MemberTerm>, SemanticCheckRefusal> {
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let protocol = controls.protocol;
        let form = controls
            .index
            .repeats
            .get(&control.node().index())
            .ok_or_else(unchecked)?;
        let checked = controls
            .index
            .checked_repeats
            .get(&control.node().index())
            .ok_or_else(unchecked)?;
        let within = |span: fsl_foundation::Span| {
            control
                .children()
                .iter()
                .copied()
                .find(|child| {
                    protocol
                        .form
                        .declarations
                        .get(child.index())
                        .is_some_and(|declaration| {
                            span.start <= declaration.name.span.start
                                && declaration.name.span.end <= span.end
                        })
                })
                .and_then(|child| keys.get(&child).cloned())
                .ok_or_else(unchecked)
        };
        let body = within(form.body)?;
        let exhausted = match form.exhausted {
            None => empty_group(),
            Some(span) => BindingValue::Group(GroupTerm::references_nodes([within(span)?])),
        };
        let owner = controls.role(&form.owner.name).ok_or_else(unchecked)?;
        let decision_readable = &checked.decision_readable();
        let visible =
            self.visible_entries(controls, checked.visible(), decision_readable, location)?;
        let maximum = match checked.maximum() {
            None => empty_group(),
            Some(max) => BindingValue::Group(GroupTerm::new(vec![GroupMember::Leaf(
                self.integer_literal(Integer::from(max), location)?,
            )])),
        };
        let proof = match &checked.loop_proof() {
            None => Vec::new(),
            Some(proof) => vec![
                member(
                    "invariant",
                    self.scoped_body(controls, proof.invariant(), decision_readable, location)?,
                ),
                member(
                    "variant",
                    self.scoped_body(controls, proof.variant(), decision_readable, location)?,
                ),
            ],
        };
        let guard_readable = if checked.post_test() {
            decision_readable
        } else {
            entry
        };
        let guard = self.scoped_body(controls, checked.guard(), guard_readable, location)?;
        let mut arguments = vec![
            MemberTerm::bound("owner", LeafTerm::reference(owner)),
            MemberTerm::binding("visible", visible),
            MemberTerm::binding("maximum", maximum),
            MemberTerm::binding("proof", BindingValue::Group(GroupTerm::new(proof))),
            MemberTerm::bound("guard", guard),
            MemberTerm::bound("body", LeafTerm::reference_node(body)),
            MemberTerm::binding("exhausted", exhausted),
        ];
        if checked.post_test() {
            arguments.push(MemberTerm::bound(
                "test",
                self.text_literal("post", location)?,
            ));
        }
        Ok(arguments)
    }

    /// A `choice`'s or `repeat`'s `visible` entries as the set of their
    /// nodes (FR-466 "Decision facts"), each lowered over the binder set
    /// established for its checked decision slot. An entry that lowers to no
    /// node, a bare literal, is refused before this.
    fn visible_entries(
        &mut self,
        controls: &Controls<'_, '_>,
        visible: &[CheckedBody],
        entry: &BTreeSet<usize>,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<BindingValue, SemanticCheckRefusal> {
        let mut nodes = Vec::with_capacity(visible.len());
        for body in visible {
            match self.scoped_body(controls, body, entry, location)? {
                LeafTerm::Reference { target } => {
                    let target = target
                        .admitted()
                        .cloned()
                        .ok_or_else(|| fault(location, KeyFault::UnresolvedDraft))?;
                    let expression = if self
                        .graph
                        .nodes
                        .get(&target)
                        .is_some_and(|node| node.content.node_tag == NodeTag::Expression)
                    {
                        target
                    } else {
                        // FR-466's visible set names expression nodes. A
                        // bare binder read lowers to its parameter node, so
                        // give that read the reference-expression carrier
                        // required by the checked-package schema.
                        let semantic_type =
                            self.type_node(body.root().value_type(), body.root().location())?;
                        let expression = self.insert(
                            body.root().location(),
                            NodeTag::Expression,
                            "reference",
                            Some(semantic_type),
                            None,
                            BodyTerm::Leaf(LeafTerm::reference(target)),
                        )?;
                        self.record(
                            expression.clone(),
                            OccurrenceRole::Expression,
                            body.root().location().clone(),
                        )?;
                        expression
                    };
                    nodes.push(expression);
                }
                LeafTerm::Literal { .. } | LeafTerm::DependencyReference { .. } => {
                    return Err(fault(location, KeyFault::UncheckedProtocolFact));
                }
            }
        }
        Ok(BindingValue::Group(GroupTerm::references(sorted(nodes))))
    }

    /// FR-466's relationship records, over the control's readable binders
    /// and its own payload. Reference-valued ends lower to references, so
    /// their JCS order is the order of their target's canonical JSON text.
    fn related_arguments(
        &mut self,
        controls: &Controls<'_, '_>,
        node: ProtocolNodeId,
        entry: &BTreeSet<usize>,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<MemberTerm, SemanticCheckRefusal> {
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let mut readable = entry.clone();
        if let Some(own) = controls.own.get(&node) {
            readable.insert(own.slot);
        }
        let mut records = Vec::new();
        for (source_ordinal, related) in controls
            .index
            .related
            .get(&node.index())
            .into_iter()
            .flatten()
            .enumerate()
        {
            let relationship = controls
                .protocol
                .checked
                .relationships
                .get(related.relationship)
                .ok_or_else(unchecked)?;
            let relationship = self.model_node(relationship.key(), location)?;
            let from = self.scoped_body(controls, &related.ends[0], &readable, location)?;
            let to = self.scoped_body(controls, &related.ends[1], &readable, location)?;
            let exact = self.exact();
            let canonical = |term: &LeafTerm| {
                let LeafTerm::Reference { target } = term else {
                    return Err(unchecked());
                };
                let target = target.admitted().ok_or_else(unchecked)?;
                fsl_foundation::node_wire::node_key_to_text(target, exact.bounds(), exact.storage())
                    .map_err(super::super::stopped(location))
            };
            let order = (relationship.clone(), canonical(&from)?, canonical(&to)?);
            let ends = related.ends.each_ref().map(|end| end.root().location());
            records.push((
                order,
                TupleMember::Group(GroupTerm::new(vec![
                    member("relationship", LeafTerm::reference(relationship)),
                    member("from", from),
                    member("to", to),
                ])),
                ends,
                source_ordinal,
            ));
        }
        records.sort_by(|left, right| related_order(&left.0, &right.0));
        // Each end is named by its record's position in the emitted array;
        // a record that collapses into an equal one takes that one's
        // position (FSpec FR-322-AC-388).
        let path = &controls
            .protocol
            .checked
            .controls
            .control(node)
            .ok_or_else(unchecked)?
            .path();
        let protocol = &controls.protocol.form.name.name;
        let mut position = 0;
        let mut canonical_positions = vec![0; records.len()];
        for (index, (order, _, ends, source_ordinal)) in records.iter().enumerate() {
            if index > 0
                && records
                    .get(index - 1)
                    .is_some_and(|(held, _, _, _)| related_order(held, order).is_ne())
            {
                position += 1;
            }
            let authored = canonical_positions
                .get_mut(*source_ordinal)
                .ok_or_else(unchecked)?;
            *authored = position;
            for (end, side) in ends.iter().zip([RelatedSide::From, RelatedSide::To]) {
                self.related_renames.push((
                    (*end).clone(),
                    protocol_site(protocol, ProtocolSite::RelatedEnd(path, position, side)),
                ));
            }
        }
        if !canonical_positions.is_empty() {
            let key = (protocol.clone(), node);
            if self
                .related_canonical_positions
                .get(&key)
                .is_some_and(|held| held != &canonical_positions)
            {
                return Err(unchecked());
            }
            self.related_canonical_positions
                .insert(key, canonical_positions);
        }
        records.dedup_by(|left, right| related_order(&left.0, &right.0).is_eq());
        Ok(MemberTerm::binding(
            "related",
            BindingValue::Tuple(TupleTerm::new(
                records
                    .into_iter()
                    .map(|(_, record, _, _)| record)
                    .collect(),
            )),
        ))
    }

    /// `body`, lowered over the binders readable at a control's entry
    /// `entry`.
    fn scoped_body(
        &mut self,
        controls: &Controls<'_, '_>,
        body: &CheckedBody,
        entry: &BTreeSet<usize>,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let scope = entry
            .iter()
            .map(|slot| controls.binders.get(slot).cloned().ok_or_else(unchecked))
            .collect::<Result<Vec<_>, _>>()?;
        let mut binders = Binders::new(&controls.slot_names, &scope);
        self.expression(body.root(), &mut binders)
    }

    /// The constraint or condition of the control `node`, lowered over the
    /// binders readable at its entry `entry`, and its own binder when
    /// `own`.
    fn control_body(
        &mut self,
        controls: &Controls<'_, '_>,
        node: ProtocolNodeId,
        entry: &BTreeSet<usize>,
        own: bool,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let body = controls.bodies.get(&node).ok_or_else(unchecked)?;
        let mut scope = entry
            .iter()
            .map(|slot| controls.binders.get(slot).cloned().ok_or_else(unchecked))
            .collect::<Result<Vec<_>, _>>()?;
        if own {
            scope.push(controls.own.get(&node).cloned().ok_or_else(unchecked)?);
        }
        let slot_names = checked_slot_names(body.slot_names(), &controls.slot_names, location)?;
        let mut binders = Binders::new(slot_names, &scope);
        self.expression(body.body().root(), &mut binders)
    }
}

/// The order of two `related` records: by relationship node, then by the
/// canonical spellings of their `from` and `to` ends.
fn related_order(
    left: &(NodeKey, NodeWireText, NodeWireText),
    right: &(NodeKey, NodeWireText, NodeWireText),
) -> std::cmp::Ordering {
    left.0
        .cmp(&right.0)
        .then_with(|| left.1.as_str().cmp(right.1.as_str()))
        .then_with(|| left.2.as_str().cmp(right.2.as_str()))
}

fn sorted_node_refs(nodes: impl IntoIterator<Item = NodeRef>) -> Vec<NodeRef> {
    let mut nodes: Vec<_> = nodes.into_iter().collect();
    nodes.sort();
    nodes.dedup();
    nodes
}

/// Each control's declaration path (FR-464 "Control tree"): the root's is
/// `P`, `run` and its name, and every other control's is its holder's
/// followed by its own name. A `branch` or a `case` is no node: its body's
/// holder is the `parallel` or `choice` that holds it.
fn control_declarations(
    protocol: &str,
    tree: &CheckedControlTree,
) -> BTreeMap<ProtocolNodeId, Vec<String>> {
    let mut holder: BTreeMap<ProtocolNodeId, Vec<String>> = BTreeMap::new();
    let mut declarations = BTreeMap::new();
    for (index, control) in tree.controls().iter().enumerate() {
        let base = match holder.remove(&control.node()) {
            Some(base) => base,
            None if index == 0 => vec![protocol.to_owned(), "run".to_owned()],
            None => continue,
        };
        let mut own = base.clone();
        own.push(control.name().to_owned());
        let held = if matches!(
            control.kind(),
            ProtocolNodeKind::Branch | ProtocolNodeKind::Case
        ) {
            base
        } else {
            own.clone()
        };
        for child in control.children() {
            holder.insert(*child, held.clone());
        }
        declarations.insert(control.node(), own);
    }
    declarations
}

/// A join's `policy` text (FR-466 "Control layouts").
fn join_text(policy: &JoinPolicy) -> &'static str {
    match policy {
        JoinPolicy::All => "all",
        JoinPolicy::Any => "any",
        JoinPolicy::Quorum(_) => "quorum",
        JoinPolicy::Predicate(_) => "predicate",
    }
}

/// A `parallel`'s `outstanding` text.
const fn outstanding_text(outstanding: Outstanding) -> &'static str {
    match outstanding {
        Outstanding::Continue => "continue",
        Outstanding::Cancel => "cancel",
    }
}

/// The three controls an `await` holds.
struct AwaitParts {
    event: ProtocolNodeId,
    then: ProtocolNodeId,
    timeout: ProtocolNodeId,
}

impl AwaitParts {
    /// The awaited event, `then` and `timeout` controls of `control`, told
    /// apart by the spans S2 records for them.
    fn of(
        protocol: &fsl_forms::ProtocolDeclarationForm,
        form: &AwaitForm,
        control: &CheckedControl,
    ) -> Option<Self> {
        let mut event = None;
        let mut then = None;
        let mut timeout = None;
        for &child in control.children() {
            let span = protocol.declarations.get(child.index())?.name.span;
            if span == form.matched.span {
                event = Some(child);
            } else if form.then.start <= span.start && span.end <= form.then.end {
                then = Some(child);
            } else if form.timeout.start <= span.start && span.end <= form.timeout.end {
                timeout = Some(child);
            }
        }
        Some(Self {
            event: event?,
            then: then?,
            timeout: timeout?,
        })
    }
}

impl Controls<'_, '_> {
    /// The index of the compensation template the event or `await` `node` is anchored
    /// at, if its anchor is a template rather than a control.
    #[implements("FR-1048-AC-2")]
    fn template_of(&self, node: ProtocolNodeId) -> Option<usize> {
        let target = self.anchored.get(&node)?;
        let declaration = self.protocol.form.declarations.get(target.index())?;
        if declaration.kind != ProtocolNodeKind::CompensateTemplate {
            return None;
        }
        self.index
            .templates
            .get(declaration.name.name.as_str())
            .map(|(index, _)| index)
    }

    /// The node of the role named `name`.
    fn role(&self, name: &str) -> Option<NodeKey> {
        self.index.roles.get(name).map(|(_, key)| key.clone())
    }

    /// The controls of the tree in an order that keys each after every node
    /// it names: its children, and the control it is anchored at (for a
    /// compensation anchor, the template's forward effect and commit
    /// control). A cycle is
    /// a fact S3 refused (FSpec FR-464 "Derived causal relation").
    #[implements("FR-1048-AC-2")]
    fn build_order(&self) -> Result<Vec<ProtocolNodeId>, SemanticCheckRefusal> {
        let tree = &self.protocol.checked.controls;
        let unchecked = || fault(&self.protocol.location(), KeyFault::UncheckedProtocolFact);
        let root = tree.root().ok_or_else(unchecked)?;
        let mut order = Vec::with_capacity(tree.controls().len());
        // `false`: its names are being keyed; `true`: it is keyed.
        let mut state: BTreeMap<ProtocolNodeId, bool> = BTreeMap::new();
        let mut stack = vec![(root.node(), false)];
        while let Some((node, expanded)) = stack.pop() {
            if expanded {
                state.insert(node, true);
                order.push(node);
                continue;
            }
            match state.get(&node) {
                Some(true) => continue,
                Some(false) => return Err(unchecked()),
                None => {}
            }
            state.insert(node, false);
            stack.push((node, true));
            let control = tree.control(node).ok_or_else(unchecked)?;
            let mut names: Vec<ProtocolNodeId> = control.children().to_vec();
            match self.template_of(node) {
                // A compensation anchor is keyed from its forward effect and
                // its commit control (FSpec FR-466 "Compensation templates").
                Some(index) => {
                    let template = self
                        .protocol
                        .checked
                        .obligations
                        .compensations()
                        .get(index)
                        .ok_or_else(unchecked)?;
                    names.push(template.effect());
                    if let CheckedCommit::Node(commit) = template.commit() {
                        names.push(commit);
                    }
                }
                None => names.extend(self.anchored.get(&node).copied()),
            }
            for name in names.into_iter().rev() {
                if tree.control(name).is_none() {
                    return Err(unchecked());
                }
                match state.get(&name) {
                    Some(true) => {}
                    Some(false) => return Err(unchecked()),
                    None => stack.push((name, false)),
                }
            }
        }
        Ok(order)
    }
}
