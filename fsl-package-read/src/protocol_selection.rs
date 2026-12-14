// SPDX-License-Identifier: AGPL-3.0-or-later
//! The single FR-390 protocol-slot selector owned by the admitted package view.
use crate::CheckedPackage;
use alloc::{borrow::ToOwned, string::String, vec, vec::Vec};
use filament_checked::model::protocol::{
    CaptureOwner, CheckedActivation, CheckedLifetime, CheckedOrdering, CheckedProtocol,
    CheckedRetry, CheckedSlots, CheckedTerminalMember, ProtocolNodeId,
};
use filament_checked::CheckedBody;
use filament_contract_model::{CheckedOccurrenceRole, ExpressionForm};
use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::catalog::InternalFault;
use fsl_semantics::check::{protocol_site, ProtocolSite, RelatedSide};

/// Every checked expression body that is a protocol slot (FR-383's site-name
/// registry). A `repeat`'s loop proof is not a slot (FR-390).
#[doc(hidden)]
pub fn slot_bodies(protocol: &CheckedProtocol) -> Vec<&CheckedBody> {
    let mut bodies = Vec::new();
    if let CheckedActivation::OnEach {
        guard: Some(guard), ..
    } = protocol.obligations().activation()
    {
        bodies.push(guard);
    }
    bodies.extend(
        protocol
            .obligations()
            .captures()
            .iter()
            .map(|capture| capture.initializer()),
    );
    for compensation in protocol.obligations().compensations() {
        bodies.push(compensation.guard());
        bodies.push(compensation.retry().relation());
        bodies.push(compensation.recover().predicate());
    }
    bodies.extend(protocol.slots().bodies().iter().map(|body| body.body()));
    for choice in protocol.slots().choices() {
        bodies.extend(choice.visible());
        bodies.extend(choice.cases().iter().map(|case| case.guard()));
    }
    for repeat in protocol.slots().repeats() {
        bodies.extend(repeat.visible());
        bodies.push(repeat.guard());
    }
    for related in protocol.slots().related() {
        bodies.extend(related.ends());
    }
    if let CheckedTerminalMember::When { predicate, .. } = protocol.terminal() {
        bodies.push(predicate);
    }
    for role in protocol.slots().replicated_roles() {
        if let CheckedLifetime::Until { predicate, .. } = role.lifetime() {
            bodies.push(predicate);
        }
    }
    for channel in protocol.channels() {
        if let CheckedOrdering::Fifo(fifo) = channel.ordering() {
            bodies.push(fifo.key());
        }
    }
    bodies
}

#[derive(Clone, Debug)]
pub(crate) struct FrameSlot {
    pub(crate) name: String,
    pub(crate) level: usize,
    pub(crate) value_type: ValueType,
    pub(crate) node: Option<NodeKey>,
}

pub(crate) struct Selected<'a> {
    pub(crate) body: &'a CheckedBody,
    pub(crate) frame: Vec<FrameSlot>,
    pub(crate) root_node: NodeKey,
}

#[derive(Clone, Copy)]
enum Node<'a> {
    Clause,
    Role(&'a str),
    Channel(&'a str),
    Compensation(usize),
    Terminal,
    Run(ProtocolNodeId),
}
fn missing_node(key: NodeKey) -> SlotSelectionFailure {
    SlotSelectionFailure::MissingNode(key)
}

fn malformed_node(key: NodeKey) -> SlotSelectionFailure {
    SlotSelectionFailure::MalformedNode(key)
}

fn missing_member(member: &str, index: Option<usize>) -> SlotSelectionFailure {
    SlotSelectionFailure::MissingMember {
        name: member.to_owned(),
        index,
    }
}

fn identify<'a>(
    package: &'a CheckedPackage,
    key: NodeKey,
    member: &str,
    index: Option<usize>,
) -> Result<(&'a CheckedProtocol, Node<'a>), SlotSelectionFailure> {
    let graph = package.checker_record();
    let Some(wire) = graph.semantic_graph().node(key.clone()) else {
        return Err(missing_node(key));
    };
    if wire.node_tag() != fsl_semantics::check::NodeTag::Protocol {
        return Err(malformed_node(key));
    }
    for protocol in graph.checked().protocols() {
        let Some(keys) = graph.checked().protocol_node_keys(protocol.name()) else {
            continue;
        };
        if keys.clause() == Some(&key) {
            return Ok((protocol, Node::Clause));
        }
        if let Some((name, _)) = keys
            .roles()
            .iter()
            .find(|(_, candidate)| **candidate == key)
        {
            return Ok((protocol, Node::Role(name)));
        }
        if let Some((name, _)) = keys
            .channels()
            .iter()
            .find(|(_, candidate)| **candidate == key)
        {
            return Ok((protocol, Node::Channel(name)));
        }
        // The keys map is keyed by the checked template's own index, so the
        // node's template is read from its identity, not from a position.
        if let Some((index, _)) = keys
            .compensations()
            .iter()
            .find(|(_, candidate)| **candidate == key)
        {
            return Ok((protocol, Node::Compensation(*index)));
        }
        if keys.terminal() == Some(&key) {
            return Ok((protocol, Node::Terminal));
        }
        if let Some((node, _)) = keys
            .nodes()
            .iter()
            .find(|(_, candidate)| **candidate == key)
        {
            return Ok((protocol, Node::Run(*node)));
        }
    }
    // A protocol-tagged node outside the checked protocol member table has
    // no FR-390 expression member.
    Err(missing_member(member, index))
}

fn member_is_indexed(protocol: &CheckedProtocol, node: Node<'_>, member: &str) -> bool {
    match node {
        Node::Clause => member == "captures",
        Node::Compensation(_) => matches!(member, "registration_captures" | "activation_captures"),
        Node::Run(node) => matches!(
            (
                protocol
                    .controls()
                    .control(node)
                    .map(|control| control.kind().label()),
                member
            ),
            (Some("choice"), "cases.guard" | "visible")
                | (Some("repeat"), "visible")
                | (
                    Some("send" | "receive" | "attempt" | "effect" | "event"),
                    "related.from" | "related.to"
                )
        ),
        Node::Role(_) | Node::Channel(_) | Node::Terminal => false,
    }
}

fn checked_slots(slots: &CheckedSlots) -> Vec<FrameSlot> {
    slots
        .scopes()
        .binders()
        .iter()
        .enumerate()
        .map(|(level, binder)| FrameSlot {
            name: binder.name().to_owned(),
            level,
            value_type: binder.value_type().clone(),
            node: None,
        })
        .collect()
}

fn capture_entries(protocol: &CheckedProtocol, indexes: &[usize]) -> Vec<FrameSlot> {
    indexes
        .iter()
        .filter_map(|index| protocol.obligations().captures().get(*index))
        .map(|capture| FrameSlot {
            name: capture.name().to_owned(),
            level: 0, // The enclosing protocol's checked parameter key supplies the canonical level.
            value_type: capture.declared_type().clone(),
            node: None,
        })
        .collect()
}

fn protocol_captures(protocol: &CheckedProtocol) -> Vec<FrameSlot> {
    protocol
        .obligations()
        .captures()
        .iter()
        .filter(|capture| capture.owner() == CaptureOwner::Protocol)
        .map(|capture| FrameSlot {
            name: capture.name().to_owned(),
            level: 0,
            value_type: capture.declared_type().clone(),
            node: None,
        })
        .collect()
}

fn protocol_input(protocol: &CheckedProtocol) -> Vec<FrameSlot> {
    protocol
        .slots()
        .scopes()
        .binders()
        .first()
        .map(|binder| {
            vec![FrameSlot {
                name: binder.name().to_owned(),
                level: 0,
                value_type: binder.value_type().clone(),
                node: None,
            }]
        })
        .unwrap_or_default()
}

fn activation_binder(protocol: &CheckedProtocol) -> Vec<FrameSlot> {
    match protocol.obligations().activation() {
        CheckedActivation::Origin => Vec::new(),
        CheckedActivation::OnEach {
            binder,
            record_type,
            ..
        } => vec![FrameSlot {
            name: binder.clone(),
            level: 1,
            value_type: (**record_type).clone(),
            node: None,
        }],
    }
}

fn compensation_frame(
    _protocol: &CheckedProtocol,
    _index: usize,
    names: Vec<(String, ValueType)>,
) -> Vec<FrameSlot> {
    names
        .into_iter()
        .enumerate()
        .map(|(level, (name, value_type))| FrameSlot {
            level,
            name,
            value_type,
            node: None,
        })
        .collect()
}

fn compensation_retry(compensation: &CheckedRetry) -> Vec<(String, ValueType)> {
    vec![
        (
            compensation.earlier().name().to_owned(),
            compensation.earlier().value_type().clone(),
        ),
        (
            compensation.later().name().to_owned(),
            compensation.later().value_type().clone(),
        ),
    ]
}

/// `#[string_edge]`: the member names and checked control labels are the
/// protocol slot's declared discriminator vocabulary (FR-390), not values
/// decoded from arbitrary text.
#[ix_trace_rs::string_edge]
fn run_body<'a>(
    protocol: &'a CheckedProtocol,
    node: ProtocolNodeId,
    member: &str,
    index: Option<usize>,
) -> Option<(&'a CheckedBody, Vec<FrameSlot>)> {
    let slots = checked_slots(protocol.slots());
    if protocol.finish().is_some_and(|(finish, _)| finish == node) {
        if member != "constraint" {
            return None;
        }
        return Some((
            protocol
                .slots()
                .bodies()
                .iter()
                .find(|body| body.node() == node)?
                .body(),
            slots,
        ));
    }
    let kind = protocol.controls().control(node)?.kind().label();
    match (kind, member) {
        ("choice" | "repeat", "visible") => {
            let index = index?;
            let body = match kind {
                "choice" => protocol
                    .slots()
                    .choices()
                    .iter()
                    .find(|choice| choice.node() == node)?
                    .visible()
                    .get(index)?,
                "repeat" => protocol
                    .slots()
                    .repeats()
                    .iter()
                    .find(|repeat| repeat.node() == node)?
                    .visible()
                    .get(index)?,
                _ => return None,
            };
            Some((body, slots))
        }
        ("choice", "cases.guard") => {
            let mut cases = protocol
                .slots()
                .choices()
                .iter()
                .find(|choice| choice.node() == node)?
                .cases()
                .iter()
                .collect::<Vec<_>>();
            cases.sort_by(|left, right| left.name().as_bytes().cmp(right.name().as_bytes()));
            let case = *cases.get(index?)?;
            Some((case.guard(), slots))
        }
        ("repeat", "guard") => Some((
            protocol
                .slots()
                .repeats()
                .iter()
                .find(|repeat| repeat.node() == node)?
                .guard(),
            slots,
        )),
        ("check", "condition") => Some((
            protocol
                .slots()
                .bodies()
                .iter()
                .find(|body| body.node() == node)?
                .body(),
            slots,
        )),
        ("send" | "receive" | "attempt" | "effect" | "event" | "commit", "constraint") => Some((
            protocol
                .slots()
                .bodies()
                .iter()
                .find(|body| body.node() == node)?
                .body(),
            slots,
        )),
        ("send" | "receive" | "attempt" | "effect" | "event", "related.from" | "related.to") => {
            // The emitted records are canonically sorted and deduplicated, and
            // an end is named by its record's position in that array, so the
            // checked expression is the one located under that name; source
            // declaration order is not a slot index (FSpec FR-322-AC-388).
            let side = if member == "related.from" {
                RelatedSide::From
            } else {
                RelatedSide::To
            };
            let site = protocol_site(
                protocol.name(),
                ProtocolSite::RelatedEnd(protocol.controls().control(node)?.path(), index?, side),
            );
            let body = protocol
                .slots()
                .related()
                .iter()
                .filter(|related| related.node() == node)
                .flat_map(|related| related.ends())
                .find(|body| {
                    matches!(
                        &body.root().location().origin,
                        filament_semantic_value::location::ExpressionOwner::TypeDeclaration { name }
                            if *name == site
                    )
                })?;
            Some((body, slots))
        }
        _ => None,
    }
}

/// `#[string_edge]`: dispatches the caller's exact FR-390 member key against
/// the checked protocol member and slot table.
#[ix_trace_rs::string_edge]
pub(crate) fn select<'a>(
    package: &'a CheckedPackage,
    slot: &ProtocolSlotDescriptor,
) -> Result<Selected<'a>, SlotSelectionFailure> {
    let (protocol, node) = identify(package, slot.node().clone(), &slot.member(), slot.index())?;
    let absent = || missing_member(&slot.member(), slot.index());
    let indexed = member_is_indexed(protocol, node, slot.member());
    if indexed != slot.index().is_some() {
        return Err(absent());
    }
    let (body, frame) = match node {
        Node::Clause => match slot.member() {
            "activation.guard" => {
                let CheckedActivation::OnEach {
                    guard: Some(body),
                    binder,
                    record_type,
                    ..
                } = protocol.obligations().activation()
                else {
                    return Err(absent());
                };
                let over = protocol
                    .slots()
                    .scopes()
                    .binders()
                    .first()
                    .ok_or_else(absent)?;
                (
                    body,
                    vec![
                        FrameSlot {
                            name: binder.clone(),
                            level: 0,
                            value_type: (**record_type).clone(),
                            node: None,
                        },
                        FrameSlot {
                            name: over.name().to_owned(),
                            level: 1,
                            value_type: over.value_type().clone(),
                            node: None,
                        },
                    ],
                )
            }
            "captures" => {
                let source_index = slot.index().ok_or_else(absent)?;
                let capture = protocol
                    .obligations()
                    .captures()
                    .iter()
                    .filter(|capture| capture.owner() == CaptureOwner::Protocol)
                    .nth(source_index)
                    .ok_or_else(absent)?;
                // A capture reads only the binders before it: the input, the
                // activation binder and the earlier captures, in the checker's
                // order. Its own binder and later ones are out of scope, so
                // their frame positions belong to the initializer's own
                // query, `let` or aggregate binders. Counted, not found by
                // name: a capture may share a name with a root binder.
                let stage = protocol_input(protocol)
                    .len()
                    .saturating_add(activation_binder(protocol).len())
                    .saturating_add(source_index);
                let mut frame = checked_slots(protocol.slots());
                frame.truncate(stage);
                (capture.initializer(), frame)
            }
            _ => return Err(absent()),
        },
        Node::Role(name) if slot.member() == "replication.until" && slot.index().is_none() => {
            let role = protocol
                .roles()
                .iter()
                .find(|role| role.name() == name)
                .ok_or_else(absent)?;
            let checked = protocol
                .slots()
                .replicated_roles()
                .iter()
                .find(|role| {
                    role.role()
                        == protocol
                            .roles()
                            .iter()
                            .position(|candidate| candidate.name() == name)
                            .unwrap_or(usize::MAX)
                })
                .ok_or_else(absent)?;
            let CheckedLifetime::Until {
                predicate: body, ..
            } = checked.lifetime()
            else {
                return Err(absent());
            };
            let mut frame = protocol_input(protocol);
            frame.extend(activation_binder(protocol));
            frame.extend(protocol_captures(protocol));
            frame.push(FrameSlot {
                name: role.name().to_owned(),
                level: frame.len(),
                value_type: filament_exact::ValueType::Reference(
                    role.context().cloned().ok_or_else(absent)?,
                ),
                node: None,
            });
            for (level, source) in frame.iter_mut().enumerate() {
                source.level = level;
            }
            (body, frame)
        }
        Node::Channel(name) if slot.member() == "ordering.key" && slot.index().is_none() => {
            let channel = protocol
                .channels()
                .iter()
                .find(|channel| channel.name() == name)
                .ok_or_else(absent)?;
            let CheckedOrdering::Fifo(fifo) = channel.ordering() else {
                return Err(absent());
            };
            (
                fifo.key(),
                vec![FrameSlot {
                    name: fifo.binder().to_owned(),
                    level: 0,
                    value_type: fifo.value_type().clone(),
                    node: None,
                }],
            )
        }
        Node::Compensation(index) => {
            let compensation = protocol
                .obligations()
                .compensations()
                .get(index)
                .ok_or_else(absent)?;
            match slot.member() {
                "registration_captures" => {
                    let capture_index = slot.index().ok_or_else(absent)?;
                    let capture = protocol
                        .obligations()
                        .captures()
                        .get(
                            *compensation
                                .registration_captures()
                                .get(capture_index)
                                .ok_or_else(absent)?,
                        )
                        .ok_or_else(absent)?;
                    let mut frame = Vec::new();
                    frame.push((
                        compensation.forward().name().to_owned(),
                        compensation.forward().value_type().clone(),
                    ));
                    frame.extend(
                        protocol_input(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        activation_binder(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        protocol_captures(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        capture_entries(
                            protocol,
                            &compensation.registration_captures()[..capture_index],
                        )
                        .into_iter()
                        .map(|source| (source.name, source.value_type)),
                    );
                    (
                        capture.initializer(),
                        compensation_frame(protocol, index, frame),
                    )
                }
                "trigger.guard" if slot.index().is_none() => {
                    let mut frame = vec![(
                        compensation.trigger().name().to_owned(),
                        compensation.trigger().value_type().clone(),
                    )];
                    frame.extend(
                        protocol_captures(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        capture_entries(protocol, compensation.registration_captures())
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        protocol_input(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    (
                        compensation.guard(),
                        compensation_frame(protocol, index, frame),
                    )
                }
                "activation_captures" => {
                    let capture_index = slot.index().ok_or_else(absent)?;
                    let capture = protocol
                        .obligations()
                        .captures()
                        .get(
                            *compensation
                                .activation_captures()
                                .get(capture_index)
                                .ok_or_else(absent)?,
                        )
                        .ok_or_else(absent)?;
                    let mut frame = vec![(
                        compensation.trigger().name().to_owned(),
                        compensation.trigger().value_type().clone(),
                    )];
                    frame.extend(
                        protocol_input(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        protocol_captures(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        capture_entries(protocol, compensation.registration_captures())
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        capture_entries(
                            protocol,
                            &compensation.activation_captures()[..capture_index],
                        )
                        .into_iter()
                        .map(|source| (source.name, source.value_type)),
                    );
                    (
                        capture.initializer(),
                        compensation_frame(protocol, index, frame),
                    )
                }
                "retry.relation" if slot.index().is_none() => {
                    let mut frame = compensation_retry(compensation.retry());
                    frame.extend(
                        protocol_captures(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        capture_entries(protocol, compensation.registration_captures())
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        capture_entries(protocol, compensation.activation_captures())
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    (
                        compensation.retry().relation(),
                        compensation_frame(protocol, index, frame),
                    )
                }
                "recovery.predicate" if slot.index().is_none() => {
                    let mut frame = vec![(
                        compensation.recover().binder().name().to_owned(),
                        compensation.recover().binder().value_type().clone(),
                    )];
                    frame.extend(
                        protocol_captures(protocol)
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        capture_entries(protocol, compensation.registration_captures())
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    frame.extend(
                        capture_entries(protocol, compensation.activation_captures())
                            .into_iter()
                            .map(|source| (source.name, source.value_type)),
                    );
                    (
                        compensation.recover().predicate(),
                        compensation_frame(protocol, index, frame),
                    )
                }
                _ => return Err(absent()),
            }
        }
        Node::Terminal if slot.member() == "condition" && slot.index().is_none() => {
            let CheckedTerminalMember::When {
                predicate: body, ..
            } = protocol.terminal()
            else {
                return Err(absent());
            };
            (body, checked_slots(protocol.slots()))
        }
        Node::Terminal => return Err(absent()),
        Node::Role(_) | Node::Channel(_) => return Err(absent()),
        Node::Run(node) => {
            let Some((body, frame)) = run_body(protocol, node, &slot.member(), slot.index()) else {
                return Err(absent());
            };
            (body, frame)
        }
    };
    let mut frame = frame;
    if let Some(keys) = package.checked().protocol_node_keys(protocol.name()) {
        let location = body.root().location();
        let expression = keys
            .expressions()
            .iter()
            .find(|expression| expression.location() == location);
        for source in &mut frame {
            let binder = expression
                .and_then(|expression| expression.binders().get(source.level))
                .filter(|binder| binder.name() == source.name);
            source.node = binder.map(|binder| binder.node().clone());
            if let Some(binder) = binder {
                source.level = keys
                    .binders()
                    .iter()
                    .find(|keyed| keyed.node() == binder.node())
                    .map(|keyed| keyed.level())
                    .ok_or_else(|| {
                        SlotSelectionFailure::Fault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "FR-390",
                                "checked-protocol-source-has-a-canonical-binder-level",
                            ),
                        )
                    })?;
            }
        }
    }
    let root_node = root_node(package, body).ok_or_else(|| {
        SlotSelectionFailure::Fault(InternalFault::new(
            "FR-390",
            "selected-protocol-expression-has-a-keyed-root",
        ))
    })?;
    Ok(Selected {
        body,
        frame,
        root_node,
    })
}

/// The structural node a slot expression's root was lowered to.
pub(crate) fn root_node(package: &CheckedPackage, body: &CheckedBody) -> Option<NodeKey> {
    let root_location = body.root().location();
    let required_form = match body.root().kind() {
        filament_checked::node::NodeKind::Attribute { .. } => Some(ExpressionForm::Query),
        _ => None,
    };
    package
        .checker_record()
        .occurrences()
        .find_map(|(key, origin, location)| {
            let form_matches = required_form.is_none_or(|required| {
                package
                    .checker_record()
                    .semantic_graph()
                    .node(key.clone())
                    .is_some_and(|node| node.semantic_form() == required.as_wire())
            });
            (CheckedOccurrenceRole::from_wire(origin.role().as_str())
                == Some(CheckedOccurrenceRole::Expression)
                && location == root_location
                && form_matches)
                .then(|| key.clone())
        })
}

/// The type-declaration origin name (FR-383's site name) a slot expression
/// is located under, which keys its `protocol_locations` rows.
#[cfg(feature = "std")]
pub(crate) fn slot_origin(body: &CheckedBody) -> Option<&str> {
    match &body.root().location().origin {
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration { name } => Some(name),
        _ => None,
    }
}

/// Plain-data request for one protocol expression member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolSlotDescriptor {
    node: NodeKey,
    member: String,
    index: Option<usize>,
}

impl ProtocolSlotDescriptor {
    /// Construct a selector request; validity is checked by the evaluation view.
    pub fn new(node: NodeKey, member: impl Into<String>, index: Option<usize>) -> Self {
        Self {
            node,
            member: member.into(),
            index,
        }
    }

    /// The requested protocol node identity.
    #[cfg(not(feature = "test-support"))]
    pub(crate) fn node(&self) -> &NodeKey {
        &self.node
    }
    /// The requested protocol node identity.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn node(&self) -> &NodeKey {
        &self.node
    }
    /// The exact requested protocol member.
    pub(crate) fn member(&self) -> &str {
        &self.member
    }
    /// The requested list position, when the member is indexed.
    pub(crate) fn index(&self) -> Option<usize> {
        self.index
    }
}

/// Why a view could not select the requested checked expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SlotSelectionFailure {
    /// The requested node does not exist in the source package.
    MissingNode(NodeKey),
    /// The requested node exists but is not a protocol node.
    MalformedNode(NodeKey),
    /// The member or list position is absent.
    MissingMember { name: String, index: Option<usize> },
    /// A checked-package invariant failed during selection.
    Fault(InternalFault),
}
