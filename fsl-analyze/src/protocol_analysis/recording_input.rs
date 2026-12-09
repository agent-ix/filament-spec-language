// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recording facts retain either source bodies or admitted package slots.

use std::collections::BTreeMap;

use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::NodeKey;
use fsl_eval::simulation::model::ModelCheckInput;
use fsl_eval::simulation::protocol::{
    PackageProgramRefusal, PackageProtocolProgram, ResolvedMemory,
};
use fsl_eval::value::ProtocolSlot;
use fsl_package::protocol_view::{self, ControlBody, ControlOperation};
use fsl_semantics::check::{self};
use filament_checked::model::protocol::{CheckedControl, CheckedControlTree};
use filament_checked::CheckedBody;

use super::obligation_order::{Member, NodeSubject};
use super::recording::RecordingRefusal;
use ix_trace_rs::implements;

pub(super) enum Body<'a> {
    Source(&'a CheckedBody),
    Package(ProtocolSlot),
}

impl<'a> From<&'a CheckedBody> for Body<'a> {
    fn from(body: &'a CheckedBody) -> Self {
        Self::Source(body)
    }
}

impl<'a> From<&Body<'a>> for Body<'a> {
    fn from(body: &Body<'a>) -> Self {
        match body {
            Body::Source(body) => Self::Source(body),
            Body::Package(slot) => Self::Package(slot.clone()),
        }
    }
}

pub(super) struct NodeBody<'a> {
    pub node: ProtocolNodeId,
    pub body: Body<'a>,
}

pub(super) struct Case<'a> {
    pub name: String,
    pub guard: Body<'a>,
}

pub(super) struct Choice<'a> {
    pub node: ProtocolNodeId,
    pub cases: Vec<Case<'a>>,
}

pub(super) struct Slots<'a> {
    pub bodies: Vec<NodeBody<'a>>,
    pub choices: Vec<Choice<'a>>,
    pub repeats: Vec<Repeat<'a>>,
    pub binders: Vec<check::CheckedSlotBinder>,
    pub package_binders: Vec<fsl_package::CheckedNodeId>,
}

/// Original source metadata or a projection of the original package loop table.
pub(super) enum Repeat<'a> {
    Source(&'a check::CheckedRepeat),
    Package {
        node: ProtocolNodeId,
        maximum: Option<u64>,
    },
}

impl Repeat<'_> {
    #[implements("FR-895-AC-1", "FR-990-AC-12")]
    pub(super) fn node(&self) -> ProtocolNodeId {
        match self {
            Self::Source(repeat) => repeat.node,
            Self::Package { node, .. } => *node,
        }
    }

    #[implements("FR-895-AC-1", "FR-990-AC-12")]
    pub(super) fn maximum(&self) -> Option<u64> {
        match self {
            Self::Source(repeat) => repeat.max,
            Self::Package { maximum, .. } => *maximum,
        }
    }
}

pub(super) enum Ordering<'a> {
    Unordered,
    Fifo {
        binder: check::CheckedBinder,
        key: Body<'a>,
    },
    PackageFifo {
        binder: fsl_package::CheckedNodeId,
        key: ProtocolSlot,
    },
}

pub(super) struct Channel<'a> {
    pub name: String,
    pub ordering: Ordering<'a>,
    pub delivery: filament_semantic_value::protocol::ChannelDelivery,
    pub capacity: filament_semantic_value::protocol::ChannelCapacity,
    pub overflow: filament_semantic_value::protocol::ChannelOverflow,
}

pub(super) struct Role {
    pub name: String,
    pub replicated: bool,
}

pub(super) struct Obligations<'a> {
    pub compensations: Vec<Compensation<'a>>,
    pub package: Option<Box<PackageProtocolProgram<'a>>>,
}

pub(super) enum Compensation<'a> {
    Source(&'a check::CheckedCompensation),
    Package {
        index: usize,
        effect: ProtocolNodeId,
        commit: check::CheckedCommit,
        clock: &'a str,
        within: check::CheckedDeadline,
    },
}

impl Compensation<'_> {
    pub(super) fn name<'view>(
        &'view self,
        obligations: &'view Obligations<'_>,
    ) -> Result<&'view str, RecordingRefusal> {
        match self {
            Self::Source(value) => Ok(&value.name),
            Self::Package { index, .. } => obligations
                .package
                .as_ref()
                .and_then(|program| program.recording_template_name(*index))
                .ok_or_else(missing_key),
        }
    }

    pub(super) fn effect(&self) -> ProtocolNodeId {
        match self {
            Self::Source(value) => value.effect,
            Self::Package { effect, .. } => *effect,
        }
    }
    pub(super) fn clock(&self) -> &str {
        match self {
            Self::Source(value) => &value.clock,
            Self::Package { clock, .. } => clock,
        }
    }
    pub(super) fn within(&self) -> check::CheckedDeadline {
        match self {
            Self::Source(value) => value.within,
            Self::Package { within, .. } => *within,
        }
    }
    pub(super) fn commit(&self) -> check::CheckedCommit {
        match self {
            Self::Source(value) => value.commit.clone(),
            Self::Package { commit, .. } => commit.clone(),
        }
    }
    pub(super) fn maximum_attempts(&self, obligations: &Obligations<'_>) -> Option<u64> {
        match self {
            Self::Source(value) => Some(value.maximum_attempts),
            Self::Package { index, .. } => obligations
                .package
                .as_ref()?
                .recording_template_attempts(*index),
        }
    }
}

pub(super) enum Await<'a> {
    Source(&'a check::CheckedAwait),
    Package {
        node: ProtocolNodeId,
        clock: &'a str,
        within: check::CheckedDeadline,
    },
}

impl Await<'_> {
    pub(super) fn node(&self) -> ProtocolNodeId {
        match self {
            Self::Source(value) => value.node,
            Self::Package { node, .. } => *node,
        }
    }
    pub(super) fn clock(&self) -> &str {
        match self {
            Self::Source(value) => &value.clock,
            Self::Package { clock, .. } => clock,
        }
    }
    pub(super) fn within(&self) -> check::CheckedDeadline {
        match self {
            Self::Source(value) => value.within,
            Self::Package { within, .. } => *within,
        }
    }
}

/// Checked identities retained before local facade handles are assigned.
#[derive(Default)]
pub(super) struct ProtocolOrderKeys {
    controls: BTreeMap<ProtocolNodeId, NodeSubject>,
    channels: BTreeMap<usize, NodeKey>,
    roles: BTreeMap<usize, NodeKey>,
    compensations: BTreeMap<usize, NodeKey>,
    requirements: BTreeMap<usize, NodeKey>,
}

fn missing_key() -> RecordingRefusal {
    RecordingRefusal::fault(
        "protocol-order-key",
        "checked protocol subject has no owning structural key",
    )
}

struct DeclaringCase {
    path: Vec<String>,
    subject: NodeSubject,
}

impl ProtocolOrderKeys {
    #[implements("FSpec-FR-737-AC-13", "FR-895-AC-62")]
    pub(super) fn compensation_subjects(&self) -> &BTreeMap<usize, NodeKey> {
        &self.compensations
    }

    pub(super) fn control_subjects(&self) -> &BTreeMap<ProtocolNodeId, NodeSubject> {
        &self.controls
    }

    pub(super) fn subject(&self, node: ProtocolNodeId) -> Result<NodeSubject, RecordingRefusal> {
        self.controls.get(&node).cloned().ok_or_else(missing_key)
    }

    pub(super) fn channel(&self, index: usize) -> Result<NodeKey, RecordingRefusal> {
        self.channels.get(&index).cloned().ok_or_else(missing_key)
    }

    pub(super) fn role(&self, index: usize) -> Result<NodeKey, RecordingRefusal> {
        self.roles.get(&index).cloned().ok_or_else(missing_key)
    }

    pub(super) fn compensation(&self, index: usize) -> Result<NodeKey, RecordingRefusal> {
        self.compensations
            .get(&index)
            .cloned()
            .ok_or_else(missing_key)
    }

    pub(super) fn requirement(&self, index: usize) -> Result<NodeKey, RecordingRefusal> {
        self.requirements
            .get(&index)
            .cloned()
            .ok_or_else(missing_key)
    }

    #[implements("FR-990-AC-12", "FR-990-AC-14")]
    fn source(
        source: &check::CheckedProtocol,
        owner: &fsl_package::CheckedPackage,
    ) -> Result<Self, RecordingRefusal> {
        use filament_semantic_value::protocol::ProtocolNodeKind;

        let keys = owner
            .graph()
            .protocol_node_keys(&source.name)
            .ok_or_else(missing_key)?;
        let mut controls = keys
            .nodes
            .iter()
            .map(|(node, key)| {
                (
                    *node,
                    NodeSubject {
                        anchor: key.clone(),
                        member: None,
                    },
                )
            })
            .collect::<BTreeMap<_, _>>();
        for control in &source.controls.controls {
            if controls.contains_key(&control.node) {
                continue;
            }
            let parent = source
                .controls
                .controls
                .iter()
                .find(|parent| parent.children.contains(&control.node))
                .ok_or_else(missing_key)?;
            let member = match control.kind {
                ProtocolNodeKind::Case | ProtocolNodeKind::Branch => {
                    Member::Label(control.name.clone())
                }
                _ if parent.kind == ProtocolNodeKind::Await => {
                    let edge = source
                        .edges
                        .iter()
                        .find(|edge| {
                            edge.to.node == control.node
                                && edge.to.port == check::Port::Enter
                                && matches!(
                                    edge.kind,
                                    check::EdgeKind::AwaitSuccess | check::EdgeKind::AwaitTimeout
                                )
                        })
                        .ok_or_else(missing_key)?;
                    match edge.kind {
                        check::EdgeKind::AwaitSuccess => Member::Then,
                        check::EdgeKind::AwaitTimeout => Member::Timeout,
                        _ => return Err(missing_key()),
                    }
                }
                _ => return Err(missing_key()),
            };
            let anchor = keys
                .nodes
                .get(&parent.node)
                .cloned()
                .ok_or_else(missing_key)?;
            controls.insert(
                control.node,
                NodeSubject {
                    anchor,
                    member: Some(member),
                },
            );
        }
        if source
            .finish
            .as_ref()
            .is_some_and(|(node, _)| !controls.contains_key(node))
        {
            return Err(missing_key());
        }
        let channels = source
            .channels
            .iter()
            .enumerate()
            .map(|(index, channel)| {
                keys.channels
                    .get(&channel.name)
                    .cloned()
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let roles = source
            .roles
            .iter()
            .enumerate()
            .map(|(index, role)| {
                keys.roles
                    .get(&role.name)
                    .cloned()
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let compensations = source
            .obligations
            .compensations
            .iter()
            .enumerate()
            .map(|(index, _)| {
                keys.compensations
                    .get(&index)
                    .cloned()
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let requirements = source
            .requirements
            .iter()
            .enumerate()
            .map(|(index, requirement)| {
                owner
                    .graph()
                    .temporal_clauses()
                    .get(requirement.temporal)
                    .map(|clause| (index, clause.identity().clone()))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            controls,
            channels,
            roles,
            compensations,
            requirements,
        })
    }
}

/// The assessment's metadata; this is never a rebuilt source protocol.
pub(super) struct Protocol<'a> {
    pub order_keys: ProtocolOrderKeys,
    pub name: String,
    pub on_each: bool,
    pub obligations: Obligations<'a>,
    pub controls: CheckedControlTree,
    pub package_control_nodes: Option<std::collections::BTreeMap<ProtocolNodeId, ProtocolNodeId>>,
    pub roles: Vec<Role>,
    pub owners: Vec<check::CheckedOwner>,
    pub vias: Vec<check::CheckedVia>,
    pub edges: Vec<check::CausalEdge>,
    pub finish: Option<(ProtocolNodeId, String)>,
    pub slots: Slots<'a>,
    pub channels: Vec<Channel<'a>>,
    pub requirements: Vec<&'a check::CheckedRequirement>,
    pub awaits: Vec<Await<'a>>,
    pub parallels: Vec<&'a check::CheckedParallel>,
}

impl<'a> Protocol<'a> {
    pub(super) fn source(
        source: &'a check::CheckedProtocol,
        owner: &fsl_package::CheckedPackage,
    ) -> Result<Self, RecordingRefusal> {
        let order_keys = ProtocolOrderKeys::source(source, owner)?;
        Ok(Self {
            order_keys,
            name: source.name.clone(),
            on_each: matches!(
                source.obligations.activation,
                check::CheckedActivation::OnEach { .. }
            ),
            obligations: Obligations {
                compensations: source
                    .obligations
                    .compensations
                    .iter()
                    .map(Compensation::Source)
                    .collect(),
                package: None,
            },
            controls: source.controls.clone(),
            package_control_nodes: None,
            roles: source
                .roles
                .iter()
                .map(|role| Role {
                    name: role.name.clone(),
                    replicated: role.replicated,
                })
                .collect(),
            owners: source.owners.clone(),
            vias: source.vias.clone(),
            edges: source.edges.clone(),
            finish: source.finish.clone(),
            slots: Slots {
                bodies: source
                    .slots
                    .bodies
                    .iter()
                    .map(|body| NodeBody {
                        node: body.node,
                        body: Body::Source(&body.body),
                    })
                    .collect(),
                choices: source
                    .slots
                    .choices
                    .iter()
                    .map(|choice| Choice {
                        node: choice.node,
                        cases: choice
                            .cases
                            .iter()
                            .map(|case| Case {
                                name: case.name.clone(),
                                guard: Body::Source(&case.guard),
                            })
                            .collect(),
                    })
                    .collect(),
                repeats: source.slots.repeats.iter().map(Repeat::Source).collect(),
                binders: source.slots.binders.clone(),
                package_binders: Vec::new(),
            },
            channels: source
                .channels
                .iter()
                .map(|channel| Channel {
                    name: channel.name.clone(),
                    ordering: match &channel.ordering {
                        check::CheckedOrdering::Unordered => Ordering::Unordered,
                        check::CheckedOrdering::Fifo { binder, key } => Ordering::Fifo {
                            binder: (**binder).clone(),
                            key: Body::Source(key),
                        },
                    },
                    delivery: channel.delivery,
                    capacity: channel.capacity.clone(),
                    overflow: channel.overflow,
                })
                .collect(),
            requirements: source.requirements.iter().collect(),
            awaits: source.awaits.iter().map(Await::Source).collect(),
            parallels: source.parallels.iter().collect(),
        })
    }

    /// The finite recording slice over original admitted package controls,
    /// expression slots, compensation templates and causal edges.
    #[implements("FR-990-AC-12", "FR-990-AC-14")]
    pub(super) fn package(
        input: &ModelCheckInput<'a>,
        name: &str,
    ) -> Result<Option<Self>, RecordingRefusal> {
        let Some((program, admitted)) = (|| {
        let form = input.evaluator.package_protocol(name)?;
        if !form.protocol.requirements().is_empty()
            || form.roles.iter().any(|role| role.replicated)
            || form.controls.iter().any(|control| {
                !matches!(
                    control.operation,
                    ControlOperation::Sequence
                        | ControlOperation::Choice
                        | ControlOperation::Repeat
                        | ControlOperation::Send
                        | ControlOperation::Receive
                        | ControlOperation::Check
                        | ControlOperation::Event
                        | ControlOperation::Attempt
                        | ControlOperation::Effect
                        | ControlOperation::Commit
                        | ControlOperation::Await
                )
            })
        {
            return None;
        }
        let admitted = input.admitted_package()?;
        let clause = admitted
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| &node.node_id == form.protocol.clause())?;
        if !matches!(member(&clause.body, "captures"), Some(fsl_package::CheckedTerm::Aggregate { members, .. }) if members.is_empty())
        {
            return None;
        }
        if let Err(refusal) = admit_package_metadata(input, &form) {
            return Some(Err(refusal));
        }
        let memory = ResolvedMemory::resolve_package(&form, &[]).ok()?;
        let program = match PackageProtocolProgram::with_memory(input, form, memory) {
            Ok(program) => program,
            Err(PackageProgramRefusal::MissingIdentity(_)) => return Some(Err(missing_key())),
            Err(_) => return None,
        };
        Some(Ok((program, admitted)))
        })().transpose()? else {
            return Ok(None);
        };
        let source_controls = program
            .form
            .controls
            .iter()
            .map(|control| {
                input
                    .evaluator
                    .package_node_key(&control.node.node_id)
                    .map(|key| (control.id, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        let finish_key = input
            .evaluator
            .package_node_key(&program.form.finish.node.node_id)
            .ok_or_else(missing_key)?;
        let channels = program
            .form
            .channels
            .iter()
            .enumerate()
            .map(|(index, channel)| {
                input
                    .evaluator
                    .package_node_key(&channel.node_id)
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let roles = program
            .roles
            .iter()
            .enumerate()
            .map(|(index, role)| {
                input
                    .evaluator
                    .package_node_key(&role.node)
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let mut order_keys = ProtocolOrderKeys {
            channels,
            roles,
            ..ProtocolOrderKeys::default()
        };
        let protocol = (|| {
            let mut controls = Vec::new();
            let mut ids = std::collections::BTreeMap::new();
            let mut bodies = Vec::new();
            let mut choices = Vec::new();
            let mut owners = Vec::new();
            let mut binders = vec![check::CheckedSlotBinder {
                name: "over".to_owned(),
                value_type: program.over_type.clone(),
                node: None,
                ranged: false,
            }];
            let mut package_binders = vec![program.over.clone()];
            let mut pending: Vec<(ProtocolNodeId, Option<DeclaringCase>)> =
                vec![(program.root, None)];
            while let Some((id, parent_case)) = pending.pop() {
                let control = program.controls.get(&id)?;
                if let Some(DeclaringCase { path, subject }) = parent_case {
                    let case_id = ProtocolNodeId::new(controls.len());
                    order_keys.controls.insert(case_id, subject);
                    controls.push(CheckedControl {
                        node: case_id,
                        kind: filament_semantic_value::protocol::ProtocolNodeKind::Case,
                        name: path.last()?.clone(),
                        path,
                        children: vec![ProtocolNodeId::new(controls.len() + 1)],
                        observe_only: false,
                    });
                }
                let node = ProtocolNodeId::new(controls.len());
                ids.insert(id, node);
                let Some(anchor) = source_controls.get(&id).cloned() else {
                    return Some(Err(missing_key()));
                };
                order_keys.controls.insert(
                    node,
                    NodeSubject {
                        anchor: anchor.clone(),
                        member: None,
                    },
                );
                let kind = match control.operation {
                    ControlOperation::Sequence => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Sequence
                    }
                    ControlOperation::Choice => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Choice
                    }
                    ControlOperation::Repeat => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Repeat
                    }
                    ControlOperation::Send => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Send
                    }
                    ControlOperation::Receive => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Receive
                    }
                    ControlOperation::Check => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Check
                    }
                    ControlOperation::Event => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Event
                    }
                    ControlOperation::Attempt => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Attempt
                    }
                    ControlOperation::Effect => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Effect
                    }
                    ControlOperation::Commit => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Commit
                    }
                    ControlOperation::Await => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Await
                    }
                    _ => return None,
                };
                controls.push(CheckedControl {
                    node,
                    kind,
                    name: control.name.clone(),
                    path: control.path.clone(),
                    children: Vec::new(),
                    observe_only: false,
                });
                // Repeat's original slot is its decision guard, retained by
                // PackageProtocolProgram; source also keeps that guard outside
                // the observation-required node-body constraints.
                if control.operation != ControlOperation::Repeat {
                    if let Some(slot) = &control.constraint {
                        bodies.push(NodeBody {
                            node,
                            body: Body::Package(slot.clone()),
                        });
                    }
                }
                if let (Some(binder), Some(value_type)) = (&control.binder, &control.binder_type) {
                    package_binders.push(binder.clone());
                    binders.push(check::CheckedSlotBinder {
                        name: control.name.clone(),
                        value_type: value_type.clone(),
                        node: Some(node),
                        ranged: true,
                    });
                }
                let source_control = program
                    .form
                    .controls
                    .iter()
                    .find(|candidate| candidate.id == id)?;
                if let ControlBody::Choice { owner, cases } = &source_control.body {
                    let role = program.roles.iter().position(|role| &role.node == *owner)?;
                    owners.push(check::CheckedOwner { node, role });
                    choices.push(Choice {
                        node,
                        cases: cases
                            .iter()
                            .enumerate()
                            .map(|(index, (label, _))| {
                                Some(Case {
                                    name: (*label).to_owned(),
                                    guard: Body::Package(input.evaluator.package_protocol_slot(
                                        &source_control.node.node_id,
                                        "cases.guard",
                                        Some(index),
                                    )?),
                                })
                            })
                            .collect::<Option<Vec<_>>>()?,
                    });
                    let mut branches = control
                        .branches
                        .iter()
                        .map(|(label, child)| {
                            let native = program
                                .form
                                .controls
                                .iter()
                                .find(|candidate| candidate.id == *child)?;
                            let region = admitted
                                .source_map()
                                .iter()
                                .filter(|entry| entry.node_id == native.node.node_id)
                                .flat_map(|entry| &entry.regions)
                                .min_by_key(|region| region.start)?;
                            Some((label, child, region.start))
                        })
                        .collect::<Option<Vec<_>>>()?;
                    branches.sort_by_key(|(_, _, start)| *start);
                    for (label, child, _) in branches.into_iter().rev() {
                        let mut path = control.path.clone();
                        path.push(label.clone());
                        // Local assessment ids come from the derived control tree;
                        // they never become package node identities or evidence.
                        pending.push((
                            *child,
                            Some(DeclaringCase {
                                path,
                                subject: NodeSubject {
                                    anchor: anchor.clone(),
                                    member: Some(Member::Label(label.clone())),
                                },
                            }),
                        ));
                    }
                } else {
                    pending.extend(control.children.iter().rev().map(|child| (*child, None)));
                }
            }
            let children = controls
                .iter()
                .map(|control| {
                    if control.kind == filament_semantic_value::protocol::ProtocolNodeKind::Case {
                        return Some(control.children.clone());
                    }
                    let candidate = program
                        .controls
                        .values()
                        .find(|candidate| ids.get(&candidate.id) == Some(&control.node))?;
                    if candidate.operation == ControlOperation::Choice {
                        candidate
                            .branches
                            .iter()
                            .map(|(label, _)| {
                                let mut path = candidate.path.clone();
                                path.push(label.clone());
                                controls
                                    .iter()
                                    .find(|control| control.path == path)
                                    .map(|control| control.node)
                            })
                            .collect()
                    } else {
                        candidate
                            .children
                            .iter()
                            .map(|child| ids.get(child).copied())
                            .collect()
                    }
                })
                .collect::<Option<Vec<Vec<ProtocolNodeId>>>>()?;
            for (control, children) in controls.iter_mut().zip(children) {
                control.children = children;
            }
            let finish_id = ProtocolNodeId::new(controls.len());
            order_keys.controls.insert(
                finish_id,
                NodeSubject {
                    anchor: finish_key,
                    member: None,
                },
            );
            if let Some(slot) = &program.finish {
                bodies.push(NodeBody {
                    node: finish_id,
                    body: Body::Package(slot.clone()),
                });
            }
            package_binders.push(program.finish_binder.clone());
            binders.push(check::CheckedSlotBinder {
                name: "finish".to_owned(),
                value_type: program.finish_binder_type.clone(),
                node: Some(finish_id),
                ranged: true,
            });
            let mut vias = Vec::new();
            let held = program
                .form
                .controls
                .iter()
                .map(|control| Some((&control.node.node_id, *ids.get(&control.id)?)))
                .collect::<Option<BTreeMap<_, _>>>()?;
            let relation =
                protocol_view::causal_relation(admitted, program.form.protocol.clause()).ok()?;
            let edges = relation
                .edges()
                .iter()
                .map(|edge| {
                    Some(check::CausalEdge {
                        kind: edge.kind,
                        from: check::PortRef {
                            node: *held.get(&edge.from.node)?,
                            port: edge.from.port,
                        },
                        to: check::PortRef {
                            node: *held.get(&edge.to.node)?,
                            port: edge.to.port,
                        },
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            for control in &program.form.controls {
                let node = *ids.get(&control.id)?;
                if control.operation == ControlOperation::Repeat {
                    let owner = protocol_view::repeat_owner(control.node).ok()?;
                    owners.push(check::CheckedOwner {
                        node,
                        role: program.roles.iter().position(|role| &role.node == owner)?,
                    });
                }
                match &control.body {
                    ControlBody::Send { channel, .. } | ControlBody::Receive { channel, .. } => {
                        let channel_node = program
                            .form
                            .channels
                            .iter()
                            .find(|candidate| &candidate.node_id == *channel)?;
                        vias.push(check::CheckedVia {
                            node,
                            channel: channel_name(channel_node)?,
                        });
                        let endpoints = protocol_view::channel_endpoints(channel_node).ok()?;
                        let owner = if matches!(control.body, ControlBody::Send { .. }) {
                            endpoints.sender
                        } else {
                            endpoints.receiver
                        };
                        owners.push(check::CheckedOwner {
                            node,
                            role: program.roles.iter().position(|role| &role.node == owner)?,
                        });
                    }
                    _ => {
                        if let Some(role) = program.controls.get(&control.id)?.role.as_ref() {
                            owners.push(check::CheckedOwner {
                                node,
                                role: program
                                    .roles
                                    .iter()
                                    .position(|candidate| &candidate.node == role)?,
                            });
                        }
                    }
                }
            }
            let declarations =
                protocol_view::compensation_declarations(admitted, &program.form).ok()?;
            if declarations.len() != program.recording_template_count() {
                return Some(Err(missing_key()));
            }
            let mut compensations = Vec::with_capacity(declarations.len());
            for (index, declaration) in declarations.iter().enumerate() {
                let Some(identity) = program.recording_template_identity(index) else {
                    return Some(Err(missing_key()));
                };
                if input
                    .evaluator
                    .package_node_key(&declaration.node_id)
                    .as_ref()
                    != Some(identity)
                {
                    return Some(Err(missing_key()));
                }
                order_keys.compensations.insert(index, identity.clone());
                let effect = *ids.get(&program.recording_template_effect(index)?)?;
                let commit = match program.recording_template_commit(index)? {
                    Some(node) => check::CheckedCommit::Node(*ids.get(&node)?),
                    None => check::CheckedCommit::Never,
                };
                let (lower, upper) = protocol_view::within(declaration).ok()?;
                let clock = protocol_view::clock_name(declaration).ok()?;
                compensations.push(Compensation::Package {
                    index,
                    effect,
                    commit,
                    clock,
                    within: check::CheckedDeadline { lower, upper },
                });
            }
            let mut awaits = Vec::new();
            for control in program
                .form
                .controls
                .iter()
                .filter(|control| control.operation == ControlOperation::Await)
            {
                // The original causal relation above retains both continuations
                // and the admitted event/compensation anchor.
                protocol_view::await_anchor(control.node).ok()?;
                let (lower, upper) = protocol_view::within(control.node).ok()?;
                awaits.push(Await::Package {
                    node: *ids.get(&control.id)?,
                    clock: protocol_view::clock_name(control.node).ok()?,
                    within: check::CheckedDeadline { lower, upper },
                });
            }
            let mut channels = Vec::new();
            for channel in &program.form.channels {
                let ordering = match protocol_view::channel_ordering(channel).ok()? {
                    protocol_view::ChannelOrdering::Unordered => Ordering::Unordered,
                    protocol_view::ChannelOrdering::Fifo => {
                        let (binder, key) = program.recording_channel_key(&channel.node_id)?;
                        Ordering::PackageFifo {
                            binder: binder.clone(),
                            key: key.clone(),
                        }
                    }
                };
                let queue = program.form.queues.iter().find(|queue| {
                    protocol_view::queue_channel(queue).ok() == Some(&channel.node_id)
                })?;
                let protocol_view::QueueCapacity::Literal(capacity) =
                    protocol_view::queue_capacity(queue).ok()?
                else {
                    return None;
                };
                let delivery = match protocol_view::delivery(channel).ok()? {
                    protocol_view::Delivery::Unknown => {
                        filament_semantic_value::protocol::ChannelDelivery::Unknown
                    }
                    protocol_view::Delivery::AtMostOnce => {
                        filament_semantic_value::protocol::ChannelDelivery::AtMostOnce
                    }
                    protocol_view::Delivery::AtLeastOnce => {
                        filament_semantic_value::protocol::ChannelDelivery::AtLeastOnce
                    }
                    protocol_view::Delivery::ExactlyOncePremise => {
                        filament_semantic_value::protocol::ChannelDelivery::ExactlyOncePremise
                    }
                    protocol_view::Delivery::Between { lower, upper } => {
                        filament_semantic_value::protocol::ChannelDelivery::Between { lower, upper }
                    }
                };
                let overflow = match protocol_view::queue_overflow(queue).ok()? {
                    protocol_view::Overflow::Reject => {
                        filament_semantic_value::protocol::ChannelOverflow::Reject
                    }
                    protocol_view::Overflow::Block => {
                        filament_semantic_value::protocol::ChannelOverflow::Block
                    }
                    _ => return None,
                };
                channels.push(Channel {
                    name: channel_name(channel)?,
                    ordering,
                    delivery,
                    capacity: filament_semantic_value::protocol::ChannelCapacity::Literal(capacity),
                    overflow,
                });
            }
            // Bounds come from the same executable loop table whose original
            // body/exhausted IDs and guard slot formed controls and bodies above.
            let repeats = program
                .controls
                .values()
                .filter(|control| control.operation == ControlOperation::Repeat)
                .map(|control| {
                    Some(Repeat::Package {
                        node: *ids.get(&control.id)?,
                        maximum: program.recording_repeat_maximum(control.id)?,
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Some(Ok(Self {
                order_keys,
                name: name.to_owned(),
                on_each: program.recording_on_each(),
                controls: CheckedControlTree { controls },
                package_control_nodes: Some(ids),
                roles: program
                    .roles
                    .iter()
                    .map(|role| Role {
                        name: role.name.clone(),
                        replicated: role.replicated,
                    })
                    .collect(),
                owners,
                vias,
                edges,
                finish: Some((
                    finish_id,
                    protocol_view::declaration(program.form.finish.node)
                        .ok()?
                        .1
                        .last()?
                        .to_string(),
                )),
                slots: Slots {
                    bodies,
                    choices,
                    repeats,
                    binders,
                    package_binders,
                },
                channels,
                requirements: Vec::new(),
                awaits,
                parallels: Vec::new(),
                obligations: Obligations {
                    compensations,
                    package: Some(Box::new(program)),
                },
            }))
        })();
        protocol.transpose()
    }
}

/// Prepay the recording facade's owned rows and text on the original invocation.
#[implements("FR-990-AC-12")]
fn admit_package_metadata(
    input: &ModelCheckInput<'_>,
    form: &protocol_view::ProtocolExecutionView<'_>,
) -> Result<(), RecordingRefusal> {
    use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
    let Some((original, _)) = input.reference_budget() else {
        return Err(RecordingRefusal::fault(
            "recording-package-original-budget",
            "package recording has no original native-join allowance",
        ));
    };
    let mut budget = original.lock().map_err(|_| {
        RecordingRefusal::fault(
            "recording-package-original-budget",
            "original native-join allowance is unavailable",
        )
    })?;
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::PreparationOutput(0),
        form: "recording-package-metadata",
    };
    // Logical rows: held/local identity maps, controls, bodies, binders,
    // owners, causal edges and the retained declaration/window facades.
    let controls = form.controls.len() as u128;
    let templates = form.protocol.compensations().len() as u128;
    let roles = form.roles.len() as u128;
    let channels = form.channels.len() as u128;
    // The exact-size admitted control slice bounds the metadata census work.
    // Pay it before traversing to determine the additional retained facades.
    raw_budget_charge(&mut budget, NativeJoinChargeKind::Work, controls + 1, locus)?;
    let repeats = form
        .controls
        .iter()
        .filter(|control| control.operation == ControlOperation::Repeat)
        .count() as u128;
    let rows = controls * 15
        + templates * 3
        + roles * 3
        + channels * 4
        + 4
        + repeats * (core::mem::size_of::<Repeat<'_>>() as u128 + 1);
    let text = form
        .controls
        .iter()
        .map(|control| {
            control
                .path
                .iter()
                .map(|part| part.len() as u128)
                .sum::<u128>()
                * 3
        })
        .sum::<u128>()
        + form.name.len() as u128;
    for (kind, amount) in [
        (NativeJoinChargeKind::Work, rows),
        (NativeJoinChargeKind::Storage, rows + text),
    ] {
        raw_budget_charge(&mut budget, kind, amount, locus)?;
    }
    Ok(())
}

/// Charge the same original raw facade allowance and preserve its first denial.
#[implements("FR-991-AC-4")]
pub(super) fn raw_budget_charge(
    budget: &mut fsl_package::NativeJoinBudget,
    kind: filament_contract_model::NativeJoinChargeKind,
    amount: u128,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), RecordingRefusal> {
    budget.accounted_charge(kind, amount, locus).map_err(|_| {
        match fsl_package::NativeRowError::from_budget(&budget) {
            Some(error) => RecordingRefusal::native_denial(
                fsl_package::NativeJoinFailure::Rows(error).with_budget(&budget),
            ),
            None => RecordingRefusal::fault(
                "recording-package-original-budget",
                "denied original allowance has no recorded charge",
            ),
        }
    })
}

fn channel_name(channel: &filament_contract_model::CheckedSemanticNodeV2) -> Option<String> {
    let (_, path) = protocol_view::declaration(channel).ok()?;
    path.last().map(ToString::to_string)
}

fn member<'a>(
    term: &'a fsl_package::CheckedTerm,
    name: &str,
) -> Option<&'a fsl_package::CheckedTerm> {
    use fsl_package::CheckedTerm;
    let members = match term {
        CheckedTerm::Application { arguments, .. } => arguments,
        CheckedTerm::Aggregate { members, .. } => members,
        _ => return None,
    };
    members.iter().find_map(|term| match term {
        CheckedTerm::Binding {
            name: found, value, ..
        } if found.as_ref() == name => Some(value.as_ref()),
        _ => None,
    })
}

pub(super) enum Input<'a, 'input> {
    Source(&'a fsl_package::CheckedPackage),
    Package(Box<ModelCheckInput<'a>>),
    PackageBorrowed(&'input ModelCheckInput<'a>),
}

impl<'a> Input<'a, '_> {
    pub(super) fn types(&self) -> &filament_semantic_value::declaration::TypeEnvironment {
        match self {
            Self::Source(package) => package.graph().scope().types(),
            Self::Package(input) => input.types,
            Self::PackageBorrowed(input) => input.types,
        }
    }
}

impl<'a> Input<'a, '_> {
    /// The same original evaluator and admitted package tables, without cloning vectors.
    pub(super) fn package_input(&self) -> Option<&ModelCheckInput<'a>> {
        match self {
            Self::Source(_) => None,
            Self::Package(input) => Some(input),
            Self::PackageBorrowed(input) => Some(input),
        }
    }
}
