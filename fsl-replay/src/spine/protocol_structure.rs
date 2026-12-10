// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-3, PA-9: the global event structure of a checked protocol,
//! read from a checked package only through `fsl_package::protocol_view`.
//! It sits in `spine`, the checked route, because it takes a
//! `CheckedPackageV2` (ADR-032 CK-3).

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_checked::model::protocol::{EdgeKind, Port};
use filament_contract_model::{
    CheckedNodeId, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm, LiteralKind,
};
use filament_exact::{Cancel, CancelCause};
use fsl_package::protocol_view::{
    causal_relation, channel_endpoints, channel_ordering, control_body, control_operation,
    decision_reads, fifo_key_reads_message, protocol_view, repeat_decision_reads,
    role_replication_maximum, ChannelOrdering, ControlBody, PortRef, ViewRefusal,
};

use crate::protocol_analysis::{
    Comm, GlobalEvent, GlobalEventKind, GlobalStructure, JoinPolicy, OutstandingPolicy,
    RepeatCases, RunBudget, RunLimit, StructureBuildStop, StructureInput, UniformFifo,
};

/// Why a structure was not built.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum StructureError {
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// A node the view named is not in the package.
    #[error("the package holds no node {0:?}")]
    UnknownNode(CheckedNodeId),
    /// A run limit stopped the build.
    #[error("the structure build reached {} = {}", .0.limit.as_str(), .0.value)]
    Limit(RunLimit),
    /// The caller cancelled while a covering edge was charged.
    #[error("the structure build was cancelled: {0:?}")]
    Cancelled(CancelCause),
}

struct Reader<'p> {
    package: &'p CheckedPackageV2,
    receives: Vec<(CheckedNodeId, CheckedNodeId)>,
    input: StructureInput,
}

impl<'p> Reader<'p> {
    fn node(&self, id: &CheckedNodeId) -> Result<&'p CheckedSemanticNodeV2, StructureError> {
        self.package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| &node.node_id == id)
            .ok_or_else(|| StructureError::UnknownNode(id.clone()))
    }

    fn comm(&self, channel: &CheckedNodeId) -> Result<Comm, StructureError> {
        let ends = channel_endpoints(self.node(channel)?)?;
        Ok(Comm {
            channel: channel.clone(),
            sender: ends.sender.clone(),
            receiver: ends.receiver.clone(),
            message_type: ends.message_type.clone(),
        })
    }

    fn reference_member(node: &CheckedSemanticNodeV2, member: &str) -> Option<CheckedNodeId> {
        let filament_contract_model::CheckedTerm::Application { arguments, .. } = &node.body else {
            return None;
        };
        arguments.iter().find_map(|argument| match argument {
            filament_contract_model::CheckedTerm::Binding { name, value, .. }
                if &**name == member =>
            {
                match &**value {
                    filament_contract_model::CheckedTerm::Reference { target } => {
                        Some(target.clone())
                    }
                    _ => None,
                }
            }
            _ => None,
        })
    }

    fn term_member<'n>(node: &'n CheckedSemanticNodeV2, member: &str) -> Option<&'n CheckedTerm> {
        let CheckedTerm::Application { arguments, .. } = &node.body else {
            return None;
        };
        arguments.iter().find_map(|argument| match argument {
            CheckedTerm::Binding { name, value, .. } if &**name == member => Some(&**value),
            _ => None,
        })
    }

    fn optional_reference_member(
        node: &CheckedSemanticNodeV2,
        member: &str,
    ) -> Option<CheckedNodeId> {
        let CheckedTerm::Aggregate { members, .. } = Self::term_member(node, member)? else {
            return None;
        };
        match members.as_slice() {
            [] => None,
            [CheckedTerm::Reference { target }] => Some(target.clone()),
            _ => None,
        }
    }

    /// The first integer literal, in source order, that `term` holds at any
    /// depth, read from an explicit stack.
    fn integer(term: &CheckedTerm) -> Option<u64> {
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            match term {
                CheckedTerm::Literal {
                    value_kind: LiteralKind::Integer,
                    value,
                    ..
                } => {
                    if let Some(parsed) = value.as_str().and_then(|text| text.parse::<u64>().ok()) {
                        return Some(parsed);
                    }
                }
                CheckedTerm::Aggregate { members, .. } => {
                    for member in members.iter().rev() {
                        let next: &CheckedTerm = match member {
                            CheckedTerm::Binding { value, .. } => value,
                            _ => member,
                        };
                        pending.push(next);
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn text(term: &CheckedTerm) -> Option<String> {
        match term {
            CheckedTerm::Literal {
                value_kind: LiteralKind::Text,
                value,
                ..
            } => Some(value.as_str()?.to_owned()),
            _ => None,
        }
    }

    fn projection_attributes(
        node: &CheckedSemanticNodeV2,
        operation: fsl_package::protocol_view::ControlOperation,
    ) -> (Option<u64>, Option<(u64, u64, String)>) {
        use fsl_package::protocol_view::ControlOperation as Op;
        match operation {
            Op::Repeat => (
                Self::term_member(node, "maximum").and_then(Self::integer),
                None,
            ),
            Op::Await => {
                let window = Self::term_member(node, "within").and_then(|term| {
                    let CheckedTerm::Aggregate { members, .. } = term else {
                        return None;
                    };
                    let bound = |name| {
                        members.iter().find_map(|member| match member {
                            CheckedTerm::Binding {
                                name: held, value, ..
                            } if &**held == name => Self::integer(value),
                            _ => None,
                        })
                    };
                    Some((bound("lower")?, bound("upper")?))
                });
                let clock = Self::term_member(node, "clock").and_then(Self::text);
                (
                    None,
                    window
                        .zip(clock)
                        .map(|((lower, upper), clock)| (lower, upper, clock)),
                )
            }
            _ => (None, None),
        }
    }

    /// The owner of `node`, following an `effect`'s attempt or an `await`'s
    /// event as a loop. A chain longer than the graph has nodes is a cycle,
    /// and has no owner.
    fn owner_of(&self, node: &CheckedSemanticNodeV2) -> Option<CheckedNodeId> {
        use fsl_package::protocol_view::ControlOperation as Op;
        let mut node = node;
        for _ in 0..=self.package.resolved_graph().nodes.len() {
            let operation = control_operation(node).ok()?;
            let next = match operation {
                Op::Send | Op::Receive => {
                    let channel = Self::reference_member(node, "channel")?;
                    let endpoints = channel_endpoints(self.node(&channel).ok()?).ok()?;
                    return Some(match operation {
                        Op::Send => endpoints.sender.clone(),
                        _ => endpoints.receiver.clone(),
                    });
                }
                Op::Effect => Self::reference_member(node, "of")?,
                Op::Await => Self::reference_member(node, "event")?,
                _ => {
                    return Self::reference_member(node, "owner")
                        .or_else(|| Self::reference_member(node, "by"))
                        .or_else(|| Self::reference_member(node, "role"))
                }
            };
            node = self.node(&next).ok()?;
        }
        None
    }

    fn record_type(&self, node: &CheckedSemanticNodeV2) -> Option<CheckedNodeId> {
        let binder = Self::reference_member(node, "binder")?;
        Some(self.node(&binder).ok()?.semantic_type.clone())
    }

    /// Walk the protocol node `id` in pre-order, from an explicit heap stack,
    /// so a protocol of any depth runs on a small native stack.
    fn walk(
        &mut self,
        id: &CheckedNodeId,
        within: &mut Vec<CheckedNodeId>,
    ) -> Result<(), StructureError> {
        preorder(id, within, |id, within| self.visit(id, within))
    }

    /// Record the events of `id` (already pushed onto `within`) and name its
    /// children, in the order they are walked.
    #[ix_trace_rs::string_edge]
    #[implements("FR-1048-AC-2")]
    #[implements("FR-226-AC-7", "FR-940-AC-6")]
    fn visit(
        &mut self,
        id: &CheckedNodeId,
        within: &[CheckedNodeId],
    ) -> Result<Vec<CheckedNodeId>, StructureError> {
        let mut next: Vec<CheckedNodeId> = Vec::new();
        let enter = PortRef {
            node: id.clone(),
            port: Port::Enter,
        };
        let exit = PortRef {
            node: id.clone(),
            port: Port::Exit,
        };
        let node = self.node(id)?;
        match control_body(node)? {
            ControlBody::Sequence { children } => {
                next = children.iter().map(|child| (*child).clone()).collect();
            }
            ControlBody::Choice { owner, cases } => {
                let reads = decision_reads(self.package, node)?;
                let carriers = self
                    .receives
                    .iter()
                    .filter(|(_, binder)| reads.contains(binder))
                    .map(|(receive, _)| receive.clone())
                    .collect();
                self.input.events.push(GlobalEvent {
                    at: enter.clone(),
                    out: enter,
                    kind: GlobalEventKind::Choice {
                        owner: owner.clone(),
                        cases: cases
                            .iter()
                            .map(|(label, body)| ((*label).to_owned(), (*body).clone()))
                            .collect(),
                        carriers,
                    },
                    within: within.to_vec(),
                });
                next = cases.iter().map(|(_, body)| (*body).clone()).collect();
            }
            ControlBody::Parallel { branches, join } => {
                let bodies: Vec<CheckedNodeId> =
                    branches.iter().map(|(_, body)| (*body).clone()).collect();
                self.input.events.push(GlobalEvent {
                    at: enter.clone(),
                    out: enter,
                    kind: GlobalEventKind::Region {
                        branches: bodies.clone(),
                    },
                    within: within.to_vec(),
                });
                self.input.events.push(GlobalEvent {
                    at: exit.clone(),
                    out: exit,
                    kind: GlobalEventKind::Join {
                        branches: bodies,
                        policy: match join.policy {
                            fsl_package::protocol_view::ParallelJoinPolicy::All => JoinPolicy::All,
                            fsl_package::protocol_view::ParallelJoinPolicy::Any => JoinPolicy::Any,
                            fsl_package::protocol_view::ParallelJoinPolicy::Quorum => {
                                JoinPolicy::Quorum {
                                    count: join.quorum.expect("checked quorum has count"),
                                }
                            }
                            fsl_package::protocol_view::ParallelJoinPolicy::Predicate => {
                                JoinPolicy::Predicate {
                                    function: join
                                        .predicate
                                        .expect("checked predicate join has function")
                                        .clone(),
                                }
                            }
                        },
                        joined: join
                            .joined
                            .iter()
                            .map(|label| (*label).to_owned())
                            .collect(),
                        outstanding: join.outstanding.map(|word| match word {
                            "cancel" => OutstandingPolicy::Cancel,
                            "continue" => OutstandingPolicy::Continue,
                            _ => unreachable!("checked outstanding policy is cancel or continue"),
                        }),
                    },
                    within: within.to_vec(),
                });
                next = branches.iter().map(|(_, body)| (*body).clone()).collect();
            }
            ControlBody::Send { channel, .. } => {
                let comm = self.comm(channel)?;
                self.input.events.push(GlobalEvent {
                    at: enter,
                    out: exit,
                    kind: GlobalEventKind::Send(comm),
                    within: within.to_vec(),
                });
            }
            ControlBody::Receive { channel, of, .. } => {
                self.input.receive_of.insert(id.clone(), of.clone());
                let comm = self.comm(channel)?;
                self.input.events.push(GlobalEvent {
                    at: enter,
                    out: exit,
                    kind: GlobalEventKind::Receive(comm),
                    within: within.to_vec(),
                });
            }
            ControlBody::Attempt { .. }
            | ControlBody::Recommend { .. }
            | ControlBody::Effect { .. }
            | ControlBody::Event { .. }
            | ControlBody::Commit { .. }
            | ControlBody::Check { .. }
            | ControlBody::Fence { .. } => {
                let operation = control_operation(node)?;
                let (maximum, window) = Self::projection_attributes(node, operation);
                self.input.events.push(GlobalEvent {
                    at: enter,
                    out: exit,
                    kind: GlobalEventKind::Control {
                        operation,
                        owner: self.owner_of(node),
                        maximum,
                        window,
                        record_type: self.record_type(node),
                        repeat: None,
                    },
                    within: within.to_vec(),
                });
            }
            ControlBody::Other(operation) => {
                if matches!(
                    operation,
                    fsl_package::protocol_view::ControlOperation::Repeat
                        | fsl_package::protocol_view::ControlOperation::Await
                        | fsl_package::protocol_view::ControlOperation::Attempt
                        | fsl_package::protocol_view::ControlOperation::Effect
                        | fsl_package::protocol_view::ControlOperation::Event
                        | fsl_package::protocol_view::ControlOperation::Commit
                        | fsl_package::protocol_view::ControlOperation::Compensate
                        | fsl_package::protocol_view::ControlOperation::Check
                        | fsl_package::protocol_view::ControlOperation::Fence
                ) {
                    let (maximum, window) = Self::projection_attributes(node, operation);
                    let record_type = self.record_type(node);
                    let repeat =
                        if operation == fsl_package::protocol_view::ControlOperation::Repeat {
                            let reads = repeat_decision_reads(self.package, node)?;
                            Some(RepeatCases {
                                body: Self::reference_member(node, "body").ok_or_else(|| {
                                    ViewRefusal::MissingMember {
                                        node: id.clone(),
                                        member: "body",
                                    }
                                })?,
                                exhausted: Self::optional_reference_member(node, "exhausted"),
                                carriers: self
                                    .receives
                                    .iter()
                                    .filter(|(_, binder)| reads.contains(binder))
                                    .map(|(receive, _)| receive.clone())
                                    .collect(),
                            })
                        } else {
                            None
                        };
                    let decision = matches!(
                        operation,
                        fsl_package::protocol_view::ControlOperation::Repeat
                            | fsl_package::protocol_view::ControlOperation::Await
                    );
                    self.input.events.push(GlobalEvent {
                        at: enter.clone(),
                        out: if decision { enter.clone() } else { exit },
                        kind: GlobalEventKind::Control {
                            operation,
                            owner: self.owner_of(node),
                            maximum,
                            window,
                            record_type,
                            repeat,
                        },
                        within: within.to_vec(),
                    });
                }
                let children = match operation {
                    fsl_package::protocol_view::ControlOperation::Repeat => {
                        let mut children = Self::reference_member(node, "body")
                            .into_iter()
                            .collect::<Vec<_>>();
                        children.extend(Self::optional_reference_member(node, "exhausted"));
                        children
                    }
                    fsl_package::protocol_view::ControlOperation::Await => [
                        Self::reference_member(node, "event"),
                        Self::reference_member(node, "then"),
                        Self::reference_member(node, "timeout"),
                    ]
                    .into_iter()
                    .flatten()
                    .collect(),
                    _ => Vec::new(),
                };
                next = children;
            }
        }
        Ok(next)
    }
}

/// Visit `root` and then each node `visit` names, in pre-order, from an
/// explicit heap stack. `within` holds the path of nodes being visited: a
/// node is pushed before its visit and popped once its children are done.
fn preorder<E>(
    root: &CheckedNodeId,
    within: &mut Vec<CheckedNodeId>,
    mut visit: impl FnMut(&CheckedNodeId, &mut Vec<CheckedNodeId>) -> Result<Vec<CheckedNodeId>, E>,
) -> Result<(), E> {
    enum Task {
        Enter(CheckedNodeId),
        Leave,
    }
    let mut tasks = vec![Task::Enter(root.clone())];
    while let Some(task) = tasks.pop() {
        match task {
            Task::Enter(id) => {
                within.push(id.clone());
                let children = visit(&id, within)?;
                tasks.push(Task::Leave);
                tasks.extend(children.into_iter().rev().map(Task::Enter));
            }
            Task::Leave => {
                within.pop();
            }
        }
    }
    Ok(())
}

impl GlobalStructure {
    /// The structure of the protocol clause `protocol`, from its FR-519
    /// view and causal relation (PA-3, PA-9). The caller has already
    /// refused constructs its selected profile does not admit.
    ///
    /// # Errors
    ///
    /// [`StructureError`] when a view function refuses, a node is absent, or
    /// `budget` stops the build.
    pub fn from_package(
        package: &CheckedPackageV2,
        protocol: &CheckedNodeId,
        budget: RunBudget,
    ) -> Result<Self, StructureError> {
        Self::from_package_inner(package, protocol, budget, None)
    }

    /// Build the protocol structure while polling cancellation at each
    /// charged covering edge.
    ///
    /// # Errors
    ///
    /// [`StructureError`] when a view function refuses, a node is absent, a
    /// run limit stops the build, or the caller cancels a charged edge.
    #[implements("FR-276-AC-7")]
    pub fn from_package_with_cancel(
        package: &CheckedPackageV2,
        protocol: &CheckedNodeId,
        budget: RunBudget,
        cancel: &Cancel,
    ) -> Result<Self, StructureError> {
        Self::from_package_inner(package, protocol, budget, Some(cancel))
    }

    fn from_package_inner(
        package: &CheckedPackageV2,
        protocol: &CheckedNodeId,
        budget: RunBudget,
        cancel: Option<&Cancel>,
    ) -> Result<Self, StructureError> {
        let view = protocol_view(package, protocol)?;
        let relation = causal_relation(package, protocol)?;
        let mut reader = Reader {
            package,
            receives: Vec::new(),
            input: StructureInput::default(),
        };
        for id in view.controls() {
            if let ControlBody::Receive { binder, .. } = control_body(reader.node(id)?)? {
                reader.receives.push(((*id).clone(), binder.clone()));
            }
        }
        reader.input.edges = relation
            .edges()
            .iter()
            .filter(|edge| edge.kind != EdgeKind::RepeatBack)
            .map(|edge| (edge.from.clone(), edge.to.clone()))
            .collect();
        let mut fifo = BTreeMap::new();
        for id in view.channels() {
            let node = reader.node(id)?;
            if channel_ordering(node)? == ChannelOrdering::Fifo
                && !fifo_key_reads_message(package, node)?
            {
                fifo.insert(
                    (*id).clone(),
                    UniformFifo {
                        channel: (*id).clone(),
                    },
                );
            }
        }
        reader.input.uniform_fifo = fifo.into_values().collect();
        reader.walk(view.run(), &mut Vec::new())?;
        for template in view.compensations() {
            let node = reader.node(template)?;
            let operation = control_operation(node)?;
            if operation == fsl_package::protocol_view::ControlOperation::Compensate {
                let (maximum, window) = Reader::projection_attributes(node, operation);
                let owner = reader.owner_of(node);
                let record_type = reader.record_type(node);
                reader.input.events.push(GlobalEvent {
                    at: PortRef {
                        node: (*template).clone(),
                        port: Port::Enter,
                    },
                    out: PortRef {
                        node: (*template).clone(),
                        port: Port::Exit,
                    },
                    kind: GlobalEventKind::Control {
                        operation,
                        owner,
                        maximum,
                        window,
                        record_type,
                        repeat: None,
                    },
                    within: vec![(*template).clone()],
                });
            }
        }
        let mut maxima = BTreeMap::new();
        for role in view.roles() {
            let maximum = role_replication_maximum(reader.node(role)?)?;
            if let Some(maximum) = maximum {
                maxima.insert((*role).clone(), maximum);
            }
        }
        let mut structure = match cancel {
            Some(cancel) => GlobalStructure::build_with_cancel(reader.input, budget, cancel)
                .map_err(|stop| match stop {
                    StructureBuildStop::Limit(limit) => StructureError::Limit(limit),
                    StructureBuildStop::Cancelled(cause) => StructureError::Cancelled(cause),
                })?,
            None => GlobalStructure::build(reader.input, budget).map_err(StructureError::Limit)?,
        };
        structure.set_role_maxima(maxima);
        Ok(structure)
    }
}

/// Why the protocol analysis replay arm did not run.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProtocolReplayRefusal {
    /// The source is no `ProtocolAnalysis` source.
    #[error(
        "invalid_runtime_input/invalid-value at /replay/source: protocol analysis replay requires a ProtocolAnalysis source"
    )]
    WrongSource,
    /// The evidence's key is not a projection key.
    #[error("invalid_runtime_input/invalid-value: the evidence key is not a projection key")]
    NotAProjectionKey,
    /// The structure did not build.
    #[error(transparent)]
    Structure(#[from] StructureError),
}

/// The `ReplaySource::ProtocolAnalysis` arm (ADR-036 PA-20): re-walk the
/// counterexample's stated paths against the checked graph of `protocol`,
/// check each step is an admitted successor and that the walk ends in the
/// stated divergence. An arm that disagrees settles `inconclusive`.
///
/// # Errors
///
/// [`ProtocolReplayRefusal`] when the source is another arm or the graph
/// does not build.
pub fn replay_protocol_analysis(
    package: &CheckedPackageV2,
    protocol: &CheckedNodeId,
    source: &crate::witness::ReplaySource,
    budget: RunBudget,
) -> Result<crate::result::ReplayResult, ProtocolReplayRefusal> {
    use crate::protocol_analysis::{
        replay_projection_counterexample, ProtocolAnalysisKey, ProtocolReplayResult,
        ProtocolReplaySettlement,
    };
    let crate::witness::ReplaySource::ProtocolAnalysis(evidence) = source else {
        return Err(ProtocolReplayRefusal::WrongSource);
    };
    let ProtocolAnalysisKey::Projection(key) = &evidence.counterexample.key else {
        return Err(ProtocolReplayRefusal::NotAProjectionKey);
    };
    let structure = GlobalStructure::from_package(package, protocol, budget)?;
    let settlement = match replay_projection_counterexample(
        &structure,
        &evidence.counterexample,
        key.bounds.max_depth,
    ) {
        Ok(()) => ProtocolReplaySettlement::Reproduced,
        Err(disagreement) => ProtocolReplaySettlement::Inconclusive(disagreement),
    };
    Ok(crate::result::ReplayResult::ProtocolAnalysis(
        ProtocolReplayResult { settlement },
    ))
}

/// The names a realizability arena's steps resolve to in the protocol clause
/// `protocol` of `package` (ADR-036 PA-16): each control and channel by its
/// declared name, the roles, the `finish` member and the clause.
/// `fsl-eval` names a control by its path through the `run` tree with case
/// labels (`Main/Decide/yes/Ship/PickIt`) and a channel by its qualified name
/// (`Flow::Pick`); the package declares each under the clause by its own
/// name.
///
/// # Errors
///
/// [`ViewRefusal`] when a protocol read refuses.
pub fn arena_names(
    package: &CheckedPackageV2,
    protocol: &CheckedNodeId,
    premises: &crate::protocol_analysis::ProtocolPremises,
) -> Result<crate::protocol_analysis::arena::ArenaNames, ViewRefusal> {
    let view = protocol_view(package, protocol)?;
    let graph = package.resolved_graph();
    let named = |ids: &[&CheckedNodeId]| {
        ids.iter()
            .filter_map(|id| {
                graph
                    .nodes
                    .iter()
                    .find(|node| &node.node_id == *id)
                    .and_then(|node| node.declaration.as_ref())
                    .and_then(|declaration| declaration.qualified_name.last())
                    .map(|segment| (segment.to_string(), (*id).clone()))
            })
            .collect()
    };
    Ok(crate::protocol_analysis::arena::ArenaNames::from_parts(
        named(view.controls()),
        named(view.channels()),
        view.roles().iter().map(|id| (*id).clone()).collect(),
        view.finish().clone(),
        view.clause().clone(),
        premises,
    ))
}

#[cfg(test)]
mod deep_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn node(ordinal: u64) -> CheckedNodeId {
        CheckedNodeId {
            package: "p".into(),
            path: Vec::new(),
            ordinal,
        }
    }

    /// FR-356-AC-5: `preorder`, the driver of `Reader::walk`, visits a
    /// 100,000-deep chain of nodes on a 512 KiB stack, with the path of
    /// open nodes growing to the full depth.
    #[trace("FR-356-AC-5")]
    #[test]
    fn preorder_walks_a_deep_chain_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut within = Vec::new();
                let mut deepest = 0;
                let mut visited = 0_u64;
                let result: Result<(), ()> = preorder(&node(0), &mut within, |id, within| {
                    visited += 1;
                    deepest = deepest.max(within.len());
                    Ok(if id.ordinal < 100_000 {
                        vec![node(id.ordinal + 1)]
                    } else {
                        Vec::new()
                    })
                });
                assert_eq!(result, Ok(()));
                assert_eq!((visited, deepest), (100_001, 100_001));
                assert!(within.is_empty());
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }

    /// FR-356-AC-5: `Reader::integer` finds the literal at the bottom of a
    /// 100,000-deep aggregate on a 512 KiB stack. The term is leaked:
    /// dropping it is the contract model's derived recursion.
    #[trace("FR-356-AC-5")]
    #[test]
    fn integer_reads_through_a_deep_aggregate_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut term = CheckedTerm::Literal {
                    type_id: node(0),
                    value_kind: LiteralKind::Integer,
                    value: filament_contract_model::CheckedJson::from_serializable(&"7")
                        .expect("a checked json"),
                };
                for _ in 0..100_000 {
                    term = CheckedTerm::aggregate(vec![term]);
                }
                assert_eq!(Reader::integer(&term), Some(7));
                std::mem::forget(term);
            })
            .expect("the thread starts")
            .join()
            .expect("the read does not overflow the stack");
    }
}
