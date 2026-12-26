// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-411-AC-1 (FSpec FR-476): the I2 read-back of the model `terminal`
//! declarations of an admitted `filament.checked-package/v2`.
//!
//! IR's reader has already refused every FR-476 defect, so this reads the
//! admitted terminal rows by (model, ordinal) and their `temporal`/`terminal`
//! nodes: the model each names, its mode
//! and the nodes of its `self` parameter and condition. A model with no node
//! reads as [`ReadTerminalDeclaration::None`].

use filament_checked::model::terminal::TerminalDeclaration;
use std::collections::{BTreeMap, BTreeSet};

use crate::wire_id::WireGraph;
use filament_contract_model::{
    CheckedNodeKind, CheckedNodeTag, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm,
    LiteralKind, TemporalForm,
};
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use filament_semantic_value::catalog::InternalFault;

/// A model's intended terminal states as the package carries them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReadTerminalDeclaration {
    /// The model has no `terminal` node: it intends no terminal state.
    None,
    /// Every terminal state is intended.
    Any,
    /// A terminal state is intended when the condition holds at it.
    When {
        /// The `self` parameter node, present when the condition reads `self`.
        parameter: Option<NodeKey>,
        /// The Boolean `expression` node of the condition.
        condition: NodeKey,
    },
}

/// One `terminal` node read back.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadTerminal {
    /// The `temporal`/`terminal` node.
    pub node: NodeKey,
    /// The `model` node the declaration is on.
    pub model: NodeKey,
    /// The position among the model's terminal nodes in terminal node key order;
    /// (`model`, `ordinal`) is the terminal key.
    pub ordinal: u32,
    /// The declaration: never [`ReadTerminalDeclaration::None`].
    pub declaration: ReadTerminalDeclaration,
}

/// A broken invariant between IR's admission and this read.
const SHAPE: InternalFault = InternalFault::new("I2", "admitted-terminal-shape");

fn is_terminal(node: &CheckedSemanticNodeV2) -> bool {
    CheckedNodeTag::from_wire(&node.node_tag)
        .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
        == Some(CheckedNodeKind::Temporal(TemporalForm::Terminal))
}

/// A shape this read does not expect, or the caller's stop.
enum Failure {
    Fault(InternalFault),
    Stopped(Stop),
}

impl From<InternalFault> for Failure {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

fn split<T>(result: Result<T, Failure>) -> Result<Result<T, InternalFault>, Stop> {
    match result {
        Ok(value) => Ok(Ok(value)),
        Err(Failure::Fault(fault)) => Ok(Err(fault)),
        Err(Failure::Stopped(stop)) => Err(stop),
    }
}

fn graph_failure(error: crate::wire_id::WireIdError) -> Failure {
    match error {
        crate::wire_id::WireIdError::Stopped(stop) => Failure::Stopped(stop),
        _ => Failure::Fault(SHAPE),
    }
}

fn key(
    graph: &WireGraph,
    id: &filament_contract_model::CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Failure> {
    graph.key(id, bounds, storage).map_err(graph_failure)
}

fn reference(term: &CheckedTerm) -> Option<&filament_contract_model::CheckedNodeId> {
    match term {
        CheckedTerm::Reference { target } => Some(target),
        _ => None,
    }
}

/// The four bindings of a terminal body, in FR-476's order.
fn bindings(node: &CheckedSemanticNodeV2) -> Option<[&CheckedTerm; 4]> {
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        return None;
    };
    let mut values = members.iter().map(|member| match member {
        CheckedTerm::Binding { value, .. } => Some(&**value),
        _ => None,
    });
    let found = [
        values.next()??,
        values.next()??,
        values.next()??,
        values.next()??,
    ];
    values.next().is_none().then_some(found)
}

fn read_node(
    graph: &WireGraph,
    node: &CheckedSemanticNodeV2,
    ordinal: u32,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ReadTerminal, Failure> {
    let key = |id: &filament_contract_model::CheckedNodeId| key(graph, id, bounds, storage);
    let [model, mode, parameters, condition] = bindings(node).ok_or(SHAPE)?;
    let model = key(reference(model).ok_or(SHAPE)?)?;
    let CheckedTerm::Literal {
        value_kind: LiteralKind::Text,
        value: mode,
        ..
    } = mode
    else {
        return Err(SHAPE.into());
    };
    let CheckedTerm::Aggregate { members, .. } = parameters else {
        return Err(SHAPE.into());
    };
    let declaration = match mode.as_str() {
        Some("any") => ReadTerminalDeclaration::Any,
        Some("when") => ReadTerminalDeclaration::When {
            parameter: members
                .first()
                .map(|member| key(reference(member).ok_or(SHAPE)?))
                .transpose()?,
            condition: key(reference(condition).ok_or(SHAPE)?)?,
        },
        _ => return Err(SHAPE.into()),
    };
    Ok(ReadTerminal {
        node: key(&node.node_id)?,
        model,
        ordinal,
        declaration,
    })
}

/// Every `terminal` node of `package`, one per admitted terminal row, in the
/// rows' order: the model node's structural key, then the terminal node's
/// (FSpec FR-476-AC-6). A model with several terminal nodes has one entry
/// each, told apart by [`ReadTerminal::ordinal`].
///
/// # Errors
///
/// [`InternalFault`] when an admitted node has a shape IR's reader admits and
/// this read does not expect; the outer [`Stop`] when the caller's bounds or
/// storage owner stop the read.
pub fn read_terminals(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Vec<ReadTerminal>, InternalFault>, Stop> {
    split(terminals_in(package, bounds, storage))
}

fn terminals_in(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ReadTerminal>, Failure> {
    let nodes = &package.resolved_graph().nodes;
    let graph = WireGraph::new(nodes.iter().map(|node| &node.node_id), bounds, storage)
        .map_err(graph_failure)?;
    let mut terminals = BTreeMap::new();
    for node in nodes.iter().filter(|node| is_terminal(node)) {
        terminals.insert(key(&graph, &node.node_id, bounds, storage)?, node);
    }
    let mut read = Vec::new();
    for row in package.terminal_rows() {
        let node = terminals
            .get(&key(&graph, &row.node, bounds, storage)?)
            .ok_or(SHAPE)?;
        read.push(read_node(&graph, node, row.ordinal, bounds, storage)?);
    }
    Ok(read)
}

/// The intended terminal states of the terminal row (`model`, `ordinal`):
/// [`ReadTerminalDeclaration::None`] when the package holds no such row.
///
/// # Errors
///
/// As [`read_terminals`].
pub fn read_terminal(
    package: &CheckedPackageV2,
    model: &NodeKey,
    ordinal: u32,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<ReadTerminalDeclaration, InternalFault>, Stop> {
    Ok(read_terminals(package, bounds, storage)?.map(|terminals| {
        terminals
            .into_iter()
            .find(|terminal| &terminal.model == model && terminal.ordinal == ordinal)
            .map_or(ReadTerminalDeclaration::None, |terminal| {
                terminal.declaration
            })
    }))
}

/// One `terminal` declaration of a checked package as the package's emitted
/// node gives it: the mode comes from the node, and a `when` declaration's
/// checked predicate is the one the node's occurrence names.
#[derive(Clone, Debug)]
pub struct PackageTerminal<'p> {
    /// The model alias the declaration is on, a display label.
    pub model: &'p str,
    /// The identity of the domain package the model selects.
    pub package: &'p str,
    /// The declaration's `temporal`/`terminal` node.
    pub node: filament_exact::NodeKey,
    /// The declaration's ordinal among the declarations of models selecting
    /// the same identity, in terminal node key order (FR-411).
    pub ordinal: usize,
    /// The declared name.
    pub name: &'p str,
    /// The declaration.
    pub declaration: PackageTerminalDeclaration<'p>,
}

/// A [`PackageTerminal`]'s declaration.
#[derive(Clone, Copy, Debug)]
pub enum PackageTerminalDeclaration<'p> {
    /// Every terminal state is intended.
    Any,
    /// A terminal state is intended when the predicate holds at it.
    When(&'p filament_checked::model::terminal::CheckedTerminalPredicate),
}

/// Why a package's terminal declarations could not be resolved through its
/// terminal nodes.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TerminalResolveRefusal {
    /// A checked declaration has no node of its occurrence, or the node's
    /// mode is not the declaration's, or a terminal node has no checked
    /// declaration. `model` is the model alias, or the node for a node no
    /// declaration claims.
    #[error("the terminal nodes disagree with the checked declaration of {model}")]
    Disagrees {
        /// The model alias, or the node's identity.
        model: String,
    },
}

/// The `terminal` declarations of `package`, resolved through the
/// `temporal`/`terminal` nodes of its checked graph (FR-411, FSpec FR-476:
/// the node is the only carrier of the declaration). A declaration is
/// present exactly when the graph holds its node, ordered by the model
/// selection's identity then alias (FR-940), and
/// its mode is the node's. A `when` declaration's predicate is the checked
/// body the node's `claim` occurrence names, because a checked body cannot
/// be rebuilt from the wire.
///
/// # Errors
///
/// [`TerminalResolveRefusal`] when the nodes and the checked declarations do
/// not match.
pub fn resolve_terminals(
    package: &crate::CheckedPackage,
) -> Result<Vec<PackageTerminal<'_>>, TerminalResolveRefusal> {
    use fsl_semantics::check::TerminalMode;

    let nodes = package.checker_record().terminal_nodes();
    let mut resolved = Vec::new();
    let mut claimed = BTreeSet::new();
    for checked in package.checked().terminals() {
        let found = checked
            .occurrence()
            .and_then(|occurrence| nodes.iter().find(|node| &node.node == occurrence.node()));
        let declaration = match (found, checked.declaration()) {
            (None, TerminalDeclaration::None) => continue,
            (Some(node), TerminalDeclaration::Any) if node.mode == TerminalMode::Any => {
                PackageTerminalDeclaration::Any
            }
            (Some(node), TerminalDeclaration::When(predicate))
                if node.mode == TerminalMode::When =>
            {
                PackageTerminalDeclaration::When(predicate)
            }
            _ => return Err(disagrees(checked.model())),
        };
        if let Some(node) = found {
            claimed.insert(node.node.clone());
        }
        resolved.push(PackageTerminal {
            model: checked.model(),
            package: checked.package(),
            ordinal: 0,
            node: found
                .map(|node| node.node.clone())
                .ok_or_else(|| disagrees(checked.model()))?,
            name: checked.name().unwrap_or("terminal"),
            declaration,
        });
    }
    // FR-124-AC-11: aliases and source placement do not affect a declaration's
    // ordinal; both routes order each identity's terminals by node key.
    resolved.sort_by(|left, right| (left.package, &left.node).cmp(&(right.package, &right.node)));
    let mut ordinals = std::collections::BTreeMap::<&str, usize>::new();
    for terminal in &mut resolved {
        let ordinal = ordinals.entry(terminal.package).or_default();
        terminal.ordinal = *ordinal;
        *ordinal += 1;
    }
    if let Some(orphan) = nodes.iter().find(|node| !claimed.contains(&node.node)) {
        return Err(disagrees(&fsl_foundation::identity_text::node_for_message(
            &orphan.node,
        )));
    }
    Ok(resolved)
}

fn disagrees(model: &str) -> TerminalResolveRefusal {
    TerminalResolveRefusal::Disagrees {
        model: model.to_owned(),
    }
}
