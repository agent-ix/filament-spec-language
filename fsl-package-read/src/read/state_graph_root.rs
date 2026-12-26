// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-410 "Outputs" and "Behavior" (TC-1140): the I2 lookup of a state-graph
//! claim from an admitted `filament.checked-package/v2`.
//!
//! Each `claim` occurrence of a `claim`/`state_graph` node is one declaration
//! of the claim: its identity triple is `[node, "claim", ordinal]` (an O-07
//! occurrence key), and the node's body (FSpec FR-475) gives its form, its
//! `from` and `target` predicate nodes and its `over` node. The lookup is
//! separate from [`super::resolve_clause_root`]: each accepts only its own
//! node form, so the temporal lookup returns `clause-root-unresolved` for a
//! state-graph triple and this one does for a temporal clause's.
//!
//! A triple naming a node the package does not hold, a node that is not a
//! `claim`/`state_graph` node, or an occurrence the node does not carry
//! (another role, another ordinal) is [`ClauseRootUnresolved`], a lookup
//! result and not a package refusal.

use ix_trace_rs::implements;

use filament_contract_model::{
    CheckedNodeKind, CheckedNodeTag, CheckedOccurrenceRole, CheckedPackageV2,
    CheckedSemanticNodeV2, CheckedTerm, ClaimForm,
};

use crate::wire_id::{WireGraph, WireIdError};
use filament_contract_model::CheckedNodeId;
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;

use super::ClauseRootUnresolved;

/// The form of an admitted state-graph claim (FSpec FR-475 `kind`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StateGraphKind {
    /// `possible`.
    Possible,
    /// `always-possible`.
    AlwaysPossible,
    /// `unique-path`.
    UniquePath,
}

/// One declaration of an admitted state-graph claim: its identity triple, its
/// form, its predicates and its `over` node (FR-410 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateGraphRoot {
    occurrence: OccurrenceKey,
    kind: StateGraphKind,
    over: Option<NodeKey>,
    from: Option<NodeKey>,
    target: NodeKey,
}

impl StateGraphRoot {
    /// The identity triple `[node, "claim", ordinal]`.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The claim's form.
    pub fn kind(&self) -> StateGraphKind {
        self.kind
    }

    /// The `value`/`parameter` node of the `over` parameter, or `None` for a
    /// claim written without one.
    pub fn over(&self) -> Option<&NodeKey> {
        self.over.as_ref()
    }

    /// The predicate node of `from`, or `None` for `possible`.
    pub fn from(&self) -> Option<&NodeKey> {
        self.from.as_ref()
    }

    /// The predicate node of `target` (`unique path`'s `Y`).
    pub fn target(&self) -> &NodeKey {
        &self.target
    }
}

/// A broken invariant between IR's admission and this lookup.
const NODE_ID_FAULT: InternalFault =
    InternalFault::new("I2", "admitted-node-id-is-a-structural-node-id");

/// A broken invariant between IR's admission of the body and this reading.
const BODY_FAULT: InternalFault = InternalFault::new("I2", "admitted-state-graph-body-is-read");

/// Whether `node` is a `claim`/`state_graph` node.
fn is_state_graph(node: &CheckedSemanticNodeV2) -> bool {
    CheckedNodeTag::from_wire(&node.node_tag)
        .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
        == Some(CheckedNodeKind::Claim(ClaimForm::StateGraph))
}

/// What one binding of the body holds: a reference's target, or an empty
/// aggregate (`None`).
#[derive(Clone, Copy)]
enum Slot<'a> {
    Reference(&'a CheckedNodeId),
    Empty,
    Other,
}

/// The slot of the body binding `name`, and the literal text of `kind`.
/// The bindings' wire names are the one place the written text is read
/// (FR-064's string-edge): FSpec FR-475 names them `kind`, `over`, `from`
/// and `target`.
#[ix_trace_rs::string_edge]
fn binding<'a>(node: &'a CheckedSemanticNodeV2, name: &str) -> Option<&'a CheckedTerm> {
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        return None;
    };
    members.iter().find_map(|member| match member {
        CheckedTerm::Binding {
            name: bound, value, ..
        } if &**bound == name => Some(&**value),
        _ => None,
    })
}

fn slot<'a>(node: &'a CheckedSemanticNodeV2, name: &str) -> Option<Slot<'a>> {
    Some(match binding(node, name)? {
        CheckedTerm::Reference { target } => Slot::Reference(target),
        CheckedTerm::Aggregate { members, .. } if members.is_empty() => Slot::Empty,
        _ => Slot::Other,
    })
}

#[ix_trace_rs::string_edge]
fn kind_of(node: &CheckedSemanticNodeV2) -> Option<StateGraphKind> {
    let CheckedTerm::Literal { value, .. } = binding(node, "kind")? else {
        return None;
    };
    match value.as_str()? {
        "possible" => Some(StateGraphKind::Possible),
        "always-possible" => Some(StateGraphKind::AlwaysPossible),
        "unique-path" => Some(StateGraphKind::UniquePath),
        _ => None,
    }
}

/// A reading's broken admission invariant, or the caller's stop.
enum Failure {
    Fault(InternalFault),
    Stopped(Stop),
}

impl From<InternalFault> for Failure {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for Failure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A reading split into the caller's stop (outer) and its fault (inner).
fn split<T>(result: Result<T, Failure>) -> Result<Result<T, InternalFault>, Stop> {
    match result {
        Ok(value) => Ok(Ok(value)),
        Err(Failure::Fault(fault)) => Ok(Err(fault)),
        Err(Failure::Stopped(stop)) => Err(stop),
    }
}

#[implements("FR-621-AC-31")]
fn reference(
    node: &CheckedSemanticNodeV2,
    name: &str,
    resolve: &impl Fn(&CheckedNodeId) -> Result<NodeKey, WireIdError>,
) -> Result<Option<NodeKey>, Failure> {
    match slot(node, name) {
        Some(Slot::Reference(id)) => match resolve(id) {
            Ok(key) => Ok(Some(key)),
            Err(WireIdError::Stopped(stop)) => Err(stop.into()),
            Err(_) => Err(BODY_FAULT.into()),
        },
        Some(Slot::Empty) => Ok(None),
        Some(Slot::Other) | None => Err(BODY_FAULT.into()),
    }
}

/// The claim declared by `node`'s `claim` occurrence `ordinal`.
#[implements("FR-621-AC-31")]
fn root(
    graph: &WireGraph,
    node: &CheckedSemanticNodeV2,
    id: &NodeKey,
    ordinal: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<StateGraphRoot, Failure> {
    Ok(StateGraphRoot {
        occurrence: OccurrenceKey::new(
            id.clone(),
            crate::exact::origin(
                CheckedOccurrenceRole::Claim.as_wire(),
                ordinal,
                bounds,
                storage,
            )?,
        ),
        kind: kind_of(node).ok_or(BODY_FAULT)?,
        over: reference(node, "over", &|id| graph.key(id, bounds, storage))?,
        from: reference(node, "from", &|id| graph.key(id, bounds, storage))?,
        target: reference(node, "target", &|id| graph.key(id, bounds, storage))?
            .ok_or(BODY_FAULT)?,
    })
}

#[implements("FR-621-AC-31", "FR-277-AC-16")]
pub(crate) fn emitted_identity(
    graph: &WireGraph,
    holder: usize,
    node: &CheckedSemanticNodeV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Option<fsl_package_base::EmissionIdentity>, InternalFault>, Stop> {
    split((|| {
        if !is_state_graph(node) {
            return Ok(None);
        }
        if !node
            .occurrences
            .iter()
            .any(|occurrence| occurrence.role == CheckedOccurrenceRole::Claim)
        {
            return Ok(None);
        }
        graph.keys().get(holder).ok_or(NODE_ID_FAULT)?;
        let resolve = |id: &CheckedNodeId| graph.key_in_row(holder, id, bounds, storage);
        kind_of(node).ok_or(BODY_FAULT)?;
        let over = reference(node, "over", &resolve)?;
        reference(node, "from", &resolve)?;
        reference(node, "target", &resolve)?.ok_or(BODY_FAULT)?;
        Ok(Some(fsl_package_base::internal::emission_identity(
            fsl_package_base::EmissionIdentityKind::StateGraph,
            over,
        )))
    })())
}

/// The canonical graph of `package`: a key failure other than a stop is a
/// broken admission invariant.
fn graph_of(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<WireGraph, Failure> {
    match super::wire_graph(package, bounds, storage) {
        Ok(graph) => Ok(graph),
        Err(WireIdError::Stopped(stop)) => Err(stop.into()),
        Err(_) => Err(NODE_ID_FAULT.into()),
    }
}

/// Every declaration of every state-graph claim of `package`: one
/// [`StateGraphRoot`] per `claim` occurrence, in graph order and then
/// occurrence order.
///
/// # Errors
/// A broken admission invariant (inner); a stop of `bounds` or `storage`
/// (outer).
pub fn state_graph_roots(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Vec<StateGraphRoot>, InternalFault>, Stop> {
    split((|| {
        let mut roots = Vec::new();
        let graph = graph_of(package, bounds, storage)?;
        for (node, id) in package
            .resolved_graph()
            .nodes
            .iter()
            .zip(graph.keys())
            .filter(|(node, _)| is_state_graph(node))
        {
            for occurrence in node
                .occurrences
                .iter()
                .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Claim)
            {
                roots.push(root(&graph, node, id, occurrence.ordinal, bounds, storage)?);
            }
        }
        Ok(roots)
    })())
}

/// Resolve the state-graph claim `triple` in `package`: the declaration it
/// names, or [`ClauseRootUnresolved`] at `triple` when it names no `claim`
/// occurrence of a `claim`/`state_graph` node of the package (FR-410
/// "Behavior"). A body the reader admitted but this reading cannot follow is
/// an [`InternalFault`] in the middle `Result`; a stop of `bounds` or
/// `storage` is the outer one.
pub fn resolve_state_graph_root(
    package: &CheckedPackageV2,
    triple: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Result<StateGraphRoot, ClauseRootUnresolved>, InternalFault>, Stop> {
    let unresolved = || ClauseRootUnresolved {
        root: triple.clone(),
    };
    split((|| {
        let graph = graph_of(package, bounds, storage)?;
        let Some(node) = graph
            .index_of(triple.node())
            .and_then(|at| {
                package
                    .resolved_graph()
                    .nodes
                    .get(usize::try_from(at).ok()?)
            })
            .filter(|node| is_state_graph(node))
        else {
            return Ok(Err(unresolved()));
        };
        if CheckedOccurrenceRole::from_wire(triple.origin().role().as_str())
            != Some(CheckedOccurrenceRole::Claim)
        {
            return Ok(Err(unresolved()));
        }
        let Some(occurrence) = node.occurrences.iter().find(|occurrence| {
            occurrence.role == CheckedOccurrenceRole::Claim
                && occurrence.ordinal == triple.origin().ordinal()
        }) else {
            return Ok(Err(unresolved()));
        };
        root(
            &graph,
            node,
            triple.node(),
            occurrence.ordinal,
            bounds,
            storage,
        )
        .map(Ok)
    })())
}
