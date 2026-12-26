// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-488 "Outputs" (TC-1266): the I2 lookup of a hyper clause's root from an
//! admitted `filament.checked-package/v2`.
//!
//! Each `claim` occurrence of a `claim`/`hyperproperty` node is one
//! declaration of the clause: its identity triple is `[node, "claim",
//! ordinal]` (an O-07 occurrence key), the `clause` member of FR-315's
//! `HyperProductIdentity`. Its body wrapper is the `temporal`/
//! `temporal_clause` node the node's `body` binding references, which is
//! no clause root of its own ([`super::clause_roots`] skips it).
//!
//! A triple naming a node the package does not hold, a node that is not a
//! `claim`/`hyperproperty` node, or an occurrence the node does not carry
//! is [`HyperRootUnresolved`]: a lookup result, not an FR-370 refusal.

use super::unless_stopped;
use crate::wire_id::WireGraph;
use ix_trace_rs::implements;

use std::collections::BTreeSet;

use filament_contract_model::{
    CheckedNodeKind, CheckedNodeTag, CheckedOccurrenceRole, CheckedPackageV2,
    CheckedSemanticNodeV2, CheckedTerm, ClaimForm,
};

use filament_contract_model::CheckedNodeId;
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;

use filament_semantic_value::catalog::InternalFault;

/// One declaration of an admitted hyper clause: its identity triple and its
/// body wrapper node (FR-488 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperRoot {
    occurrence: OccurrenceKey,
    body: Option<NodeKey>,
}

impl HyperRoot {
    /// The identity triple `[node, "claim", ordinal]`.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The `temporal`/`temporal_clause` node the clause's `body` binding
    /// references, or `None` for a node whose body names none.
    pub fn body(&self) -> Option<&NodeKey> {
        self.body.as_ref()
    }
}

/// `hyper-root-unresolved`: a looked-up hyper root names no `claim`
/// occurrence of a `claim`/`hyperproperty` node of the package (FR-488
/// "Outputs").
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("hyper root {root_text} names no hyper clause of the package", root_text = fsl_foundation::identity_text::occurrence_for_message(.root))]
pub struct HyperRootUnresolved {
    /// The looked-up triple.
    pub root: OccurrenceKey,
}

impl HyperRootUnresolved {
    /// The lookup refusal's tag.
    pub const TAG: &'static str = "hyper-root-unresolved";
}

/// A broken invariant between IR's admission and this lookup.
const NODE_ID_FAULT: InternalFault =
    InternalFault::new("I2", "admitted-node-id-is-a-structural-node-id");

/// Whether `node` is a `claim`/`hyperproperty` node.
fn is_hyper(node: &CheckedSemanticNodeV2) -> bool {
    CheckedNodeTag::from_wire(&node.node_tag)
        .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
        == Some(CheckedNodeKind::Claim(ClaimForm::Hyperproperty))
}

/// The node id the `body` binding of the hyper node `node` references. The
/// binding's wire name is the one place the written text is read (FR-064's
/// string-edge): FR-402 names the member `body`.
#[ix_trace_rs::string_edge]
fn body_id(node: &CheckedSemanticNodeV2) -> Option<&CheckedNodeId> {
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        return None;
    };
    members.iter().find_map(|member| match member {
        CheckedTerm::Binding { name, value, .. } if &**name == "body" => match &**value {
            CheckedTerm::Reference { target } => Some(target),
            _ => None,
        },
        _ => None,
    })
}

#[implements("FR-621-AC-31")]
pub(crate) fn emitted_wrapper(
    graph: &WireGraph,
    holder: usize,
    node: &CheckedSemanticNodeV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Option<NodeKey>, InternalFault>, Stop> {
    if !is_hyper(node) {
        return Ok(Ok(None));
    }
    Ok(match body_id(node) {
        Some(body) => unless_stopped(graph.key_in_row(holder, body, bounds, storage), || {
            NODE_ID_FAULT
        })?
        .map(Some),
        None => Ok(None),
    })
}

#[implements("FR-621-AC-31")]
pub(crate) fn emitted_identity(
    node: &CheckedSemanticNodeV2,
) -> Option<fsl_package_base::EmissionIdentity> {
    is_hyper(node).then(|| {
        fsl_package_base::internal::emission_identity(
            fsl_package_base::EmissionIdentityKind::Hyper,
            None,
        )
    })
}

/// The node ids of the body wrappers of every hyper clause of `package`:
/// `temporal`/`temporal_clause` nodes that are no clause of their own.
pub(crate) fn wrappers(package: &CheckedPackageV2) -> BTreeSet<CheckedNodeId> {
    package
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| is_hyper(node))
        .filter_map(|node| body_id(node).cloned())
        .collect()
}

fn root(
    node: &NodeKey,
    ordinal: u64,
    body: Option<NodeKey>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<HyperRoot, Stop> {
    Ok(HyperRoot {
        occurrence: OccurrenceKey::new(
            node.clone(),
            crate::exact::origin(
                CheckedOccurrenceRole::Claim.as_wire(),
                ordinal,
                bounds,
                storage,
            )?,
        ),
        body,
    })
}

/// The key of the node `node`'s `body` binding references, `None` when it
/// names none or no structural node.
fn body_key(
    graph: &WireGraph,
    node: &CheckedSemanticNodeV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<NodeKey>, Stop> {
    match body_id(node) {
        Some(body) => Ok(unless_stopped(graph.key(body, bounds, storage), || ())?.ok()),
        None => Ok(None),
    }
}

/// Every declaration of every hyper clause of `package`: one [`HyperRoot`]
/// per `claim` occurrence, in graph order and then occurrence order.
///
/// # Errors
/// A broken admission invariant (inner); a stop of `bounds` or `storage`
/// (outer).
pub fn hyper_roots(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Vec<HyperRoot>, InternalFault>, Stop> {
    let mut roots = Vec::new();
    let graph = match unless_stopped(super::wire_graph(package, bounds, storage), || {
        NODE_ID_FAULT
    })? {
        Ok(graph) => graph,
        Err(fault) => return Ok(Err(fault)),
    };
    for (node, id) in package
        .resolved_graph()
        .nodes
        .iter()
        .zip(graph.keys())
        .filter(|(node, _)| is_hyper(node))
    {
        let body = body_key(&graph, node, bounds, storage)?;
        for occurrence in &node.occurrences {
            if occurrence.role == CheckedOccurrenceRole::Claim {
                roots.push(root(id, occurrence.ordinal, body.clone(), bounds, storage)?);
            }
        }
    }
    Ok(Ok(roots))
}

/// Resolve the hyper root `triple` in `package`: the declaration it names,
/// or [`HyperRootUnresolved`] at `triple`.
///
/// # Errors
/// [`HyperRootUnresolved`] (inner); a stop of `bounds` or `storage` (outer).
pub fn resolve_hyper_root(
    package: &CheckedPackageV2,
    triple: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<HyperRoot, HyperRootUnresolved>, Stop> {
    let unresolved = || HyperRootUnresolved {
        root: triple.clone(),
    };
    let Ok(graph) = unless_stopped(super::wire_graph(package, bounds, storage), unresolved)? else {
        return Ok(Err(unresolved()));
    };
    let Some(node) = graph
        .index_of(triple.node())
        .and_then(|at| {
            package
                .resolved_graph()
                .nodes
                .get(usize::try_from(at).ok()?)
        })
        .filter(|node| is_hyper(node))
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
    let body = body_key(&graph, node, bounds, storage)?;
    Ok(Ok(root(
        triple.node(),
        occurrence.ordinal,
        body,
        bounds,
        storage,
    )?))
}
