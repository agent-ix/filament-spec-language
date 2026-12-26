// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-454 "Outputs" and "Behavior" (TC-1202): the I2 lookup of a
//! schedulability claim from an admitted `filament.checked-package/v2`.
//!
//! Each `claim` occurrence of a `claim`/`schedulability` node is one
//! declaration of the claim: its identity triple is `[node, "claim",
//! ordinal]` (an O-07 occurrence key), and IR's typed view of the node (FSpec
//! FR-482) gives its kind, policy, `response` task and bound, and task set.
//! The lookup is separate from [`super::resolve_clause_root`] and
//! [`super::resolve_state_graph_root`]: each accepts only its own node form.
//!
//! A triple naming a node the package does not hold, a node that is not a
//! `claim`/`schedulability` node, or an occurrence the node does not carry
//! (another role, another ordinal) is [`ClauseRootUnresolved`], a lookup
//! result and not a package refusal.

use filament_contract_model::{
    CheckedNodeKind, CheckedNodeTag, CheckedOccurrenceRole, CheckedPackageV2,
    CheckedSchedulabilityClaimRef, CheckedSemanticNodeV2, ClaimForm,
};

use filament_exact::{Bounds, Stop, StorageBudget};

use super::unless_stopped;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

use super::ClauseRootUnresolved;

/// One declaration of an admitted schedulability claim: its identity triple
/// and IR's typed view of the claim and its task set (FR-454 "Outputs").
#[derive(Clone, Debug)]
pub struct SchedulabilityRoot<'a> {
    occurrence: OccurrenceKey,
    claim: CheckedSchedulabilityClaimRef<'a>,
}

impl<'a> SchedulabilityRoot<'a> {
    /// The identity triple `[node, "claim", ordinal]`.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The structural obligation identity of this claim occurrence (O-09).
    ///
    /// # Errors
    ///
    /// Returns the typed error when its occurrence ordinal exceeds `u32::MAX`.
    #[implements("FR-201-AC-87")]
    pub fn obligation_identity(
        &self,
    ) -> Result<crate::ObligationIdentity, crate::ObligationIdentityError> {
        crate::ObligationIdentity::from_claim_occurrence(&self.occurrence)
    }

    /// The admitted claim: kind, policy, `response` task and bound, and the
    /// task set.
    pub fn claim(&self) -> &CheckedSchedulabilityClaimRef<'a> {
        &self.claim
    }
}

/// A broken invariant between IR's admission and this lookup.
const NODE_ID_FAULT: InternalFault =
    InternalFault::new("I2", "admitted-node-id-is-a-structural-node-id");

/// Whether `node` is a `claim`/`schedulability` node.
fn is_schedulability(node: &CheckedSemanticNodeV2) -> bool {
    CheckedNodeTag::from_wire(&node.node_tag)
        .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
        == Some(CheckedNodeKind::Claim(ClaimForm::Schedulability))
}

fn triple(
    key: &filament_exact::NodeKey,
    ordinal: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OccurrenceKey, Stop> {
    Ok(OccurrenceKey::new(
        key.clone(),
        crate::exact::origin(
            CheckedOccurrenceRole::Claim.as_wire(),
            ordinal,
            bounds,
            storage,
        )?,
    ))
}

/// Every declaration of every schedulability claim of `package`: one
/// [`SchedulabilityRoot`] per `claim` occurrence, in IR's canonical order.
///
/// # Errors
/// A broken admission invariant (inner); a stop of `bounds` or `storage`
/// (outer).
pub fn schedulability_roots<'a>(
    package: &'a CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Vec<SchedulabilityRoot<'a>>, InternalFault>, Stop> {
    let graph = match unless_stopped(super::wire_graph(package, bounds, storage), || {
        NODE_ID_FAULT
    })? {
        Ok(graph) => graph,
        Err(fault) => return Ok(Err(fault)),
    };
    let mut roots = Vec::new();
    for claim in package.schedulability_claims() {
        let key = match unless_stopped(graph.key(claim.declaration(), bounds, storage), || {
            NODE_ID_FAULT
        })? {
            Ok(key) => key,
            Err(fault) => return Ok(Err(fault)),
        };
        roots.push(SchedulabilityRoot {
            occurrence: triple(&key, claim.occurrence().ordinal, bounds, storage)?,
            claim,
        });
    }
    Ok(Ok(roots))
}

/// Resolve the schedulability claim `triple` in `package`: the declaration
/// it names, or [`ClauseRootUnresolved`] at `triple` when it names no
/// `claim` occurrence of a `claim`/`schedulability` node of the package
/// (FR-454 "Behavior"). A broken admission invariant is the middle
/// `Result`; a stop of `bounds` or `storage` the outer one.
pub fn resolve_schedulability_root<'a>(
    package: &'a CheckedPackageV2,
    triple: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Result<SchedulabilityRoot<'a>, ClauseRootUnresolved>, InternalFault>, Stop> {
    let unresolved = || ClauseRootUnresolved {
        root: triple.clone(),
    };
    let graph = match unless_stopped(super::wire_graph(package, bounds, storage), || {
        NODE_ID_FAULT
    })? {
        Ok(graph) => graph,
        Err(fault) => return Ok(Err(fault)),
    };
    let Some(node) = graph
        .index_of(triple.node())
        .and_then(|at| {
            package
                .resolved_graph()
                .nodes
                .get(usize::try_from(at).ok()?)
        })
        .filter(|node| is_schedulability(node))
    else {
        return Ok(Ok(Err(unresolved())));
    };
    if CheckedOccurrenceRole::from_wire(triple.origin().role().as_str())
        != Some(CheckedOccurrenceRole::Claim)
    {
        return Ok(Ok(Err(unresolved())));
    }
    let found = package.schedulability_claims().find(|claim| {
        claim.declaration() == &node.node_id
            && claim.occurrence().ordinal == triple.origin().ordinal()
    });
    Ok(Ok(found.ok_or_else(unresolved).map(|claim| {
        SchedulabilityRoot {
            occurrence: triple.clone(),
            claim,
        }
    })))
}
