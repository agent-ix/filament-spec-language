// SPDX-License-Identifier: AGPL-3.0-or-later
//! The emitter's complete node-index graph when temporal bindings cannot
//! finish. This graph supplies result identity conversion, never evaluation.

use std::collections::BTreeMap;

use crate::emit::{order_metadata, reserve_metadata_slot, UseProducerBudget};
use filament_contract_model::{
    CheckedNodeKind, CheckedNodeTag, CheckedOccurrenceRole, CheckedSemanticNodeV2, ClaimForm,
    NativeJoinChargeKind,
};
use filament_exact::{Cancel, NodeKey, Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::wire_id::WireGraph;
use fsl_semantics::check::SourceUseLocus;
use ix_trace_rs::implements;

use crate::{Emission, EmitRefusal};

/// The source emitter's outcome for an analysis request (FR-621).
#[derive(Clone)]
#[allow(
    clippy::large_enum_variant,
    reason = "keep successful emission on its existing allocation path"
)]
pub enum AnalysisEmission {
    /// Complete package bytes, eligible for ordinary strict read-back.
    Complete(Emission),
    /// The complete canonical node graph is available, but one or more
    /// temporal declarations lack their configured clock selection.
    GraphOnly {
        /// The full original graph and unavailable declaration identities.
        graph: EmissionGraph,
        /// The ordinary emitter's first typed refusal, in its own order.
        refusal: EmitRefusal,
    },
    /// No complete graph is available for result identity conversion.
    Refused(EmitRefusal),
}

/// A full canonical emission graph with its unavailable declarations.
///
/// No declaration is removed and no index is reassigned. This value is not
/// an admitted checked package and cannot provide an engine's byte facts.
#[derive(Clone)]
pub struct EmissionGraph {
    pub(crate) graph: WireGraph,
    pub(crate) unavailable: BTreeMap<NodeKey, EmitRefusal>,
    identities: Vec<IdentityRow>,
}

#[derive(Clone)]
struct IdentityRow {
    occurrence: OccurrenceKey,
    identity: EmissionIdentity,
    holder: usize,
}

struct Wrapper {
    key: NodeKey,
    holder: usize,
}

/// The declaration kind of a retained source identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EmissionIdentityKind {
    /// A declared temporal clause, excluding hyper body wrappers.
    Temporal,
    /// A state-graph claim.
    StateGraph,
    /// An assembled hyper claim.
    Hyper,
}

/// Identity-only metadata from one final emitted declaration.
#[derive(Clone)]
pub struct EmissionIdentity {
    kind: EmissionIdentityKind,
    over: Option<NodeKey>,
    captures: Vec<Option<NodeKey>>,
}

impl EmissionIdentity {
    #[implements("FR-621-AC-31")]
    pub(crate) fn new(kind: EmissionIdentityKind, over: Option<NodeKey>) -> Self {
        Self {
            kind,
            over,
            captures: Vec::new(),
        }
    }

    /// The declaration's actual emitted `over` parameter identity, if any.
    #[implements("FR-621-AC-31")]
    pub fn over(&self) -> Option<&NodeKey> {
        self.over.as_ref()
    }

    /// Reachable capture parameter nodes, in declaration order.
    pub fn captures(&self) -> &[Option<NodeKey>] {
        &self.captures
    }
}

impl EmissionGraph {
    #[implements("FR-621-AC-31", "FR-277-AC-16")]
    pub(crate) fn from_emitted_nodes(
        graph: WireGraph,
        unavailable: BTreeMap<NodeKey, EmitRefusal>,
        nodes: &[CheckedSemanticNodeV2],
        cancel: &Cancel,
        budget: &mut impl UseProducerBudget,
    ) -> Result<Self, EmitRefusal> {
        let poll = || match cancel.poll().then(|| cancel.cause()).flatten() {
            Some(cause) => Err(EmitRefusal::Cancelled { cause }),
            None => Ok(()),
        };
        let mut wrappers = Vec::<Wrapper>::new();
        for (holder, node) in nodes.iter().enumerate() {
            let locus = SourceUseLocus::CanonicalNode(holder);
            budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
            poll()?;
            if let Some(wrapper) = crate::checked_v2::emitted_hyper_wrapper(&graph, holder, node)
                .map_err(|_| EmitRefusal::SourceMapInvariant)?
            {
                reserve_metadata_slot(&mut wrappers, budget, locus)?;
                wrappers.push(Wrapper {
                    key: wrapper,
                    holder,
                });
            }
        }
        order_metadata(&mut wrappers, budget, &mut |left, right, budget| {
            budget.charge(
                NativeJoinChargeKind::Work,
                1,
                SourceUseLocus::CanonicalNode(left.holder),
            )?;
            Ok(left.key.cmp(&right.key))
        })?;
        let mut identities = Vec::<IdentityRow>::new();
        for (holder, node) in nodes.iter().enumerate() {
            let locus = SourceUseLocus::CanonicalNode(holder);
            budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
            poll()?;
            let key = graph
                .keys()
                .get(holder)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            if is_wrapper(&wrappers, key, budget, locus)? {
                continue;
            }
            // The state-root parser finds the actual claim occurrence.
            if CheckedNodeTag::from_wire(&node.node_tag)
                .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
                == Some(CheckedNodeKind::Claim(ClaimForm::StateGraph))
            {
                budget.charge(
                    NativeJoinChargeKind::Work,
                    node.occurrences.len() as u128,
                    locus,
                )?;
            }
            let identity = if let Some(identity) =
                crate::checked_v2::emitted_clause_identity(&graph, holder, node)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?
            {
                Some(identity)
            } else if let Some(identity) =
                crate::checked_v2::emitted_state_graph_identity(&graph, holder, node)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?
            {
                Some(identity)
            } else {
                crate::checked_v2::emitted_hyper_identity(node)
            };
            let Some(mut identity) = identity else {
                continue;
            };
            if identity.kind == EmissionIdentityKind::Temporal {
                identity.captures = crate::checked_v2::capture_parameters(&graph, nodes, holder)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?;
            }
            for occurrence in &node.occurrences {
                budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
                if occurrence.role != CheckedOccurrenceRole::Claim {
                    continue;
                }
                reserve_metadata_slot(&mut identities, budget, locus)?;
                let role = copy_role(
                    crate::checked_v2::role_spelling(&occurrence.role),
                    budget,
                    locus,
                )?;
                let occurrence = OccurrenceKey::new(
                    key.clone(),
                    Origin::new(Role::new(role), occurrence.ordinal),
                );
                identities.push(IdentityRow {
                    occurrence,
                    identity: identity.clone(),
                    holder,
                });
            }
        }
        order_metadata(&mut identities, budget, &mut |left, right, budget| {
            budget.charge(
                NativeJoinChargeKind::Work,
                1,
                SourceUseLocus::CanonicalNode(left.holder),
            )?;
            Ok(left.occurrence.cmp(&right.occurrence))
        })?;
        for pair in identities.windows(2) {
            budget.charge(
                NativeJoinChargeKind::Work,
                1,
                SourceUseLocus::CanonicalNode(pair[1].holder),
            )?;
            if pair[0].occurrence == pair[1].occurrence {
                return Err(EmitRefusal::SourceMapInvariant);
            }
        }
        Ok(Self {
            graph,
            unavailable,
            identities,
        })
    }

    /// Resolve an exact available declaration without supplying an evaluation view.
    ///
    /// # Errors
    /// The original emission refusal when that declared root is unavailable.
    #[implements("FR-621-AC-31")]
    pub fn identity(
        &self,
        kind: EmissionIdentityKind,
        occurrence: &OccurrenceKey,
    ) -> Result<Option<&EmissionIdentity>, &EmitRefusal> {
        let Ok(index) = self
            .identities
            .binary_search_by(|row| row.occurrence.cmp(occurrence))
        else {
            return Ok(None);
        };
        let identity = &self.identities[index].identity;
        if identity.kind != kind {
            return Ok(None);
        }
        if let Some(refusal) = self.unavailable.get(occurrence.node()) {
            return Err(refusal);
        }
        Ok(Some(identity))
    }
    /// The original full node-index graph, after canonical rekeying.
    #[implements("FR-621-AC-31")]
    pub fn graph(&self) -> &WireGraph {
        &self.graph
    }

    /// Each unavailable declaration and its original typed emission cause.
    #[implements("FR-621-AC-31")]
    pub fn unavailable(&self) -> &BTreeMap<NodeKey, EmitRefusal> {
        &self.unavailable
    }

    /// Move the full graph and unavailable declarations into their consumer.
    #[implements("FR-621-AC-31")]
    pub fn into_parts(self) -> (WireGraph, BTreeMap<NodeKey, EmitRefusal>) {
        (self.graph, self.unavailable)
    }
}

#[implements("FR-621-AC-31", "FR-277-AC-16")]
fn is_wrapper(
    wrappers: &[Wrapper],
    key: &NodeKey,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<bool, EmitRefusal> {
    let (mut low, mut high) = (0, wrappers.len());
    while low < high {
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        let middle = low + (high - low) / 2;
        match wrappers[middle].key.cmp(key) {
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Greater => high = middle,
            std::cmp::Ordering::Equal => return Ok(true),
        }
    }
    Ok(false)
}

#[implements("FR-277-AC-16")]
fn copy_role(
    role: &str,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<String, EmitRefusal> {
    budget.text_copy(role, locus)?;
    let mut copied = String::new();
    copied
        .try_reserve_exact(role.len())
        .map_err(|_| EmitRefusal::UseLocationAllocation {
            requested: role.len() as u128,
            locus,
        })?;
    copied.push_str(role);
    Ok(copied)
}
