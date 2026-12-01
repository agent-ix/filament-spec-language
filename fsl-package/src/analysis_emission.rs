// SPDX-License-Identifier: AGPL-3.0-or-later
//! The emitter's complete node-index graph when temporal bindings cannot
//! finish. This graph supplies result identity conversion, never evaluation.

use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::{CheckedOccurrenceRole, CheckedSemanticNodeV2};
use filament_exact::{Cancel, NodeKey, Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::wire_id::WireGraph;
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
    identities: BTreeMap<OccurrenceKey, EmissionIdentity>,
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
}

impl EmissionIdentity {
    #[implements("FR-621-AC-31")]
    pub(crate) fn new(kind: EmissionIdentityKind, over: Option<NodeKey>) -> Self {
        Self { kind, over }
    }

    /// The declaration's actual emitted `over` parameter identity, if any.
    #[implements("FR-621-AC-31")]
    pub fn over(&self) -> Option<&NodeKey> {
        self.over.as_ref()
    }
}

impl EmissionGraph {
    #[implements("FR-621-AC-31")]
    pub(crate) fn from_emitted_nodes(
        graph: WireGraph,
        unavailable: BTreeMap<NodeKey, EmitRefusal>,
        nodes: &[CheckedSemanticNodeV2],
        cancel: &Cancel,
    ) -> Result<Self, EmitRefusal> {
        let poll = || match cancel.poll().then(|| cancel.cause()).flatten() {
            Some(cause) => Err(EmitRefusal::Cancelled { cause }),
            None => Ok(()),
        };
        let mut wrappers = BTreeSet::new();
        for (holder, node) in nodes.iter().enumerate() {
            poll()?;
            if let Some(wrapper) = crate::checked_v2::emitted_hyper_wrapper(&graph, holder, node)
                .map_err(|_| EmitRefusal::SourceMapInvariant)?
            {
                wrappers.insert(wrapper);
            }
        }
        let mut identities = BTreeMap::new();
        for (holder, node) in nodes.iter().enumerate() {
            poll()?;
            let key = graph
                .keys()
                .get(holder)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            if wrappers.contains(key) {
                continue;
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
            let Some(identity) = identity else { continue };
            for occurrence in node
                .occurrences
                .iter()
                .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Claim)
            {
                let occurrence = OccurrenceKey::new(
                    key.clone(),
                    Origin::new(
                        Role::new(crate::checked_v2::role_spelling(&occurrence.role)),
                        occurrence.ordinal,
                    ),
                );
                if identities.insert(occurrence, identity.clone()).is_some() {
                    return Err(EmitRefusal::SourceMapInvariant);
                }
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
        let Some(identity) = self
            .identities
            .get(occurrence)
            .filter(|identity| identity.kind == kind)
        else {
            return Ok(None);
        };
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
