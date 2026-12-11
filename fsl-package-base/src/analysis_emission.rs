// SPDX-License-Identifier: AGPL-3.0-or-later
//! The emitter's complete node-index graph when temporal bindings cannot
//! finish. This graph supplies result identity conversion, never evaluation.

use std::collections::BTreeMap;

use crate::wire_id::WireGraph;
use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

use crate::{Emission, EmitRefusal};
use crate::{EmissionIdentity, EmissionIdentityKind};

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

impl EmissionGraph {
    pub(crate) fn from_parts(
        graph: WireGraph,
        unavailable: BTreeMap<NodeKey, EmitRefusal>,
        identities: Vec<(OccurrenceKey, EmissionIdentity, usize)>,
    ) -> Self {
        Self {
            graph,
            unavailable,
            identities: identities
                .into_iter()
                .map(|(occurrence, identity, holder)| IdentityRow {
                    occurrence,
                    identity,
                    holder,
                })
                .collect(),
        }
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
    #[cfg(feature = "test-support")]
    #[implements("FR-621-AC-31")]
    pub fn graph(&self) -> &WireGraph {
        &self.graph
    }

    /// Each unavailable declaration and its original typed emission cause.
    #[cfg(feature = "test-support")]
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
