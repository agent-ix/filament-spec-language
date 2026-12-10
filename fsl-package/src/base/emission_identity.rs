// SPDX-License-Identifier: AGPL-3.0-or-later
//! The identity of one emitted declaration (FR-621), which the writer records
//! and the package-route roots build from the bytes.

use filament_exact::NodeKey;
use ix_trace_rs::implements;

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
    pub(crate) kind: EmissionIdentityKind,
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
