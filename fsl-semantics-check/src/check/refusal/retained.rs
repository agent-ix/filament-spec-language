// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-retaining handles for checker refusals held by a checked graph.

use std::sync::Arc;

use super::{ProtocolCheckRefusal, SemanticCheckRefusal};

/// An owned checker refusal or a validated entry in its graph's retained source.
#[derive(Clone, Debug)]
pub struct RetainedCheckRefusal(Source);

#[derive(Clone, Debug)]
enum Source {
    Owned(Arc<SemanticCheckRefusal>),
    Unit {
        source: Arc<Vec<SemanticCheckRefusal>>,
        index: usize,
    },
    Protocol {
        source: Arc<Vec<ProtocolCheckRefusal>>,
        protocol: usize,
        index: usize,
    },
}

impl RetainedCheckRefusal {
    pub(in crate::check) fn unit(
        source: Arc<Vec<SemanticCheckRefusal>>,
        index: usize,
    ) -> Option<Self> {
        source.get(index)?;
        Some(Self(Source::Unit { source, index }))
    }

    pub(in crate::check) fn protocol(
        source: Arc<Vec<ProtocolCheckRefusal>>,
        protocol: usize,
        index: usize,
    ) -> Option<Self> {
        source.get(protocol)?.refusals.get(index)?;
        Some(Self(Source::Protocol {
            source,
            protocol,
            index,
        }))
    }
}

impl From<SemanticCheckRefusal> for RetainedCheckRefusal {
    fn from(refusal: SemanticCheckRefusal) -> Self {
        Self(Source::Owned(Arc::new(refusal)))
    }
}

impl AsRef<SemanticCheckRefusal> for RetainedCheckRefusal {
    fn as_ref(&self) -> &SemanticCheckRefusal {
        match &self.0 {
            Source::Owned(refusal) => refusal,
            // The immutable source and validated indices are retained together.
            Source::Unit { source, index } => &source[*index],
            Source::Protocol {
                source,
                protocol,
                index,
            } => &source[*protocol].refusals[*index],
        }
    }
}

impl std::ops::Deref for RetainedCheckRefusal {
    type Target = SemanticCheckRefusal;

    fn deref(&self) -> &Self::Target {
        self.as_ref()
    }
}
