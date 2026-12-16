// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of one checked protocol (FR-400).
//!
//! The provider's protocol records carry no source spans or lowered terminal
//! node. They are kept here, one entry per checked
//! protocol at the protocol's index in `SourceCheckedGraph::protocols`, and within
//! it by the index of the record in the provider's own list: `channel_span(i)`
//! beside `channels()[i]`, and so on. No key is a node location.

use filament_exact::NodeKey;
use fsl_foundation::Span;

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct RequirementSite {
    pub(crate) span: Span,
    pub(crate) position: usize,
}

/// The FSL-only facts of one checked protocol.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ProtocolFacts {
    pub(crate) channel_spans: Vec<Span>,
    pub(crate) await_spans: Vec<Span>,
    pub(crate) compensation_spans: Vec<Span>,
    pub(crate) relationship_spans: Vec<Span>,
    pub(crate) requirement_sites: Vec<RequirementSite>,
    pub(crate) terminal_node: Option<NodeKey>,
}

impl ProtocolFacts {
    /// The span of the channel at `index` of `CheckedProtocol::channels`.
    pub fn channel_span(&self, index: usize) -> Option<Span> {
        self.channel_spans.get(index).copied()
    }

    /// The span of the `await` at `index` of `CheckedProtocol::awaits`.
    pub fn await_span(&self, index: usize) -> Option<Span> {
        self.await_spans.get(index).copied()
    }

    /// The span of the compensation template at `index` of
    /// `CheckedObligations::compensations`.
    pub fn compensation_span(&self, index: usize) -> Option<Span> {
        self.compensation_spans.get(index).copied()
    }

    /// The span of the relationship at `index` of
    /// `CheckedProtocol::relationships`.
    pub fn relationship_span(&self, index: usize) -> Option<Span> {
        self.relationship_spans.get(index).copied()
    }

    /// The span of the requirement at `index` of
    /// `CheckedProtocol::requirements`.
    pub fn requirement_span(&self, index: usize) -> Option<Span> {
        self.requirement_sites.get(index).map(|site| site.span)
    }

    /// The first authored position of the indexed checked requirement.
    pub fn requirement_position(&self, index: usize) -> Option<usize> {
        self.requirement_sites.get(index).map(|site| site.position)
    }

    /// FR-205-AC-1: the lowered terminal obligation node, when the protocol
    /// declares one.
    pub fn terminal_node(&self) -> Option<NodeKey> {
        self.terminal_node.clone()
    }
}
