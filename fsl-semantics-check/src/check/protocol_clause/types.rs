// SPDX-License-Identifier: AGPL-3.0-or-later
//! The S3-level [`BoundAttempt`] and the [`ProtocolDraft`] a checked protocol
//! is built on until it is published (FR-113 Outputs, FR-114 Outputs).
//!
//! The published record is `filament_checked::model::protocol::CheckedProtocol`;
//! the FSL-only facts that go with it are a
//! [`ProtocolFacts`](crate::check::source_facts::ProtocolFacts).

use crate::check::protocol_slots::SlotsDraft;
use crate::check::source_facts::ProtocolFacts;
use filament_checked::construct;
use filament_checked::model::operation::ClauseOperation;
use filament_checked::model::population::PopulationDomain;
use filament_checked::model::protocol::{
    CausalEdge, CheckedAttempt, CheckedAwait, CheckedChannel, CheckedControlTree, CheckedMemory,
    CheckedObligations, CheckedOperationNodes, CheckedOutstanding, CheckedOwner, CheckedParallel,
    CheckedProtocol, CheckedRecommendation, CheckedRelationship, CheckedRequirement, CheckedRole,
    CheckedScheduling, CheckedTerminalMember, CheckedVia, ProtocolNodeId,
};
use filament_semantic_value::quantity::UnitTable;
use fsl_foundation::Span;

/// One protocol `attempt` FR-114's own S3 binding checked: its resolved
/// operation (already resolved by the FR-091 assembler, `AttemptDeclaration`
/// -- this only checks its `contracts` list against it) and each `contracts`
/// entry's own index into the package's `state_clauses`, in list order.
/// Everything S4 ([`super::super::lowering::Lowering::protocol_attempt`]) needs to
/// mint the operation's anchor and frame node identity, and to name each
/// contract's own checked identity.
#[derive(Clone, Debug)]
pub(crate) struct BoundAttempt {
    /// The index into the owning `ProtocolDeclarationForm::declarations` of
    /// this attempt's own static declaration.
    pub declaration: usize,
    /// The resolved operation `on M::T::op` names.
    pub operation: ClauseOperation,
    /// The object type `on M::T::op` names: the type of the attempt's
    /// receiver.
    pub receiver: filament_exact::EffectiveId,
    /// The population domain of the type declaring the operation.
    pub frame_population: Option<PopulationDomain>,
    /// Each `contracts` entry, resolved to the index of the unit's own
    /// `state_clauses` it names, in source order.
    pub contracts: Vec<usize>,
}

/// FR-113: a protocol as the checker builds it, stage by stage, until every
/// stage has run. Its fields are the provider's own records (never a second
/// shape of them) and the FSL-only facts beside them; [`Self::publish`]
/// builds the provider `CheckedProtocol` once, with its [`ProtocolFacts`].
#[derive(Clone, Debug)]
pub(crate) struct ProtocolDraft {
    pub name: String,
    pub resolved_anchors: Vec<ProtocolNodeId>,
    pub attempts: Vec<CheckedAttempt>,
    pub recommendations: Vec<CheckedRecommendation>,
    pub obligations: CheckedObligations,
    /// The span of each compensation template of `obligations`.
    pub compensation_spans: Vec<Span>,
    /// The units the obligations' bodies formed.
    pub obligation_units: UnitTable,
    pub channels: Vec<CheckedChannel>,
    /// The span of each channel of `channels`.
    pub channel_spans: Vec<Span>,
    pub controls: CheckedControlTree,
    pub edges: Vec<CausalEdge>,
    pub slots: SlotsDraft,
    pub compensation_operations: Vec<CheckedOperationNodes>,
    pub awaits: Vec<CheckedAwait>,
    /// The span of each await of `awaits`.
    pub await_spans: Vec<Span>,
    pub requirements: Vec<CheckedRequirement>,
    /// The span of each requirement of `requirements`.
    pub requirement_spans: Vec<Span>,
    pub relationships: Vec<CheckedRelationship>,
    /// The span of each relationship of `relationships`.
    pub relationship_spans: Vec<Span>,
    pub memory: CheckedMemory,
    pub roles: Vec<CheckedRole>,
    pub parallels: Vec<CheckedParallel>,
    pub(crate) pending_predicate_joins: Vec<PendingPredicateJoin>,
    pub(crate) node: Option<filament_exact::NodeKey>,
    pub(crate) terminal_node: Option<filament_exact::NodeKey>,
    pub finish: Option<(ProtocolNodeId, String)>,
    pub vias: Vec<CheckedVia>,
    pub owners: Vec<CheckedOwner>,
}

impl ProtocolDraft {
    /// The provider protocol and its FSL-only facts. Every stage that builds
    /// a protocol has run: the draft is consumed.
    pub(crate) fn publish(self) -> (CheckedProtocol, ProtocolFacts) {
        let Self {
            name,
            resolved_anchors,
            attempts,
            recommendations,
            obligations,
            compensation_spans,
            obligation_units: _,
            channels,
            channel_spans,
            controls,
            edges,
            slots,
            compensation_operations,
            awaits,
            await_spans,
            requirements,
            requirement_spans,
            relationships,
            relationship_spans,
            memory,
            roles,
            parallels,
            pending_predicate_joins: _,
            node,
            terminal_node,
            finish,
            vias,
            owners,
        } = self;
        let (slots, terminal, scheduling, _) = slots.publish();
        let protocol = construct::checked_protocol(
            name,
            resolved_anchors,
            attempts,
            recommendations,
            channels,
            controls,
            edges,
            roles,
            parallels,
            awaits,
            memory,
            terminal,
            scheduling,
            obligations,
            slots,
            compensation_operations,
            requirements,
            relationships,
            finish,
            vias,
            owners,
            node,
        );
        let facts = ProtocolFacts {
            channel_spans,
            await_spans,
            compensation_spans,
            relationship_spans,
            requirement_spans,
            terminal_node,
        };
        (protocol, facts)
    }

    /// FR-205-AC-1: the lowered terminal obligation node.
    pub(crate) fn terminal_node(&self) -> Option<filament_exact::NodeKey> {
        self.terminal_node.clone()
    }

    /// The protocol's node, once emitted.
    pub(crate) fn node(&self) -> Option<filament_exact::NodeKey> {
        self.node.clone()
    }

    /// The provider memory premises with `accesses` as the attempts' access
    /// classes (ADR-025 MA-3).
    pub(crate) fn set_accesses(
        &mut self,
        accesses: Vec<filament_checked::model::protocol::CheckedAccess>,
    ) {
        self.memory = construct::checked_memory(
            self.memory.parallels().to_vec(),
            self.memory.fences().to_vec(),
            accesses,
        );
    }
}

/// Predicate join data held privately until the named function has a node key.
#[derive(Clone, Debug)]
pub(crate) struct PendingPredicateJoin {
    pub(crate) node: ProtocolNodeId,
    pub(crate) name: String,
    /// The named function's declaration index among the unit's
    /// signatures, which lowering keys before the protocol (FR-093).
    pub(crate) function: usize,
    pub(crate) joined: Vec<String>,
    pub(crate) outstanding: Option<CheckedOutstanding>,
}
