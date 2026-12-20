// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lookup of the FSL-owned source facts the graph keeps beside each provider
//! record, and the views that pair a record with its facts. A producer and a
//! checker both use them, so they are here, in the trusted base (FR-1051), and
//! in neither of them.
//!
//! Each lookup matches on members that name one record of the graph. Native
//! declaration names are unique within a linked package; a temporal clause's
//! node key is not, because clauses that differ only in name share it.

use filament_checked::model::hyper::{CheckedHyperClause, CheckedModelRelation};
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::protocol::CheckedProtocol;
use filament_checked::model::refinement::CheckedRefinement;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::timed::CheckedTimedModel;
use filament_checked::node::NodeKind;
use filament_semantic_value::provenance::OccurrenceKey;

use super::node_walk::NodeWalk;
use super::source_facts::{
    ClaimFacts, HyperClauseFacts, ProtocolFacts, RefinementFacts, RelationFacts,
    StateGraphClaimFacts, TemporalClauseFacts, TimedModelFacts,
};
use super::SourceCheckedGraph;

impl SourceCheckedGraph {
    /// The facts beside temporal clause `node`, matched on its node key and
    /// its `claim` origin together.
    pub fn temporal_clause_facts_of(
        &self,
        node: &CheckedTemporalClauseNode,
    ) -> Option<&TemporalClauseFacts> {
        let index = self
            .checked()
            .temporal_clauses()
            .iter()
            .position(|candidate| {
                candidate.identity() == node.identity() && candidate.claim() == node.claim()
            })?;
        self.temporal_clause_facts().get(index)
    }

    /// The facts beside hyper clause `clause`.
    pub fn hyper_clause_facts_of(&self, clause: &CheckedHyperClause) -> Option<&HyperClauseFacts> {
        let index = self
            .checked()
            .hyper_clauses()
            .iter()
            .position(|candidate| {
                candidate.name() == clause.name() && candidate.occurrence() == clause.occurrence()
            })?;
        self.hyper_clause_facts().get(index)
    }

    /// The facts beside state-graph claim `claim`.
    pub fn state_graph_claim_facts_of(
        &self,
        claim: &CheckedStateGraphClaim,
    ) -> Option<&StateGraphClaimFacts> {
        let index = self
            .checked()
            .state_graph_claims()
            .iter()
            .position(|candidate| {
                candidate.name() == claim.name() && candidate.occurrence() == claim.occurrence()
            })?;
        self.state_graph_claim_facts().get(index)
    }

    /// The facts beside step relation `relation`, found by its occurrence,
    /// else by its name.
    pub fn step_relation_facts_of(
        &self,
        relation: &CheckedModelRelation,
    ) -> Option<&RelationFacts> {
        let index = self
            .checked()
            .step_relations()
            .iter()
            .position(|candidate| match relation.occurrence() {
                Some(key) => candidate.occurrence() == Some(key),
                None => candidate.name() == relation.name(),
            })?;
        self.step_relation_facts().get(index)
    }

    /// The facts beside timed model `model`, matched on its alias and model
    /// node together: two packages may be timed under one alias.
    pub fn timed_model_facts_of(&self, model: &CheckedTimedModel) -> Option<&TimedModelFacts> {
        let index = self.checked().timed_models().iter().position(|candidate| {
            candidate.model() == model.model() && candidate.model_node() == model.model_node()
        })?;
        self.timed_model_facts().get(index)
    }

    /// The probabilistic claim declared at `occurrence`, with its facts.
    pub fn probabilistic_claim_at(&self, occurrence: &OccurrenceKey) -> Option<ClaimRef<'_>> {
        self.checked()
            .probabilistic_model()
            .claims()
            .iter()
            .zip(self.probabilistic_facts().claims())
            .find(|(claim, _)| claim.occurrence() == Some(occurrence))
            .map(|(claim, facts)| ClaimRef::new(claim, facts))
    }

    /// The facts beside refinement `refinement`.
    pub fn refinement_facts_of(&self, refinement: &CheckedRefinement) -> Option<&RefinementFacts> {
        let index = self
            .checked()
            .refinements()
            .iter()
            .position(|candidate| candidate.name() == refinement.name())?;
        self.refinement_facts().get(index)
    }

    /// Each refinement with its facts, in declaration order.
    pub fn refinements_with_facts(
        &self,
    ) -> impl Iterator<Item = (&CheckedRefinement, &RefinementFacts)> {
        self.checked()
            .refinements()
            .iter()
            .zip(self.refinement_facts())
    }

    /// The refinement whose V2 emission has structural key `identity`, with
    /// its facts.
    pub fn refinement_emitting(
        &self,
        identity: &filament_exact::NodeKey,
    ) -> Option<(&CheckedRefinement, &RefinementFacts)> {
        self.refinements_with_facts()
            .find(|(refinement, _)| refinement.identity() == Some(identity))
    }

    /// The facts beside `protocol`, a record of this graph: the record is
    /// matched by identity, so a record of another graph, even one with the
    /// same content, takes no facts from this one.
    pub fn protocol_facts_of(&self, protocol: &CheckedProtocol) -> Option<&ProtocolFacts> {
        let index = self
            .checked()
            .protocols()
            .iter()
            .position(|candidate| std::ptr::eq(candidate, protocol))?;
        self.protocol_facts().get(index)
    }
}

/// A checked source refinement with the facts the checker keeps beside it.
#[derive(Clone, Copy)]
pub struct SourceRefinement<'a> {
    refinement: &'a CheckedRefinement,
    facts: &'a RefinementFacts,
}

impl<'a> SourceRefinement<'a> {
    /// Pair a refinement of a graph with its facts (same index in the graph).
    #[must_use]
    pub const fn new(refinement: &'a CheckedRefinement, facts: &'a RefinementFacts) -> Self {
        Self { refinement, facts }
    }
    /// The provider refinement.
    #[must_use]
    pub const fn refinement(&self) -> &'a CheckedRefinement {
        self.refinement
    }
    /// The facts beside the refinement.
    #[must_use]
    pub const fn facts(&self) -> &'a RefinementFacts {
        self.facts
    }

    /// The original history row at `position` in canonical evaluation order (FR-138).
    pub fn history_at_in_read_order(
        &self,
        position: usize,
    ) -> Option<&'a filament_checked::model::refinement::CheckedHistoryRow> {
        self.refinement
            .history()
            .get(*self.facts.history_order.get(position)?)
    }
}

impl std::ops::Deref for SourceRefinement<'_> {
    type Target = CheckedRefinement;
    fn deref(&self) -> &Self::Target {
        self.refinement
    }
}

/// A source probabilistic claim with the facts the checker keeps beside it.
#[derive(Clone, Copy, Debug)]
pub struct ClaimRef<'a> {
    claim: &'a CheckedProbabilisticClaim,
    facts: &'a ClaimFacts,
}

impl<'a> ClaimRef<'a> {
    /// Pair a claim of a model with its facts (same index in the model).
    #[must_use]
    pub const fn new(claim: &'a CheckedProbabilisticClaim, facts: &'a ClaimFacts) -> Self {
        Self { claim, facts }
    }
    /// The provider claim.
    #[must_use]
    pub const fn claim(&self) -> &'a CheckedProbabilisticClaim {
        self.claim
    }
    /// The facts beside the claim.
    #[must_use]
    pub const fn facts(&self) -> &'a ClaimFacts {
        self.facts
    }
}

impl std::ops::Deref for ClaimRef<'_> {
    type Target = CheckedProbabilisticClaim;
    fn deref(&self) -> &Self::Target {
        self.claim
    }
}

/// The declaration identities of the populations the `holds` atoms, guard and
/// captures of clause `node` name (FR-391), ascending and each once: each is
/// required (FR-106 check 7) in every snapshot of the trace the clause is read
/// over.
pub fn named_populations(node: &CheckedTemporalClauseNode) -> Vec<String> {
    let mut named: Vec<String> = node
        .conditions()
        .values()
        .map(|(body, _)| body)
        .chain(node.guard().map(|(body, _)| body))
        .chain(node.captures().iter().map(|(body, _)| body))
        .flat_map(|body| body.root().descendants())
        .filter_map(|node| match node.kind() {
            NodeKind::NamedPopulation { population, .. } => Some(population.node.clone()),
            _ => None,
        })
        .collect();
    named.sort();
    named.dedup();
    named
}
