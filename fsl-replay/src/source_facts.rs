// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lookup of the FSL-owned source facts the checker keeps beside each
//! provider clause record, by the clause's checked identity.

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::node::NodeKind;
use fsl_semantics::source::NodeWalk;
use fsl_semantics::source::{HyperClauseFacts, TemporalClauseFacts};
use fsl_semantics::CheckedGraph;

/// The facts the graph keeps beside temporal clause `node`.
pub(crate) fn temporal_clause_facts<'g>(
    graph: &'g CheckedGraph,
    node: &CheckedTemporalClauseNode,
) -> Option<&'g TemporalClauseFacts> {
    let index = graph
        .temporal_clauses()
        .iter()
        .position(|candidate| candidate.identity() == node.identity())?;
    graph.temporal_clause_facts().get(index)
}

/// The facts the graph keeps beside hyper clause `clause`.
pub(crate) fn hyper_clause_facts<'g>(
    graph: &'g CheckedGraph,
    clause: &CheckedHyperClause,
) -> Option<&'g HyperClauseFacts> {
    let index = graph.hyper_clauses().iter().position(|candidate| {
        candidate.name() == clause.name() && candidate.occurrence() == clause.occurrence()
    })?;
    graph.hyper_clause_facts().get(index)
}

/// Each domain-package population the bodies of clause `node` name, by its
/// declaration identity, sorted and once each.
pub(crate) fn named_populations(node: &CheckedTemporalClauseNode) -> Vec<String> {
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

/// The span of the declaration of state-graph claim `claim` of `graph`.
pub(crate) fn state_graph_claim_span(
    graph: &CheckedGraph,
    claim: &CheckedStateGraphClaim,
) -> Option<fsl_foundation::Span> {
    graph
        .state_graph_claims()
        .iter()
        .zip(graph.state_graph_claim_facts())
        .find(|(candidate, _)| {
            candidate.name() == claim.name() && candidate.occurrence() == claim.occurrence()
        })
        .map(|(_, facts)| facts.span())
}

/// The facts the graph keeps beside probabilistic claim `claim`.
pub(crate) fn probabilistic_claim_facts<'g>(
    graph: &'g CheckedGraph,
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
) -> Option<&'g fsl_semantics::source::ClaimFacts> {
    graph
        .probabilistic_model()
        .claims()
        .iter()
        .zip(graph.probabilistic_facts().claims())
        .find(|(candidate, _)| *candidate == claim)
        .map(|(_, facts)| facts)
}

/// The facts the graph keeps beside refinement `refinement`.
pub(crate) fn refinement_facts<'g>(
    graph: &'g CheckedGraph,
    refinement: &filament_checked::model::refinement::CheckedRefinement,
) -> Option<&'g fsl_semantics::source::RefinementFacts> {
    let index = graph
        .refinements()
        .iter()
        .position(|candidate| candidate.name() == refinement.name())?;
    graph.refinement_facts().get(index)
}

/// The facts the graph keeps beside protocol `protocol`.
pub(crate) fn protocol_facts<'g>(
    graph: &'g CheckedGraph,
    protocol: &filament_checked::model::protocol::CheckedProtocol,
) -> Option<&'g fsl_semantics::source::ProtocolFacts> {
    let index = graph
        .protocols()
        .iter()
        .position(|candidate| candidate == protocol)?;
    graph.protocol_facts().get(index)
}

/// The refinement of `graph` whose V2 emission has structural key
/// `identity`, with its facts.
pub(crate) fn refinement_emitting<'g>(
    graph: &'g CheckedGraph,
    identity: &filament_exact::NodeKey,
) -> Option<(
    &'g filament_checked::model::refinement::CheckedRefinement,
    &'g fsl_semantics::source::RefinementFacts,
)> {
    graph
        .refinements()
        .iter()
        .zip(graph.refinement_facts())
        .find(|(_, facts)| {
            facts
                .v2_emission()
                .is_ok_and(|emission| emission.identity == *identity)
        })
}

/// A source probabilistic claim with the facts the checker keeps beside it.
#[derive(Clone, Copy, Debug)]
pub struct ClaimRef<'a> {
    claim: &'a filament_checked::model::probabilistic::CheckedProbabilisticClaim,
    facts: &'a fsl_semantics::source::ClaimFacts,
}

impl<'a> ClaimRef<'a> {
    /// Pair a claim of a model with its facts (same index in the model).
    #[must_use]
    pub const fn new(
        claim: &'a filament_checked::model::probabilistic::CheckedProbabilisticClaim,
        facts: &'a fsl_semantics::source::ClaimFacts,
    ) -> Self {
        Self { claim, facts }
    }
    /// The provider claim.
    #[must_use]
    pub const fn claim(&self) -> &'a filament_checked::model::probabilistic::CheckedProbabilisticClaim {
        self.claim
    }
    /// The facts beside the claim.
    #[must_use]
    pub const fn facts(&self) -> &'a fsl_semantics::source::ClaimFacts {
        self.facts
    }
}

impl std::ops::Deref for ClaimRef<'_> {
    type Target = filament_checked::model::probabilistic::CheckedProbabilisticClaim;
    fn deref(&self) -> &Self::Target {
        self.claim
    }
}
