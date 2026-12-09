// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lookup of the FSL-owned source facts the checker keeps beside each
//! provider clause record, by the clause's checked identity.

use filament_checked::model::hyper::{CheckedHyperClause, CheckedModelRelation};
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::node::NodeKind;
use fsl_semantics::source::NodeWalk;
use fsl_semantics::source::{HyperClauseFacts, RelationFacts, TemporalClauseFacts, TimedModelFacts};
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

/// The facts the graph keeps beside step relation `relation`, found as the
/// relation descriptor finds its relation: by occurrence, else by name.
pub(crate) fn relation_facts<'g>(
    graph: &'g CheckedGraph,
    relation: &CheckedModelRelation,
) -> Option<&'g RelationFacts> {
    graph
        .step_relations()
        .iter()
        .zip(graph.step_relation_facts())
        .find(|(candidate, _)| match relation.occurrence() {
            Some(key) => candidate.occurrence() == Some(key),
            None => candidate.name() == relation.name(),
        })
        .map(|(_, facts)| facts)
}

/// The facts the graph keeps beside the timed model of `model`.
pub(crate) fn timed_model_facts<'g>(
    graph: &'g CheckedGraph,
    model: &str,
) -> Option<&'g TimedModelFacts> {
    graph
        .timed_models()
        .iter()
        .zip(graph.timed_model_facts())
        .find(|(candidate, _)| candidate.model() == model)
        .map(|(_, facts)| facts)
}
