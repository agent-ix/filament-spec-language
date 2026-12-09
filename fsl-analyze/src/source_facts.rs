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

/// The facts of source claim `claim` of the model-check `input`'s source
/// package.
pub(crate) fn input_claim_facts<'g>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'g>,
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
) -> Option<&'g fsl_semantics::source::ClaimFacts> {
    probabilistic_claim_facts(input.source?.graph(), claim)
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
        .position(|candidate| candidate.name() == protocol.name())?;
    graph.protocol_facts().get(index)
}

/// The source claims of `input` paired with their facts, in claim order.
pub(crate) fn claim_refs<'a>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
) -> Vec<fsl_replay::ClaimRef<'a>> {
    let (Some(model), Some(facts)) = (input.source_probabilistic, input.probabilistic_facts())
    else {
        return Vec::new();
    };
    model
        .claims()
        .iter()
        .zip(facts.claims())
        .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
        .collect()
}

/// `claim` of `input` paired with its facts.
pub(crate) fn claim_ref<'a>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
) -> Option<fsl_replay::ClaimRef<'a>> {
    claim_refs(input)
        .into_iter()
        .find(|candidate| candidate.claim() == claim)
}

/// The source claim of `graph` declared at `occurrence`, with its facts.
pub(crate) fn claim_at<'g>(
    graph: &'g CheckedGraph,
    occurrence: &filament_semantic_value::provenance::OccurrenceKey,
) -> Option<fsl_replay::ClaimRef<'g>> {
    graph
        .probabilistic_model()
        .claims()
        .iter()
        .zip(graph.probabilistic_facts().claims())
        .find(|(_, facts)| facts.occurrence() == Some(occurrence))
        .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
}

/// The refinements of `graph` with the facts the checker keeps beside each.
pub(crate) fn refinements_with_facts(
    graph: &CheckedGraph,
) -> impl Iterator<
    Item = (
        &filament_checked::model::refinement::CheckedRefinement,
        &fsl_semantics::source::RefinementFacts,
    ),
> {
    graph.refinements().iter().zip(graph.refinement_facts())
}
