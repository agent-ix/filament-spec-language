// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural fixture identities for `fsl-analyze`'s integration tests.
#![allow(dead_code)]

use filament_exact::{
    EffectiveId, NodeKey, OriginalDeclarationKey, PathSegment, UniverseId, VariantId,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_key, fixture_storage};

/// A structural fixture node identity named by `seed`.
pub(crate) fn node_key(seed: impl AsRef<[u8]>) -> NodeKey {
    fixture_key(
        "fixture",
        vec![PathSegment::Text(format!("{:?}", seed.as_ref()))],
        0,
    )
}

/// A structural fixture effective declaration identity named by `seed`.
pub(crate) fn effective_id(seed: impl AsRef<[u8]>) -> EffectiveId {
    let original = OriginalDeclarationKey::construct(
        "fixture".to_owned(),
        format!("{:?}", seed.as_ref()),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded declaration identity");
    EffectiveId::construct(None, original, fixture_bounds(), fixture_storage())
        .expect("bounded effective identity")
}

/// A structural fixture universe identity named by `seed`.
pub(crate) fn universe_id(seed: impl AsRef<[u8]>) -> UniverseId {
    UniverseId::construct(node_key(seed), fixture_bounds(), fixture_storage())
        .expect("bounded universe identity")
}

/// A structural fixture variant identity of `seed`'s node.
pub(crate) fn variant_id(seed: impl AsRef<[u8]>) -> VariantId {
    VariantId::construct(
        node_key(seed),
        "case".to_owned(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("a fixture variant case is non-empty")
}

/// A structural fixture obligation identity.
pub(crate) fn obligation_identity() -> fsl_package::ObligationIdentity {
    fsl_package::ObligationIdentity::new(node_key([3]), None, 0)
}

/// The RFC 8785 bytes of FSpec FR-393's document for `evidence` of `claim`
/// over `simulation`: what the replay boundary reads back.
pub(crate) fn evidence_document(
    package: &fsl_package::CheckedPackage,
    simulation: fsl_eval::simulation::model::ModelSimulationRequest<'_>,
    claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
    evidence: &fsl_replay::GraphEvidence,
) -> Vec<u8> {
    let system = fsl_eval::simulation::model::ModelSystem::new(
        simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let parameter = claim.over();
    let over = match (parameter, evidence.over().first()) {
        (Some(parameter), Some(instance)) => Some(
            system
                .written_reference(
                    parameter.object().clone(),
                    instance,
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("bounded instance reference")
                .expect("the instance has a reference"),
        ),
        _ => None,
    };
    let form = match fsl_route::StateGraphFormKind::of(claim.form()) {
        fsl_route::StateGraphFormKind::Possible => fsl_replay::StateGraphPropertyForm::Possible,
        fsl_route::StateGraphFormKind::AlwaysPossible => {
            fsl_replay::StateGraphPropertyForm::AlwaysPossible
        }
        fsl_route::StateGraphFormKind::UniquePath => fsl_replay::StateGraphPropertyForm::UniquePath,
    };
    let wire = fsl_replay::graph_evidence_wire(
        evidence,
        form,
        parameter.map(|over| over.name()),
        over.as_ref(),
        fsl_replay::graph_undefined_occurrence(package, evidence, claim.occurrence()).as_ref(),
    )
    .expect("the evidence spells");
    filament_canonical::to_vec(&wire, filament_canonical::Limits::new(u64::MAX))
        .expect("the evidence is canonical")
}

/// The facts the graph keeps beside the temporal clause `node`.
pub(crate) fn temporal_facts<'g>(
    graph: &'g fsl_semantics::check::SourceCheckedGraph,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> &'g fsl_semantics::source::TemporalClauseFacts {
    graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
        .find(|(candidate, _)| candidate.identity() == node.identity())
        .map(|(_, facts)| facts)
        .expect("the clause has facts")
}

/// The facts the graph keeps beside the timed model `model`.
pub(crate) fn timed_facts<'g>(
    graph: &'g fsl_semantics::check::SourceCheckedGraph,
    model: &filament_checked::model::timed::CheckedTimedModel,
) -> &'g fsl_semantics::source::TimedModelFacts {
    graph
        .checked()
        .timed_models()
        .iter()
        .zip(graph.timed_model_facts())
        .find(|(candidate, _)| candidate.model() == model.model())
        .map(|(_, facts)| facts)
        .expect("the timed model has facts")
}

/// The span of the declaration of state-graph claim `claim` of `graph`.
pub(crate) fn state_graph_span(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
) -> fsl_foundation::Span {
    graph
        .checked()
        .state_graph_claims()
        .iter()
        .zip(graph.state_graph_claim_facts())
        .find(|(candidate, _)| candidate.name() == claim.name())
        .map(|(_, facts)| facts.span())
        .expect("the claim has facts")
}
