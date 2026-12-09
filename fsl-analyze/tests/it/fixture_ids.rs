// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural fixture identities for `fsl-analyze`'s integration tests.
#![allow(dead_code)]

use filament_exact::{
    EffectiveId, NodeKey, OriginalDeclarationKey, PathSegment, UniverseId, VariantId,
};

/// A structural fixture node identity named by `seed`.
pub(crate) fn node_key(seed: impl AsRef<[u8]>) -> NodeKey {
    NodeKey::new(
        "fixture",
        vec![PathSegment::Text(format!("{:?}", seed.as_ref()))],
        0,
    )
    .expect("a fixture node identity is well formed")
}

/// A structural fixture effective declaration identity named by `seed`.
pub(crate) fn effective_id(seed: impl AsRef<[u8]>) -> EffectiveId {
    EffectiveId::new(
        None,
        OriginalDeclarationKey::new("fixture", format!("{:?}", seed.as_ref())),
    )
}

/// A structural fixture universe identity named by `seed`.
pub(crate) fn universe_id(seed: impl AsRef<[u8]>) -> UniverseId {
    UniverseId::new(node_key(seed))
}

/// A structural fixture variant identity of `seed`'s node.
pub(crate) fn variant_id(seed: impl AsRef<[u8]>) -> VariantId {
    VariantId::new(node_key(seed), "case").expect("a fixture variant case is non-empty")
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
    let system =
        fsl_eval::simulation::model::ModelSystem::new(simulation).expect("the subject admits");
    let parameter = claim.over();
    let over = match (parameter, evidence.over().first()) {
        (Some(parameter), Some(instance)) => Some(
            system
                .written_reference(parameter.object.clone(), instance)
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
        parameter.map(|over| over.name.as_str()),
        over.as_ref(),
        fsl_replay::graph_undefined_occurrence(package, evidence, claim.occurrence()).as_ref(),
    )
    .expect("the evidence spells");
    filament_canonical::to_vec(&wire, filament_canonical::Limits::new(u64::MAX))
        .expect("the evidence is canonical")
}
