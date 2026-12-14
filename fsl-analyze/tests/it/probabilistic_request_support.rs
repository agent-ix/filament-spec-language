// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared statistical request helpers for analyzer integration targets.

use filament_checked::model::capability::Capability;
use fsl_analyze::statistical::manifest;
use fsl_foundation::bound::DomainKind;
use fsl_route::request::RequirementItem;
use fsl_route::{
    descriptor_from_manifest, Candidate, CandidateOutcome, EvidenceKind, ManifestMembers, Mode,
    ProviderOrigin, Registry,
};
use fsl_semantics::check::capability_wire;

fn exact_backend() -> fsl_route::BackendDescriptor {
    descriptor_from_manifest(
        Candidate::new(fsl_foundation::BackendId::new("en-5")),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(
            Some(capability_wire(Capability::ProbabilisticSatisfaction)),
            Some(Mode::Bounded.to_wire()),
        )],
        ManifestMembers {
            domains: Some(&[DomainKind::Population.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: Some(&[EvidenceKind::Exact.to_wire()]),
            memory_models: None,
            reductions: None,
        },
    )
    .expect("a well-formed exact backend")
}

pub(crate) fn registry() -> Registry {
    let mut registry = Registry::new();
    registry
        .register(
            manifest::descriptor(ProviderOrigin::Linked).expect("EN-4's manifest is admitted"),
        )
        .expect("EN-4 registers");
    registry.register(exact_backend()).expect("EN-5 registers");
    registry
}

pub(crate) fn candidate_ids(item: &RequirementItem) -> Vec<String> {
    match item.candidates() {
        CandidateOutcome::Candidates(set) => set
            .candidates()
            .iter()
            .map(|candidate| candidate.id().as_str().to_owned())
            .collect(),
        CandidateOutcome::UnknownBackend(id) => panic!("unknown backend {id}"),
    }
}
