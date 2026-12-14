// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-226 (TC-671 step 3): the `route` candidate step gives an item over a
//! subject with a weak `parallel` only backends advertising its resolved
//! model, and never weakens the model to fit a backend.

use std::collections::BTreeSet;

use filament_checked::model::capability::Capability;
use filament_semantic_value::fairness::FairnessKind::Weak;
use filament_semantic_value::memory::MemoryModelName::{self, Ra, Sc, Tso};
use fsl_foundation::BackendId;
use fsl_route::{
    descriptor_from_manifest, descriptor_from_manifest_with_dynamics, BackendDescriptor, Candidate,
    CandidateOutcome, DynamicsDefect, DynamicsMember, FairnessKindsMember, FairnessLabel,
    ManifestMembers, MaxCasesDefect, MemoryModelsDefect, Mode, ProviderOrigin, ReductionsDefect,
    RegistrationCause, Registry,
};
use ix_trace_rs::trace;

fn candidate(id: &str) -> Candidate {
    Candidate::new(BackendId::new(id))
}

/// A temporal backend advertising weak fairness and `models`.
fn temporal(id: &str, models: &[MemoryModelName]) -> BackendDescriptor {
    BackendDescriptor::new(
        candidate(id),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Capability::TemporalSatisfaction, Mode::Unbounded)],
        None,
        None,
    )
    .expect("a well-formed descriptor")
    .with_fairness_kinds([Weak])
    .with_memory_models(models.iter().copied())
}

fn registry(backends: impl IntoIterator<Item = BackendDescriptor>) -> Registry {
    let mut registry = Registry::new();
    for backend in backends {
        registry.register(backend).expect("registration admitted");
    }
    registry
}

/// The candidates of a temporal item over `SB`, whose one `parallel`
/// resolves to `model`.
fn candidates(registry: &Registry, model: MemoryModelName) -> Vec<Candidate> {
    match registry.candidates_for_models(
        Capability::TemporalSatisfaction,
        None,
        &BTreeSet::from([Weak]),
        &BTreeSet::from([model]),
    ) {
        CandidateOutcome::Candidates(set) => set.candidates().to_vec(),
        CandidateOutcome::UnknownBackend(id) => panic!("unknown backend {id}"),
    }
}

/// FR-226-AC-3's candidate step: with EN-1 (`sc`, `tso`, `ra`) and a test
/// candidate advertising only `sc`, the `tso` item over `SB` has `{EN-1}`;
/// with the test candidate alone it has none, and the `sc` request has
/// `{test candidate}`. A backend whose descriptor carries no memory models
/// advertises `sc` only: it decides the `sc` request and no `tso` or `ra`
/// one.
#[trace("TC-671", "FR-226-AC-3")]
#[test]
fn a_weak_item_is_given_only_backends_advertising_its_resolved_model() {
    let en1 = || temporal("EN-1", &[Sc, Tso, Ra]);
    let sc_only = || temporal("sc-only", &[Sc]);

    let both = registry([en1(), sc_only()]);
    assert_eq!(candidates(&both, Tso), [candidate("EN-1")]);
    assert_eq!(candidates(&both, Ra), [candidate("EN-1")]);
    assert_eq!(
        candidates(&both, Sc),
        [candidate("EN-1"), candidate("sc-only")]
    );

    let alone = registry([sc_only()]);
    assert_eq!(candidates(&alone, Tso), []);
    assert_eq!(candidates(&alone, Sc), [candidate("sc-only")]);

    let unadvertised = registry([temporal("plain", &[])]);
    assert_eq!(candidates(&unadvertised, Sc), [candidate("plain")]);
    assert_eq!(candidates(&unadvertised, Tso), []);
    assert_eq!(candidates(&unadvertised, Ra), []);
    let tso_only = registry([temporal("tso-only", &[Tso])]);
    assert_eq!(candidates(&tso_only, Sc), []);
}

/// FR-226-AC-2 (TC-671 step 2) at the manifest conversion: a temporal
/// manifest carrying `memory_models` advertises exactly them, and one
/// without the member advertises `sc` only, so it is no candidate for a
/// `tso` or `ra` item.
#[trace("TC-671", "FR-226-AC-2", "FR-075-AC-24")]
#[test]
fn a_manifest_memory_models_member_is_read_and_its_absence_advertises_sc_only() {
    let converted = |id: &str, models: Option<&[MemoryModelName]>| {
        descriptor_from_manifest(
            candidate(id),
            ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
            [(Some("temporal-satisfaction"), Some("unbounded"))],
            ManifestMembers {
                domains: None,
                fairness_kinds: Some(FairnessKindsMember::List(&[FairnessLabel::Text("weak")])),
                evidence_kinds: None,
                memory_models: models,
                reductions: None,
            },
        )
        .expect("a well-formed manifest")
    };
    let with = converted("with", Some(&[Sc, Tso, Ra]));
    assert_eq!(with.memory_models(), &BTreeSet::from([Sc, Tso, Ra]));
    let without = converted("without", None);
    assert!(without.memory_models().is_empty());

    let routed = registry([with, without]);
    assert_eq!(
        candidates(&routed, Sc),
        [candidate("with"), candidate("without")]
    );
    assert_eq!(candidates(&routed, Tso), [candidate("with")]);
    assert_eq!(candidates(&routed, Ra), [candidate("with")]);
}

/// FSpec FR-331-AC-30 at the manifest conversion: a `memory_models` member
/// that is empty or repeats a model, or that sits on a descriptor that does
/// not advertise `temporal-satisfaction`, refuses under its own cause.
#[trace("TC-671", "FR-075-AC-24", "FSpec-FR-272-AC-34", "FSpec-FR-331-AC-30")]
#[test]
fn a_defective_memory_models_member_refuses_the_registration() {
    let refused = |kind: &str, models: &[MemoryModelName]| {
        descriptor_from_manifest(
            candidate("m"),
            ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
            [(Some(kind), Some("unbounded"))],
            ManifestMembers {
                domains: None,
                fairness_kinds: Some(FairnessKindsMember::List(&[FairnessLabel::Text("weak")])),
                evidence_kinds: None,
                memory_models: Some(models),
                reductions: None,
            },
        )
        .expect_err("refused")
    };
    let temporal = "temporal-satisfaction";
    for (kind, models, defect) in [
        (temporal, &[][..], MemoryModelsDefect::Empty),
        (
            temporal,
            &[Sc, Ra, Sc][..],
            MemoryModelsDefect::DuplicateModel("sc"),
        ),
        (
            "operation-contract",
            &[Sc][..],
            MemoryModelsDefect::NonTemporal,
        ),
    ] {
        let refusal = refused(kind, models);
        assert_eq!(
            refusal.cause(),
            &RegistrationCause::InvalidMemoryModels(defect),
            "{kind} {models:?}"
        );
        assert_eq!(refusal.identity(), &BackendId::new("m"));
        assert_eq!(refusal.cause().as_str(), "invalid-memory-models");
        assert_eq!(refusal.catalog_code().code(), "invalid_capability");
        assert_eq!(refusal.catalog_code().cause(), "invalid-memory-models");
        assert_eq!(
            refusal.to_string(),
            "invalid_capability/invalid-memory-models: registration of m refused"
        );
    }
}

/// A temporal provider that also carries `dynamics` keeps its
/// `memory_models` member.
#[trace("TC-671", "FR-226-AC-2", "FR-075-AC-24")]
#[test]
fn a_provider_with_dynamics_keeps_its_memory_models() {
    let descriptor = descriptor_from_manifest_with_dynamics(
        candidate("both"),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Some("temporal-satisfaction"), Some("unbounded"))],
        ManifestMembers {
            domains: None,
            fairness_kinds: Some(FairnessKindsMember::List(&[FairnessLabel::Text("weak")])),
            evidence_kinds: None,
            memory_models: Some(&[Sc, Tso]),
            reductions: None,
        },
        Some(DynamicsMember::List(&["discrete"])),
        None,
    )
    .expect("a well-formed manifest");
    assert_eq!(descriptor.memory_models(), &BTreeSet::from([Sc, Tso]));
}

/// `memory_models` follows `evidence_kinds`: a manifest with a
/// defective evidence kind and a defective `memory_models` refuses the
/// evidence kind.
#[trace("TC-671", "FR-075-AC-24")]
#[test]
fn memory_models_are_judged_after_evidence_kinds() {
    let refusal = descriptor_from_manifest(
        candidate("late"),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Some("probabilistic-satisfaction"), Some("unbounded"))],
        ManifestMembers {
            domains: None,
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: Some(&[Sc]),
            reductions: None,
        },
    )
    .expect_err("refused");
    assert_eq!(refusal.cause().as_str(), "unknown-evidence-kind");
}

/// The dedicated memory-model cause changes no sibling member's cause.
#[trace("FR-075-AC-24")]
#[test]
fn a_memory_model_refusal_keeps_other_member_causes_distinct() {
    for cause in [
        RegistrationCause::InvalidDynamics(DynamicsDefect::Empty),
        RegistrationCause::InvalidReductions(ReductionsDefect::Empty),
        RegistrationCause::InvalidMaxCases(MaxCasesDefect::Absent),
    ] {
        assert_eq!(cause.as_str(), "invalid-dynamics", "{cause:?}");
    }
}

/// Dynamics conversion uses the same memory-model admission before its own
/// member checks, retaining the typed defect and backend identity.
#[trace("FR-075-AC-24")]
#[test]
fn a_dynamics_provider_retains_a_memory_model_refusal() {
    let refusal = descriptor_from_manifest_with_dynamics(
        candidate("both-invalid"),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Some("temporal-satisfaction"), Some("unbounded"))],
        ManifestMembers {
            domains: None,
            fairness_kinds: Some(FairnessKindsMember::List(&[FairnessLabel::Text("weak")])),
            evidence_kinds: None,
            memory_models: Some(&[]),
            reductions: None,
        },
        Some(DynamicsMember::List(&[])),
        None,
    )
    .expect_err("memory_models refuses before dynamics");
    assert_eq!(refusal.identity(), &BackendId::new("both-invalid"));
    assert_eq!(
        refusal.cause(),
        &RegistrationCause::InvalidMemoryModels(MemoryModelsDefect::Empty)
    );
    assert_eq!(refusal.catalog_code().cause(), "invalid-memory-models");
}
