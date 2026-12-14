// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-288-AC-5 and FR-288-AC-6: a descriptor carries the provider's origin,
//! and two registrations of one identity that differ only in origin
//! conflict.

use std::collections::BTreeSet;

use filament_checked::model::capability::Capability;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::BackendId;
use fsl_route::{
    descriptor_from_manifest, BackendDescriptor, Candidate, CandidateOutcome, ManifestMembers,
    Mode, ProviderOrigin, RegistrationCause, Registry,
};
use ix_trace_rs::trace;

fn kani(origin: ProviderOrigin) -> BackendDescriptor {
    BackendDescriptor::new(
        Candidate::new(BackendId::new("kani")),
        origin,
        [(Capability::OperationContract, Mode::Bounded)],
        Some(BTreeSet::from([DomainKind::Collection])),
        None,
    )
    .expect("a well-formed descriptor")
}

/// FR-288-AC-5: the origin the host supplies is the one the descriptor
/// holds, through both constructors, and the identity is unchanged by it.
#[test]
#[trace("TC-772", "FR-288-AC-5")]
fn descriptor_holds_the_origin_it_was_built_with() {
    let linked = kani(ProviderOrigin::Linked);
    let process = kani(ProviderOrigin::Process);
    assert_eq!(linked.origin(), ProviderOrigin::Linked);
    assert_eq!(process.origin(), ProviderOrigin::Process);
    assert_eq!(linked.id(), process.id());
    assert_ne!(linked, process);

    let admitted = descriptor_from_manifest(
        Candidate::new(BackendId::new("plug")),
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        [(Some("value-validity"), Some("bounded"))],
        ManifestMembers {
            domains: Some(&["collection"]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("a well-formed manifest is admitted");
    assert_eq!(admitted.origin(), ProviderOrigin::Process);
}

/// FR-288-AC-6: Linked and Process registrations of one identity conflict
/// in either order; the identity is refused and withdrawn.
#[test]
#[trace("TC-772", "FR-288-AC-6")]
fn origin_differing_registrations_conflict_in_either_order() {
    for linked_first in [true, false] {
        let (first, second) = if linked_first {
            (kani(ProviderOrigin::Linked), kani(ProviderOrigin::Process))
        } else {
            (kani(ProviderOrigin::Process), kani(ProviderOrigin::Linked))
        };
        let mut registry = Registry::new();
        registry.register(first).expect("first registration holds");
        let refusal = registry
            .register(second)
            .expect_err("a differing origin conflicts");
        assert_eq!(refusal.identity().as_str(), "kani");
        assert_eq!(refusal.cause(), &RegistrationCause::DuplicateBackend);
        assert_eq!(registry.descriptors().count(), 0);
        assert!(matches!(
            registry.candidates(Capability::OperationContract, Some(&BackendId::new("kani"))),
            CandidateOutcome::UnknownBackend(_)
        ));
    }
}

/// FR-288-AC-6: a registration equal in every member, origin included, is
/// refused as a duplicate as well.
#[test]
#[trace("TC-772", "FR-288-AC-6")]
fn identical_origin_registration_is_refused_as_duplicate() {
    for origin in [ProviderOrigin::Linked, ProviderOrigin::Process] {
        let mut registry = Registry::new();
        registry.register(kani(origin)).expect("first registration");
        let refusal = registry
            .register(kani(origin))
            .expect_err("an equal repeat is a second registration");
        assert_eq!(refusal.identity().as_str(), "kani");
        assert_eq!(refusal.cause(), &RegistrationCause::DuplicateBackend);
        assert_eq!(registry.descriptors().count(), 0);
        assert_eq!(registry.refusals().count(), 1);
    }
}
