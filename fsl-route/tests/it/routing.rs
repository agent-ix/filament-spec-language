// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-155 steps 3 to 6 (FR-057-AC-6, FR-057-AC-8): registration admits
//! advertised labels under the requested-pair rules, candidate sets follow
//! the FR-290 rule under every registration order, and routing consumes
//! settled dispositions as data. Negotiation is filament-contract-codegen's
//! and is not run here: its settlements are fixture records shaped like
//! `negotiate_*` output (TC-155 Description).
//!
//! Steps 1 and 2 (FR-057-AC-5) exercise the composed linker, not `route`,
//! and are planned under #213.

use filament_checked::model::capability::Capability;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::BackendId;
use fsl_route::routing::{route, RouteDisposition};
use fsl_route::{
    descriptor_from_manifest, BackendDescriptor, Candidate, CandidateOutcome, DomainsDefect,
    ManifestMembers, Mode, ProviderOrigin, RegistrationCause, Registry,
};
use ix_trace_rs::trace;
use std::collections::BTreeSet;

fn candidate(id: &str) -> Candidate {
    Candidate::new(BackendId::new(id))
}

fn admit(
    id: &str,
    advertised: &[(Option<&str>, &str)],
) -> Result<BackendDescriptor, fsl_route::RegistrationRefusal> {
    descriptor_from_manifest(
        candidate(id),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        advertised.iter().map(|&(kind, mode)| (kind, Some(mode))),
        ManifestMembers {
            domains: Some(&["collection", "integer"]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
}

fn set_ids(outcome: CandidateOutcome) -> Vec<String> {
    let CandidateOutcome::Candidates(set) = outcome else {
        panic!("expected a computed candidate set, got {outcome:?}");
    };
    set.candidates()
        .iter()
        .map(|candidate| candidate.id().as_str().to_owned())
        .collect()
}

/// FR-288: linked and process providers use the same manifest conversion.
#[test]
#[trace("TC-772", "FR-288-AC-5")]
fn descriptor_from_manifest_is_the_shared_conversion_entry_point() {
    let backend = candidate("shared");
    let advertised = [(Some("value-validity"), Some("unbounded"))];
    let linked = descriptor_from_manifest(
        backend.clone(),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        advertised,
        ManifestMembers {
            domains: None,
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the manifest labels are valid");
    let process = descriptor_from_manifest(
        backend,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        advertised,
        ManifestMembers {
            domains: None,
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the same manifest is valid for a process provider");

    assert_eq!(linked.id(), process.id());
    assert_eq!(
        linked
            .advertises()
            .collect::<std::collections::HashSet<_>>(),
        process.advertises().collect()
    );
    assert_eq!(linked.origin(), ProviderOrigin::Linked);
    assert_eq!(process.origin(), ProviderOrigin::Process);
}

/// TC-155 step 3: an unknown kind, an absent kind and an unknown mode each
/// refuse with their `invalid_capability` cause, keyed by backend identity,
/// and the refused registration contributes nothing. A second, unequal
/// descriptor under an already-held identity conflicts (FR-290 "Candidate
/// set and negotiation"): the identity is refused and withdrawn
/// (FR-290-AC-10).
#[test]
#[trace("TC-155", "FR-057-AC-8")]
fn malformed_and_repeated_registrations_refuse_keyed_by_identity() {
    let mut registry = Registry::new();
    let held = admit("held", &[(Some("global-conformance"), "bounded")])
        .expect("an exact FR-290 label and mode admit");
    registry.register(held.clone()).unwrap();

    // `GlobalConformance` is the Rust variant name, not the FR-290 label.
    let unknown_kind = admit("unknown-kind", &[(Some("GlobalConformance"), "bounded")])
        .expect_err("a Rust variant name is not an FR-290 label");
    assert_eq!(unknown_kind.identity().as_str(), "unknown-kind");
    assert_eq!(
        unknown_kind.cause(),
        &RegistrationCause::UnknownKind("GlobalConformance".to_owned())
    );
    assert_eq!(unknown_kind.catalog_code().code(), "invalid_capability");
    assert_eq!(unknown_kind.catalog_code().cause(), "unknown-kind");

    let absent_kind = admit(
        "absent-kind",
        &[(Some("value-validity"), "bounded"), (None, "bounded")],
    )
    .expect_err("an absent kind is never defaulted");
    assert_eq!(absent_kind.identity().as_str(), "absent-kind");
    assert_eq!(absent_kind.cause(), &RegistrationCause::AbsentKind);
    assert_eq!(absent_kind.catalog_code().cause(), "absent-kind");

    let unknown_mode = admit("unknown-mode", &[(Some("value-validity"), "finite")])
        .expect_err("`finite` is not an FR-290 mode");
    assert_eq!(unknown_mode.identity().as_str(), "unknown-mode");
    assert_eq!(
        unknown_mode.cause(),
        &RegistrationCause::UnknownMode(Some("finite".to_owned()))
    );
    assert_eq!(unknown_mode.catalog_code().cause(), "unknown-mode");

    // A second, unequal registration under "held" is a conflict (FR-290
    // "Candidate set and negotiation"): the identity is refused and
    // withdrawn from the registry entirely.
    let conflicting = admit("held", &[(Some("value-validity"), "unbounded")])
        .expect("the labels themselves are admitted");
    let duplicate = registry
        .register(conflicting)
        .expect_err("a conflicting descriptor under a held identity is refused");
    assert_eq!(duplicate.identity().as_str(), "held");
    assert_eq!(duplicate.cause(), &RegistrationCause::DuplicateBackend);
    assert_eq!(duplicate.catalog_code().cause(), "duplicate-backend");

    // "held" is now unregistered: its earlier registration is withdrawn,
    // and it contributes no candidate for any kind.
    assert!(!registry
        .backends()
        .map(BackendId::as_str)
        .any(|id| id == "held"));
    assert!(registry.descriptors().all(|d| d.id().as_str() != "held"));
    assert!(set_ids(registry.candidates(Capability::ValueValidity, None)).is_empty());
    assert!(set_ids(registry.candidates(Capability::GlobalConformance, None)).is_empty());
    assert_eq!(
        registry.candidates(Capability::GlobalConformance, Some(&BackendId::new("held"))),
        CandidateOutcome::UnknownBackend(BackendId::new("held"))
    );
}

/// FR-057-AC-8: an absent mode refuses `unknown-mode` with no bytes, and a
/// pair whose kind and mode are both bad reports its kind (the documented
/// first-failure rule: kind before mode within one pair).
#[test]
#[trace("TC-155", "FR-057-AC-8")]
fn absent_mode_and_a_doubly_bad_pair_refuse_with_the_pinned_cause() {
    let absent_mode = descriptor_from_manifest(
        candidate("absent-mode"),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Some("value-validity"), None)],
        ManifestMembers {
            domains: Some(&["collection"]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect_err("an absent mode is never defaulted");
    assert_eq!(absent_mode.cause(), &RegistrationCause::UnknownMode(None));
    assert_eq!(absent_mode.catalog_code().cause(), "unknown-mode");

    let both_bad = admit("both-bad", &[(Some("Refinement"), "finite")])
        .expect_err("neither label is admitted");
    assert_eq!(
        both_bad.cause(),
        &RegistrationCause::UnknownKind("Refinement".to_owned())
    );
}

/// FR-290 "Candidate set and negotiation": registration refusals are
/// reported ordered bytewise by backend identity. Conflicting two
/// identities, `same` and `earlier`, in either arrival order, reports
/// `earlier`'s refusal before `same`'s.
#[test]
#[trace("TC-155", "FR-057-AC-8")]
fn refusals_order_bytewise_by_identity() {
    let bounded = [(Some("value-validity"), "bounded")];
    let unbounded = [(Some("value-validity"), "unbounded")];
    let conflict = |id: &str| {
        [
            admit(id, &bounded).expect("admitted"),
            admit(id, &unbounded).expect("admitted"),
        ]
    };
    for same_first in [true, false] {
        let (first, second) = if same_first {
            (conflict("same"), conflict("earlier"))
        } else {
            (conflict("earlier"), conflict("same"))
        };
        let mut registry = Registry::new();
        for descriptor in first.into_iter().chain(second) {
            let _ = registry.register(descriptor);
        }
        let ids: Vec<_> = registry
            .refusals()
            .map(|refusal| refusal.identity().as_str().to_owned())
            .collect();
        assert_eq!(ids, ["earlier", "same"], "same_first={same_first}");
        assert!(registry
            .refusals()
            .all(|refusal| refusal.cause() == &RegistrationCause::DuplicateBackend));
    }
}

/// The TC-155 step 4 registry: two backends advertising
/// (`operation-contract`, `bounded`) and one advertising only
/// `global-conformance`, registered in `order`.
fn step_4_registry(order: &[usize]) -> Registry {
    let pool = [
        admit("backend-b", &[(Some("operation-contract"), "bounded")]).unwrap(),
        admit("backend-a", &[(Some("operation-contract"), "bounded")]).unwrap(),
        admit("protocol", &[(Some("global-conformance"), "bounded")]).unwrap(),
    ];
    let mut registry = Registry::new();
    for &index in order {
        registry.register(pool[index].clone()).unwrap();
    }
    registry
}

/// TC-155 steps 4 and 6: the unnamed request carries both capable backends,
/// ordered by identity, and chooses neither; a named request
/// carries exactly that backend; a named backend lacking the kind gives an
/// empty set; an unregistered name gives the unknown-backend mark. The same
/// holds with the backends registered in reverse order.
#[test]
#[trace("TC-155", "FR-057-AC-8")]
fn candidate_sets_are_the_fr_290_rule_under_every_registration_order() {
    let kind = Capability::OperationContract;
    let forward = step_4_registry(&[0, 1, 2]);
    let reverse = step_4_registry(&[2, 1, 0]);
    assert_eq!(forward, reverse);

    for registry in [&forward, &reverse] {
        assert_eq!(
            set_ids(registry.candidates(kind, None)),
            ["backend-a", "backend-b"],
            "two capable backends are two candidates, never a chosen one"
        );
        assert_eq!(
            set_ids(registry.candidates(kind, Some(&BackendId::new("backend-b")))),
            ["backend-b"]
        );
        assert!(set_ids(registry.candidates(kind, Some(&BackendId::new("protocol")))).is_empty());
        assert_eq!(
            registry.candidates(kind, Some(&BackendId::new("absent"))),
            CandidateOutcome::UnknownBackend(BackendId::new("absent"))
        );
    }
}

/// TC-155 steps 5 and 6: given `global-conformance` settled `supported` and
/// `operation-contract` settled `unsupported` for its empty candidate set,
/// only the `supported` item is routed, to its one candidate. The
/// `unsupported` item gets no target and is not a refusal; `route` returns
/// every item's route at once, so nothing is pending after it returns. The
/// route is the same with the backends registered in reverse order.
#[test]
#[trace("TC-155", "FR-057-AC-6", "FR-057-AC-8")]
fn only_the_supported_item_is_routed() {
    let routes_for = |order: &[usize]| {
        let registry = step_4_registry(order);
        // Fixture settlement shaped like `negotiate_*` output: the protocol
        // item has exactly one candidate, so it can settle `supported`; the
        // operation-contract item named a backend that lacks the kind, so
        // its candidate set is empty and it settles `unsupported`.
        let CandidateOutcome::Candidates(protocol) =
            registry.candidates(Capability::GlobalConformance, None)
        else {
            panic!("expected a computed candidate set");
        };
        let [one] = protocol.candidates() else {
            panic!("expected exactly one candidate, got {protocol:?}");
        };
        let CandidateOutcome::Candidates(contract) = registry.candidates(
            Capability::OperationContract,
            Some(&BackendId::new("protocol")),
        ) else {
            panic!("expected a computed candidate set");
        };
        assert!(contract.is_empty());

        let dispositions = [
            RouteDisposition::Supported(one.clone()),
            RouteDisposition::Unsupported,
        ];
        route(&dispositions)
            .into_iter()
            .map(|target| target.cloned())
            .collect::<Vec<_>>()
    };

    let forward = routes_for(&[0, 1, 2]);
    assert_eq!(forward, [Some(candidate("protocol")), None]);
    assert_eq!(routes_for(&[2, 1, 0]), forward);
}

/// FR-057 "Stage ownership": an item settled `requires-bound` or
/// `invalid-request` gets no target either, and a non-supported item
/// between two supported ones does not shift or delay their routes.
#[test]
#[trace("TC-155", "FR-057-AC-6")]
fn every_non_supported_disposition_gets_no_target_and_blocks_no_other_item() {
    let first = candidate("first");
    let second = candidate("second");
    let dispositions = [
        RouteDisposition::Supported(first.clone()),
        RouteDisposition::RequiresBound,
        RouteDisposition::InvalidRequest,
        RouteDisposition::Unsupported,
        RouteDisposition::Supported(second.clone()),
    ];
    assert_eq!(
        route(&dispositions),
        [Some(&first), None, None, None, Some(&second)]
    );
}

fn admit_domains(
    advertised: &[(Option<&str>, &str)],
    domains: Option<&[&str]>,
) -> Result<BackendDescriptor, fsl_route::RegistrationRefusal> {
    descriptor_from_manifest(
        candidate("plug"),
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        advertised.iter().map(|&(kind, mode)| (kind, Some(mode))),
        ManifestMembers {
            domains,
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
}

const BOUNDED: &[(Option<&str>, &str)] = &[(Some("value-validity"), "bounded")];

fn assert_invalid_domains(refusal: fsl_route::RegistrationRefusal, defect: DomainsDefect) {
    assert_eq!(refusal.identity().as_str(), "plug");
    assert_eq!(refusal.cause(), &RegistrationCause::InvalidDomains(defect));
    assert_eq!(refusal.catalog_code().code(), "invalid_capability");
    assert_eq!(refusal.catalog_code().cause(), "invalid-domains");
}

/// FR-057-AC-12: a registration that advertises `bounded` with no
/// `domains` refuses `invalid-domains`; one advertising only `unbounded`
/// is admitted with or without them.
#[test]
#[trace("TC-155", "FR-057-AC-12")]
fn absent_domains_refuse_only_a_bounded_registration() {
    let refusal = admit_domains(BOUNDED, None).expect_err("bounded needs domains");
    assert_invalid_domains(refusal, DomainsDefect::Absent);

    let unbounded: &[(Option<&str>, &str)] = &[(Some("value-validity"), "unbounded")];
    let without = admit_domains(unbounded, None).expect("unbounded-only may omit domains");
    assert_eq!(without.domains(), None);
    let with = admit_domains(unbounded, Some(&["integer"])).expect("and may state them");
    assert_eq!(
        with.domains()
            .map(|kinds| kinds.iter().copied().collect::<Vec<_>>()),
        Some(vec![DomainKind::Integer])
    );
}

/// FR-057-AC-12: an empty `domains` refuses `invalid-domains`.
#[test]
#[trace("TC-155", "FR-057-AC-12")]
fn empty_domains_refuse() {
    let refusal = admit_domains(BOUNDED, Some(&[])).expect_err("empty domains");
    assert_invalid_domains(refusal, DomainsDefect::Empty);
}

/// FR-057-AC-12: a non-boundable kind, and an unknown label, refuse
/// `invalid-domains` carrying the received bytes.
#[test]
#[trace("TC-155", "FR-057-AC-12")]
fn non_boundable_or_unknown_domain_kinds_refuse() {
    for label in ["quantity", "loop", "infinite-trace", "Collection"] {
        let refusal = admit_domains(BOUNDED, Some(&["integer", label])).expect_err(label);
        assert_invalid_domains(refusal, DomainsDefect::NotBoundable(label.to_owned()));
    }
}

/// FR-057-AC-12: a repeated kind refuses `invalid-domains`; the four
/// boundable kinds are admitted and kept.
#[test]
#[trace("TC-155", "FR-057-AC-12")]
fn repeated_domain_kinds_refuse_and_the_boundable_four_are_kept() {
    let refusal =
        admit_domains(BOUNDED, Some(&["integer", "integer"])).expect_err("a repeated kind");
    assert_invalid_domains(refusal, DomainsDefect::Repeated(DomainKind::Integer));

    let admitted = admit_domains(
        BOUNDED,
        Some(&["recursive", "population", "integer", "collection"]),
    )
    .expect("the four boundable kinds");
    assert_eq!(admitted.domains().map(|kinds| kinds.len()), Some(4));
}

/// FR-057-AC-12: a present, malformed `domains` refuses `invalid-domains`
/// for any registration, an unbounded-only one included.
#[test]
#[trace("TC-155", "FR-057-AC-12")]
fn malformed_domains_refuse_an_unbounded_only_registration() {
    let unbounded: &[(Option<&str>, &str)] = &[(Some("value-validity"), "unbounded")];
    let cases: [(&[&str], DomainsDefect); 7] = [
        (&[], DomainsDefect::Empty),
        (
            &["quantity"],
            DomainsDefect::NotBoundable("quantity".to_owned()),
        ),
        (&["bogus"], DomainsDefect::NotBoundable("bogus".to_owned())),
        (&["loop"], DomainsDefect::NotBoundable("loop".to_owned())),
        (
            &["infinite-trace"],
            DomainsDefect::NotBoundable("infinite-trace".to_owned()),
        ),
        (
            &["Collection"],
            DomainsDefect::NotBoundable("Collection".to_owned()),
        ),
        (
            &["integer", "integer"],
            DomainsDefect::Repeated(DomainKind::Integer),
        ),
    ];
    for (domains, defect) in cases {
        let refusal = admit_domains(unbounded, Some(domains)).expect_err("malformed domains");
        assert_invalid_domains(refusal, defect);
    }
}

/// FR-057-AC-12: `domains` is checked after every advertised pair, so an
/// unknown mode with empty `domains` refuses `unknown-mode`.
#[test]
#[trace("TC-155", "FR-057-AC-12")]
fn a_pair_defect_is_reported_before_a_domains_defect() {
    let refusal = admit_domains(&[(Some("value-validity"), "finite")], Some(&[]))
        .expect_err("an unknown mode and empty domains");
    assert_eq!(
        refusal.cause(),
        &RegistrationCause::UnknownMode(Some("finite".to_owned()))
    );
}

/// FR-057-AC-12: `BackendDescriptor::new` applies the same `domains` rules
/// as `admit`: a typed set cannot build a descriptor `admit` would refuse.
#[test]
#[trace("TC-155", "FR-057-AC-12")]
fn the_typed_constructor_applies_the_same_domains_rules() {
    let build = |advertises: Mode, domains: Option<BTreeSet<DomainKind>>| {
        BackendDescriptor::new(
            candidate("plug"),
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
            [(Capability::ValueValidity, advertises)],
            domains,
            None,
        )
    };
    let refused = |result: Result<BackendDescriptor, fsl_route::RegistrationRefusal>, defect| {
        assert_invalid_domains(result.expect_err("refused"), defect)
    };
    refused(build(Mode::Bounded, None), DomainsDefect::Absent);
    refused(
        build(Mode::Unbounded, Some(BTreeSet::new())),
        DomainsDefect::Empty,
    );
    refused(
        build(Mode::Bounded, Some(BTreeSet::from([DomainKind::Quantity]))),
        DomainsDefect::NotBoundable("quantity".to_owned()),
    );
    build(Mode::Unbounded, None).expect("unbounded-only may omit domains");
    build(Mode::Bounded, Some(BTreeSet::from([DomainKind::Integer])))
        .expect("a boundable set on a bounded descriptor");
}
