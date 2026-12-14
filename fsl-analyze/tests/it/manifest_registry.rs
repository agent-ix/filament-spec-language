// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-288: manifest fields are converted into registry descriptors.

use fsl_semantics::check::capability_wire;
use std::{collections::BTreeSet, num::NonZeroU64};

use filament_checked::model::capability::Capability;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::BackendId;
use fsl_route::{
    Candidate, ManifestMembers, MaxCasesMember, Mode, ProviderOrigin, RegistrationCause, Registry,
};
use ix_trace_rs::trace;

/// FR-280-AC-7 / TC-761 step 6: EN-1's provider-owned manifest is converted
/// through FR-288, then the registry uses each item's hybrid-dynamics
/// requirement to choose exactly one temporal backend.
#[trace("TC-761", "FR-280-AC-7")]
#[test]
fn en1_manifest_and_hybrid_requirement_select_distinct_temporal_backends() {
    use fsl_analyze::analyze::{Engine, Engines};
    use fsl_analyze::exact_probabilistic::manifest as en4;
    use fsl_analyze::model_check::manifest as en1;
    use serde_json::json;

    let engines = Engines::fsl().expect("FSL engine manifests admit");
    let (en1_descriptor, en1_tool) = engines
        .tools()
        .find(|(descriptor, _)| descriptor.id().as_str() == en1::BACKEND_ID)
        .expect("Engines::fsl registers EN-1");
    let en4_descriptor = en4::descriptor(ProviderOrigin::Linked).expect("EN-4 manifest admits");

    // Read the actual EN-1 registration and its FR-331 tool identity through
    // the published BackendDescriptor schema before exercising the same
    // registration through the production item route below.
    let en1_manifest = json!({
        "backend": en1_descriptor.id().as_str(),
        "tool": {
            "name": en1_tool.name(),
            "version": en1_tool.version(),
        },
        "advertises": en1_descriptor.advertises()
            .map(|(kind, mode)| json!({"kind": capability_wire(kind), "mode": mode.to_wire()}))
            .collect::<Vec<_>>(),
        "domains": en1_descriptor.domains().expect("EN-1 has domains").iter()
            .map(|domain| domain.to_wire())
            .collect::<Vec<_>>(),
        "bounds": {"max_cases": en1_descriptor.max_cases().expect("EN-1 has max_cases").get()},
        "fairness_kinds": ["weak", "strong"],
        "memory_models": en1_descriptor.memory_models().iter()
            .map(|model| model.label())
            .collect::<Vec<_>>(),
        "reductions": en1_descriptor.reductions().iter()
            .map(|reduction| reduction.as_str())
            .collect::<Vec<_>>(),
    });
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("BackendDescriptor"),
        &en1_manifest,
        "EN-1's FR-331 manifest",
    );

    let temporal_advertisements: Vec<_> = en1_descriptor
        .advertises()
        .filter(|(kind, _)| *kind == Capability::TemporalSatisfaction)
        .collect();
    assert_eq!(
        temporal_advertisements
            .into_iter()
            .map(|(_, mode)| mode.to_wire())
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([Mode::Bounded.to_wire(), Mode::Unbounded.to_wire()])
    );
    assert_eq!(
        en1_descriptor.domains(),
        Some(&std::collections::BTreeSet::from([
            DomainKind::Population,
            DomainKind::Integer,
        ]))
    );
    assert!(en1_descriptor.evidence_kinds().is_empty());
    assert_eq!(en1_descriptor.dynamics(), None);
    assert_ne!(en1_descriptor.id(), en4_descriptor.id());

    let ordinary_workspace = crate::analyze_cli_support::Workspace::new("qsl-3178-en1-route");
    let ordinary = crate::analyze_cli_support::analyze_with_providers(
        &crate::analyze_cli_support::counter_request(
            &ordinary_workspace,
            &crate::analyze_cli_support::bounded(),
            json!([{"claim": "Bounded"}]),
        ),
        vec![Engine::hybrid_reference().expect("the hybrid provider manifest admits")],
    )
    .item(0);
    assert_eq!(
        ordinary["request"]["kind"], "temporal-satisfaction",
        "{ordinary}"
    );
    assert!(
        ordinary["request"].get("requirements").is_none(),
        "ordinary temporal items omit requirements: {ordinary}"
    );
    assert_eq!(
        ordinary["request"]["candidates"]["backends"],
        json!([en1::BACKEND_ID]),
        "{ordinary}"
    );

    let hybrid = crate::hybrid_requests::first_item(
        "qsl-3178-hybrid-route",
        &crate::hybrid_requests::braking_pair(),
        json!([{"claim": "SlowEnough"}]),
        json!({}),
        vec![Engine::hybrid_reference().expect("the hybrid provider manifest admits")],
    )
    .1;
    assert_eq!(
        hybrid["request"]["kind"], "temporal-satisfaction",
        "{hybrid}"
    );
    assert_eq!(
        hybrid["request"]["candidates"]["backends"],
        json!(["fsl-hybrid-reference"]),
        "{hybrid}"
    );
}

const BACKEND: &str = "vendor.Backend-A_1";

fn descriptor(
    id: &str,
    origin: ProviderOrigin,
    party: fsl_route::ProviderParty,
    kind: Option<&str>,
    domain: &str,
) -> Result<fsl_route::BackendDescriptor, fsl_route::RegistrationRefusal> {
    fsl_route::descriptor_from_manifest_with_max_cases(
        Candidate::new(BackendId::new(id)),
        origin,
        party,
        [(kind, Some(Mode::Bounded.to_wire()))],
        ManifestMembers {
            domains: Some(&[domain]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
        MaxCasesMember::Count(12),
    )
}

#[trace("TC-772", "FR-288-AC-1")]
#[test]
fn one_manifest_converts_to_descriptors_equal_except_for_host_origin() {
    let linked = descriptor(
        BACKEND,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        Some(capability_wire(Capability::ValueValidity)),
        DomainKind::Integer.to_wire(),
    )
    .expect("linked manifest fields admit");
    let process = descriptor(
        BACKEND,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        Some(capability_wire(Capability::ValueValidity)),
        DomainKind::Integer.to_wire(),
    )
    .expect("the same manifest fields admit for a process provider");

    assert_eq!(linked.origin(), ProviderOrigin::Linked);
    assert_eq!(process.origin(), ProviderOrigin::Process);
    assert_eq!(linked.id(), process.id());
    assert_eq!(
        linked.advertises().collect::<Vec<_>>(),
        process.advertises().collect::<Vec<_>>()
    );
    assert_eq!(linked.domains(), process.domains());
    assert_eq!(linked.max_cases(), process.max_cases());
    assert_eq!(linked.fairness_kinds(), process.fairness_kinds());
    assert_eq!(linked.evidence_kinds(), process.evidence_kinds());
    assert_eq!(linked.memory_models(), process.memory_models());
    assert_eq!(linked.reductions(), process.reductions());
    assert_eq!(linked.state_graph_forms(), process.state_graph_forms());
    assert_eq!(linked.options(), process.options());
    assert_eq!(linked.option_defaults(), process.option_defaults());
    assert_eq!(linked.dynamics(), process.dynamics());
    assert_eq!(linked.solver_bounds(), process.solver_bounds());
    assert_eq!(linked.decides_timed(), process.decides_timed());
    assert_eq!(
        linked.decides_task_product(),
        process.decides_task_product()
    );
}

#[trace("TC-772", "FR-288-AC-2")]
#[test]
fn manifest_identity_is_verbatim_and_other_fields_change_descriptor_capabilities() {
    let base = descriptor(
        BACKEND,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        Some(capability_wire(Capability::ValueValidity)),
        DomainKind::Integer.to_wire(),
    )
    .expect("base manifest fields admit");
    assert_eq!(base.id().as_str(), BACKEND);

    let changed_kind = descriptor(
        BACKEND,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        Some(capability_wire(Capability::OperationContract)),
        DomainKind::Integer.to_wire(),
    )
    .expect("changed advertised kind admits");
    assert_ne!(
        base.advertises().collect::<Vec<_>>(),
        changed_kind.advertises().collect::<Vec<_>>()
    );
    assert_eq!(changed_kind.id().as_str(), BACKEND);

    let changed_domain = descriptor(
        BACKEND,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        Some(capability_wire(Capability::ValueValidity)),
        DomainKind::Collection.to_wire(),
    )
    .expect("changed domain admits");
    assert_ne!(base.domains(), changed_domain.domains());
    assert_eq!(changed_domain.id().as_str(), BACKEND);

    let changed_option = base
        .clone()
        .with_options([("mode".to_owned(), "strict".to_owned())]);
    assert_ne!(base.option_defaults(), changed_option.option_defaults());
    assert_eq!(changed_option.id().as_str(), BACKEND);

    let changed_bound = base
        .clone()
        .with_max_cases(NonZeroU64::new(13).expect("positive bound"));
    assert_ne!(base.max_cases(), changed_bound.max_cases());
    assert_eq!(changed_bound.id().as_str(), BACKEND);
}

#[trace("TC-772", "FR-288-AC-3")]
#[test]
fn manifest_without_advertised_kind_is_refused_and_only_valid_descriptor_registers() {
    let refusal = descriptor(
        BACKEND,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        None,
        DomainKind::Integer.to_wire(),
    )
    .expect_err("missing advertised kind is refused by the manifest conversion");
    assert_eq!(refusal.cause(), &RegistrationCause::AbsentKind);

    let valid = descriptor(
        "vendor.Valid_2",
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        Some(capability_wire(Capability::ValueValidity)),
        DomainKind::Integer.to_wire(),
    )
    .expect("valid manifest converts");
    let mut registry = Registry::new();
    registry
        .register(valid)
        .expect("valid descriptor registers");
    assert_eq!(
        registry
            .backends()
            .map(BackendId::as_str)
            .collect::<Vec<_>>(),
        ["vendor.Valid_2"]
    );
}
