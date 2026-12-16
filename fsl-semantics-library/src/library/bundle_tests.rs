// SPDX-License-Identifier: AGPL-3.0-or-later
//! `library::bundle` tests (TC-491). They hold the scenarios that were backed
//! by the retired source-package resolver (FSpec FR-131-AC-1 to AC-3,
//! FR-339-AC-3), now over `link_bundle`, whose roots are exact `DefinitionRef`s and so need no
//! parsed source.
use std::collections::BTreeSet;

use filament_semantic_value::selection::DefinitionRef;
use fsl_cst::CompleteCause;
use fsl_foundation::selection::MAX_SELECTED_DEFINITIONS;
use fsl_foundation::Code;
use ix_trace_rs::trace;

use super::bundle::{
    link_bundle, BundleRefusal, CapabilityId, Definition, DefinitionCatalog, DefinitionRole, Facet,
    LinkedBundle, PackageError, PackageLimitKind, ReaderAuthority, ResolutionCause,
    ResolvedPackageLimits,
};
use super::profile_closure::{resolve_profile_closure, ProfileClosureRefusal};

const READER_AUTHORITY: ReaderAuthority = ReaderAuthority::fixture();

const COMPLETE_DEFINITION_ROLES: [(&str, DefinitionRole); 9] = [
    ("filament.source.complete/v1", DefinitionRole::Source),
    (
        "filament.value.complete/v1",
        DefinitionRole::ValueModelExpression,
    ),
    ("filament.temporal.complete/v1", DefinitionRole::Temporal),
    (
        "filament.observation.complete/v1",
        DefinitionRole::Observation,
    ),
    ("filament.protocol.complete/v1", DefinitionRole::Protocol),
    ("filament.runtime.complete/v1", DefinitionRole::Runtime),
    ("filament.method.complete/v1", DefinitionRole::MethodPlan),
    ("filament.backend.complete/v1", DefinitionRole::Backend),
    (
        "filament.tooling.complete/v1",
        DefinitionRole::ToolingEvidence,
    ),
];

fn inventory() -> BTreeSet<CapabilityId> {
    CapabilityId::complete_inventory().into_iter().collect()
}

/// The authority every fixture definition is published under.
const AUTHORITY: &str = "agent-ix";

fn definition(
    identity: &str,
    role: DefinitionRole,
    dependencies: BTreeSet<DefinitionRef>,
    capabilities: BTreeSet<CapabilityId>,
    bytes: &[u8],
) -> Definition {
    Definition::from_exact_bytes(
        &READER_AUTHORITY,
        AUTHORITY,
        identity,
        role,
        dependencies,
        capabilities,
        bytes,
    )
    .unwrap()
}

/// The nine complete-V1 facet definitions; the first carries the whole
/// 179-capability inventory.
fn complete_definitions() -> Vec<Definition> {
    COMPLETE_DEFINITION_ROLES
        .into_iter()
        .enumerate()
        .map(|(index, (identity, role))| {
            definition(
                identity,
                role,
                BTreeSet::new(),
                if index == 0 {
                    inventory()
                } else {
                    BTreeSet::new()
                },
                format!("fixture complete definition artifact {index}\n").as_bytes(),
            )
        })
        .collect()
}

fn roots(definitions: &[Definition]) -> Vec<DefinitionRef> {
    definitions
        .iter()
        .map(|definition| definition.exact().clone())
        .collect()
}

/// Link the first `root_count` definitions as roots over a catalog of all of
/// them.
fn link_roots(
    definitions: &[Definition],
    root_count: usize,
    limits: ResolvedPackageLimits,
) -> Result<LinkedBundle, BundleRefusal> {
    link_bundle(
        &roots(&definitions[..root_count]),
        &DefinitionCatalog::new(definitions.to_vec()).unwrap(),
        limits,
    )
}

/// FR-036-AC-8 / TC-114 row 7: the lower profile resolver retains the exact
/// ObservationBinding closure, including the registered finite-global
/// Protocol dependency, without requiring a complete-V1 bundle.
#[trace("FR-036-AC-8", "TC-114")]
#[test]
fn observation_binding_profile_closes_over_registered_protocol_definition() {
    let protocol = definition(
        "filament.protocol.finite-global/v1",
        DefinitionRole::Protocol,
        BTreeSet::new(),
        BTreeSet::new(),
        b"registered finite-global protocol",
    );
    let protocol_ref = protocol.exact().clone();
    let observation = definition(
        "filament.observation.binding/v1",
        DefinitionRole::Observation,
        [protocol_ref.clone()].into_iter().collect(),
        BTreeSet::new(),
        b"registered observation binding",
    );
    let observation_ref = observation.exact().clone();
    let catalog = DefinitionCatalog::new(vec![observation, protocol]).unwrap();
    let closure =
        resolve_profile_closure(&observation_ref, &catalog, ResolvedPackageLimits::default())
            .expect("the exact registered dependency closure resolves");
    assert_eq!(closure.selected(), &observation_ref);
    assert_eq!(closure.role(), DefinitionRole::Observation);
    assert_eq!(
        closure.definitions(),
        &[observation_ref, protocol_ref].into_iter().collect()
    );
}

/// FR-036-AC-8 / TC-114 row 7: omission and an incompatible definition
/// remain typed closure failures.
#[trace("FR-036-AC-8", "TC-114")]
#[test]
fn observation_binding_profile_refuses_omitted_or_incompatible_protocol_definition() {
    let protocol_ref = DefinitionRef::new(AUTHORITY, "filament.protocol.finite-global/v1").unwrap();
    let observation = definition(
        "filament.observation.binding/v1",
        DefinitionRole::Observation,
        [protocol_ref.clone()].into_iter().collect(),
        BTreeSet::new(),
        b"registered observation binding",
    );
    let observation_ref = observation.exact().clone();
    let missing = DefinitionCatalog::new(vec![observation.clone()]).unwrap();
    assert!(matches!(
        resolve_profile_closure(&observation_ref, &missing, ResolvedPackageLimits::default()),
        Err(ProfileClosureRefusal::Dependency(refusal))
            if matches!(refusal.cause, PackageError::MissingDefinition(ref found) if found == &protocol_ref)
    ));

    let incompatible = definition(
        "filament.protocol.finite-global/v1",
        DefinitionRole::Observation,
        BTreeSet::new(),
        BTreeSet::new(),
        b"wrong role for registered protocol identity",
    );
    let catalog = DefinitionCatalog::new(vec![observation, incompatible]).unwrap();
    assert_eq!(
        resolve_profile_closure(&observation_ref, &catalog, ResolvedPackageLimits::default()),
        Err(ProfileClosureRefusal::IncompatibleProtocolDependency)
    );
}

fn link_complete(definitions: &[Definition]) -> LinkedBundle {
    link_roots(definitions, 9, ResolvedPackageLimits::default()).unwrap()
}

/// FR-111-AC-7: the refusal's (code, cause) pair is one the catalog lists.
fn assert_catalogued(refusal: &BundleRefusal) {
    assert!(
        refusal.cause_tag.is_cause_of(refusal.code),
        "{:?} is not a cause of {:?}",
        refusal.cause_tag,
        refusal.code
    );
}

#[trace("TC-491", "FR-111-AC-1", "FSpec-FR-131-AC-1", "FSpec-FR-131-AC-2")]
#[test]
fn capability_inventory_round_trips_through_one_shared_family_authority() {
    let inventory = CapabilityId::complete_inventory();
    assert_eq!(inventory.len(), 179);
    for capability in &inventory {
        assert_eq!(
            CapabilityId::complete(capability.as_str()).unwrap(),
            *capability
        );
    }
    for added in ["V1-SRC-016", "V1-TYPE-032", "V1-TOOL-011"] {
        assert!(inventory
            .iter()
            .any(|capability| capability.as_str() == added));
    }
    for outside in [
        "V1-SRC-000",
        "V1-SRC-999",
        "V1-UNKNOWN-001",
        "V1-SRC-X",
        "V1-OTHER-001",
    ] {
        assert!(matches!(
            CapabilityId::complete(outside),
            Err(PackageError::UnknownCapability(value)) if value == outside
        ));
    }
}

#[trace(
    "TC-491",
    "FR-111-AC-1",
    "FSpec-FR-131-AC-1",
    "FSpec-FR-131-AC-2",
    "FSpec-FR-131-AC-3",
    "FSpec-FR-339-AC-3"
)]
#[test]
fn roots_covering_the_facets_and_capabilities_link() {
    let definitions = complete_definitions();
    let linked = link_complete(&definitions);
    assert_eq!(linked.definitions().len(), definitions.len());
    assert_eq!(linked.bundle().capabilities().len(), 179);
    assert_eq!(linked.bundle().facets().len(), Facet::all().len());
    assert_eq!(linked.limits(), ResolvedPackageLimits::default());
    for definition in &definitions {
        assert!(linked.definitions().contains_key(definition.exact()));
    }
}

#[trace("TC-491", "FR-111-AC-2", "FSpec-FR-131-AC-2", "FSpec-FR-131-AC-3")]
#[test]
fn roots_resolve_by_identity_and_an_unknown_identity_refuses_naming_its_index() {
    let definitions = complete_definitions();

    // Unknown: the catalog lacks the root's identity (root 0).
    let unknown = link_bundle(
        &roots(&definitions),
        &DefinitionCatalog::new(definitions[1..].to_vec()).unwrap(),
        ResolvedPackageLimits::default(),
    )
    .unwrap_err();
    assert_eq!(unknown.code, Code::UnknownProfile);
    assert_eq!(unknown.cause_tag, ResolutionCause::UnsupportedSelection);
    assert_eq!(unknown.root, Some(0));
    assert!(matches!(unknown.cause, PackageError::MissingDefinition(_)));
    assert_catalogued(&unknown);

    // A root naming a catalog identity under another authority finds
    // nothing: identity is the `{authority, identity}` pair.
    let mut foreign = roots(&definitions);
    foreign[4] = DefinitionRef::new("other-authority", definitions[4].exact().identity()).unwrap();
    let other_authority = link_bundle(
        &foreign,
        &DefinitionCatalog::new(definitions.clone()).unwrap(),
        ResolvedPackageLimits::default(),
    )
    .unwrap_err();
    assert_eq!(other_authority.code, Code::UnknownProfile);
    assert_eq!(
        other_authority.cause_tag,
        ResolutionCause::UnsupportedSelection
    );
    assert_eq!(other_authority.root, Some(4));
    assert_eq!(
        other_authority.cause,
        PackageError::MissingDefinition(foreign[4].clone())
    );
    assert_catalogued(&other_authority);

    // A root whose identity the catalog holds resolves by identity alone,
    // whatever bytes the catalog's definition carries.
    let mut rebytes = definitions.clone();
    rebytes[2] = definition(
        definitions[2].exact().identity(),
        DefinitionRole::Temporal,
        BTreeSet::new(),
        BTreeSet::new(),
        b"other definition bytes under the same identity",
    );
    let linked = link_bundle(
        &roots(&definitions),
        &DefinitionCatalog::new(rebytes).unwrap(),
        ResolvedPackageLimits::default(),
    )
    .expect("a root resolves by identity alone");
    assert_eq!(
        linked.definitions()[definitions[2].exact()].exact_bytes(),
        b"other definition bytes under the same identity"
    );
}

#[trace("TC-491", "FR-111-AC-2", "FSpec-FR-131-AC-2")]
#[test]
fn a_dependency_edge_to_an_absent_definition_refuses_missing_selection() {
    let mut definitions = complete_definitions();
    let absent = definition(
        "filament.absent.complete/v1",
        DefinitionRole::MethodPlan,
        BTreeSet::new(),
        BTreeSet::new(),
        b"absent from the catalog",
    );
    definitions[3] = definition(
        definitions[3].exact().identity(),
        DefinitionRole::Observation,
        BTreeSet::from([absent.exact().clone()]),
        BTreeSet::new(),
        b"observation root with a missing dependency",
    );
    let missing = link_roots(&definitions, 9, ResolvedPackageLimits::default()).unwrap_err();
    assert_eq!(missing.code, Code::MissingImport);
    assert!(matches!(missing.cause, PackageError::MissingDefinition(_)));
    assert_eq!(missing.cause_tag, ResolutionCause::MissingSelection);
    assert_eq!(missing.root, Some(3));
    assert_catalogued(&missing);

    // An edge naming a catalog identity under another authority, selected
    // nowhere else, finds nothing either.
    let mut definitions = complete_definitions();
    let foreign = DefinitionRef::new("other-authority", definitions[5].exact().identity()).unwrap();
    definitions[3] = definition(
        definitions[3].exact().identity(),
        DefinitionRole::Observation,
        BTreeSet::from([foreign.clone()]),
        BTreeSet::new(),
        b"observation root naming the runtime identity under another authority",
    );
    let roots_without_runtime: Vec<_> = roots(&definitions)
        .into_iter()
        .filter(|root| root.identity() != foreign.identity())
        .collect();
    let missing = link_bundle(
        &roots_without_runtime,
        &DefinitionCatalog::new(definitions).unwrap(),
        ResolvedPackageLimits::default(),
    )
    .unwrap_err();
    assert_eq!(missing.code, Code::MissingImport);
    assert_eq!(missing.cause, PackageError::MissingDefinition(foreign));
    assert_eq!(missing.cause_tag, ResolutionCause::MissingSelection);
    assert_eq!(missing.root, Some(3));
    assert_catalogued(&missing);
}

#[trace("TC-491", "FR-111-AC-3", "FSpec-FR-131-AC-2")]
#[test]
fn one_identity_selected_under_two_authorities_refuses_naming_both() {
    let transitive = definition(
        "acme.transitive",
        DefinitionRole::MethodPlan,
        BTreeSet::new(),
        BTreeSet::new(),
        b"transitive definition",
    );
    let left = transitive.exact().clone();
    let right = DefinitionRef::new("other-authority", "acme.transitive").unwrap();
    let mut definitions = complete_definitions();
    definitions[2] = definition(
        definitions[2].exact().identity(),
        DefinitionRole::Temporal,
        BTreeSet::from([left.clone()]),
        BTreeSet::new(),
        b"temporal root selecting the transitive identity under agent-ix",
    );
    definitions[3] = definition(
        definitions[3].exact().identity(),
        DefinitionRole::Observation,
        BTreeSet::from([right.clone()]),
        BTreeSet::new(),
        b"observation root selecting it under another authority",
    );
    definitions.push(transitive);

    // A root and a reached definition.
    let conflict = link_roots(&definitions, 9, ResolvedPackageLimits::default()).unwrap_err();
    assert_eq!(conflict.code, Code::AmbiguousDeclaration);
    assert_eq!(conflict.cause_tag, ResolutionCause::ConflictingAuthority);
    assert_eq!(conflict.root, Some(3));
    let PackageError::ConflictingDefinitions(details) = conflict.cause else {
        panic!("expected a typed transitive definition conflict")
    };
    assert_eq!(details.first, left);
    assert_eq!(details.first_root, 2);
    assert_eq!(details.second, right);

    // Two roots.
    let both = link_bundle(
        &[left.clone(), right.clone()],
        &DefinitionCatalog::new(definitions).unwrap(),
        ResolvedPackageLimits::default(),
    )
    .unwrap_err();
    assert_eq!(both.code, Code::AmbiguousDeclaration);
    assert_eq!(both.cause_tag, ResolutionCause::ConflictingAuthority);
    assert_eq!(both.root, Some(1));
    let PackageError::ConflictingDefinitions(details) = &both.cause else {
        panic!("expected a typed two-root conflict")
    };
    assert_eq!(details.first, left);
    assert_eq!(details.first_root, 0);
    assert_eq!(details.second, right);
    assert_catalogued(&both);
}

#[trace("TC-491", "FR-111-AC-3", "FSpec-FR-131-AC-2")]
#[test]
fn a_dependency_cycle_refuses_naming_the_cycle_in_path_order() {
    let a_ref = definition(
        "acme.cycle.a",
        DefinitionRole::MethodPlan,
        BTreeSet::new(),
        BTreeSet::new(),
        b"cycle a",
    )
    .exact()
    .clone();
    let b_ref = definition(
        "acme.cycle.b",
        DefinitionRole::MethodPlan,
        BTreeSet::new(),
        BTreeSet::new(),
        b"cycle b",
    )
    .exact()
    .clone();
    // A definition's reference does not depend on its bytes, so the two can name
    // each other.
    let a = definition(
        "acme.cycle.a",
        DefinitionRole::MethodPlan,
        BTreeSet::from([b_ref.clone()]),
        BTreeSet::new(),
        b"cycle a",
    );
    let b = definition(
        "acme.cycle.b",
        DefinitionRole::MethodPlan,
        BTreeSet::from([a_ref.clone()]),
        BTreeSet::new(),
        b"cycle b",
    );
    let refusal = link_bundle(
        std::slice::from_ref(&a_ref),
        &DefinitionCatalog::new(vec![a, b]).unwrap(),
        ResolvedPackageLimits::default(),
    )
    .unwrap_err();
    assert_eq!(refusal.code, Code::InvalidPackage);
    assert_eq!(refusal.cause_tag, ResolutionCause::DefinitionCycle);
    assert_eq!(refusal.root, Some(0));
    assert_eq!(
        refusal.cause,
        PackageError::DefinitionCycle(vec![a_ref.clone(), b_ref, a_ref])
    );
    assert_catalogued(&refusal);
}

#[trace(
    "TC-491",
    "FR-111-AC-1",
    "FR-111-AC-4",
    "FSpec-FR-131-AC-1",
    "FSpec-FR-131-AC-2",
    "FSpec-FR-131-AC-3",
    "FSpec-FR-339-AC-3"
)]
#[test]
fn a_missing_facet_or_capability_refuses_and_no_backend_input_exists() {
    let definitions = complete_definitions();
    let linked = link_complete(&definitions);
    assert_eq!(linked.bundle().capabilities().len(), 179);
    assert_eq!(CapabilityId::complete_inventory().len(), 179);

    // A broader or a narrower known-backend set only decides
    // `validate_known_capabilities`.
    assert_eq!(
        linked.bundle().validate_known_capabilities(&inventory()),
        Ok(())
    );
    let narrower: BTreeSet<_> = inventory().into_iter().skip(1).collect();
    assert!(matches!(
        linked.bundle().validate_known_capabilities(&narrower),
        Err(PackageError::UnknownCapability(_))
    ));
    let incomplete: Vec<_> = definitions
        .iter()
        .filter(|definition| definition.exact().identity() != "filament.observation.complete/v1")
        .cloned()
        .collect();
    let refusal = link_roots(
        &incomplete,
        incomplete.len(),
        ResolvedPackageLimits::default(),
    )
    .unwrap_err();
    assert_eq!(
        refusal.cause,
        PackageError::MissingFacet(Facet::Observation)
    );
    assert_eq!(
        (refusal.code, refusal.cause_tag),
        (Code::InvalidPackage, ResolutionCause::FeatureSetMismatch)
    );
    assert_eq!(refusal.root, None);
    assert_catalogued(&refusal);

    let mut fewer = definitions.clone();
    let dropped = CapabilityId::complete("V1-TOOL-011").unwrap();
    let retained: BTreeSet<_> = inventory()
        .into_iter()
        .filter(|capability| capability != &dropped)
        .collect();
    fewer[0] = reinterpret_definition(
        &definitions[0],
        DefinitionRole::Source,
        BTreeSet::new(),
        retained,
    );
    let roles: BTreeSet<_> = fewer.iter().map(Definition::role).collect();
    assert_eq!(roles.len(), Facet::all().len(), "all facets remain");
    let refusal = link_roots(&fewer, 9, ResolvedPackageLimits::default()).unwrap_err();
    assert_eq!(refusal.cause, PackageError::MissingCapability(dropped));
    assert_eq!(
        (refusal.code, refusal.cause_tag),
        (
            Code::UnknownRequiredFeature,
            ResolutionCause::UnsupportedFeature
        )
    );
    assert_catalogued(&refusal);
}

fn reinterpret_definition(
    definition: &Definition,
    role: DefinitionRole,
    dependencies: BTreeSet<DefinitionRef>,
    capabilities: BTreeSet<CapabilityId>,
) -> Definition {
    self::definition(
        definition.exact().identity(),
        role,
        dependencies,
        capabilities,
        definition.exact_bytes(),
    )
}
/// The FR-131 half of the former compiled-model test: a definition root that
/// names a compiled model's identity is a root the catalog lacks, so it
/// refuses `unsupported-selection`; model selections resolve only through I1
/// (FR-056), never here.
#[trace("TC-491", "FR-111-AC-2", "FSpec-FR-131-AC-1", "FSpec-FR-131-AC-2")]
#[test]
fn a_root_naming_a_compiled_models_identity_is_not_a_definition_root() {
    let definitions = complete_definitions();
    let model_named = definition(
        "acme.compiled-model/reading",
        DefinitionRole::ValueModelExpression,
        BTreeSet::new(),
        BTreeSet::new(),
        br#"{"kind":"compiled-model","exports":["Reading"]}"#,
    );
    let mut selected = roots(&definitions);
    selected.push(model_named.exact().clone());
    let refusal = link_bundle(
        &selected,
        &DefinitionCatalog::new(definitions).unwrap(),
        ResolvedPackageLimits::default(),
    )
    .unwrap_err();
    assert_eq!(refusal.code, Code::UnknownProfile);
    assert_eq!(refusal.cause_tag, ResolutionCause::UnsupportedSelection);
    assert_eq!(refusal.root, Some(9));
    assert_catalogued(&refusal);
}

#[trace("TC-491", "FR-111-AC-6", "FSpec-FR-131-AC-2")]
#[test]
fn catalog_and_link_resource_limits_have_exact_boundaries() {
    let definitions = complete_definitions();
    let artifact_bytes: usize = definitions
        .iter()
        .map(|definition| definition.exact_bytes().len())
        .sum();
    let exact = ResolvedPackageLimits {
        definitions: definitions.len(),
        dependency_edges: 0,
        artifact_bytes,
        single_artifact_bytes: artifact_bytes,
    };
    assert!(DefinitionCatalog::with_limits(definitions.clone(), exact).is_ok());
    assert_eq!(
        DefinitionCatalog::with_limits(
            definitions.clone(),
            ResolvedPackageLimits {
                definitions: definitions.len() - 1,
                ..exact
            },
        )
        .unwrap_err(),
        PackageError::ResourceLimit {
            kind: PackageLimitKind::Definitions,
            limit: definitions.len() - 1,
            actual: definitions.len(),
        }
    );
    assert_eq!(
        DefinitionCatalog::with_limits(
            definitions.clone(),
            ResolvedPackageLimits {
                artifact_bytes: artifact_bytes - 1,
                ..exact
            },
        )
        .unwrap_err(),
        PackageError::ResourceLimit {
            kind: PackageLimitKind::ArtifactBytes,
            limit: artifact_bytes - 1,
            actual: artifact_bytes,
        }
    );

    let catalog = DefinitionCatalog::new(definitions.clone()).unwrap();
    let selected = roots(&definitions);
    let link_exact = ResolvedPackageLimits {
        artifact_bytes,
        ..ResolvedPackageLimits::default()
    };
    assert!(link_bundle(&selected, &catalog, link_exact).is_ok());
    let artifact_refusal = link_bundle(
        &selected,
        &catalog,
        ResolvedPackageLimits {
            artifact_bytes: artifact_bytes - 1,
            ..link_exact
        },
    )
    .unwrap_err();
    assert_eq!(artifact_refusal.code, Code::ResourceExhausted);
    assert_eq!(
        artifact_refusal.cause,
        PackageError::ResourceLimit {
            kind: PackageLimitKind::ArtifactBytes,
            limit: artifact_bytes - 1,
            actual: artifact_bytes,
        }
    );
    assert_eq!(
        artifact_refusal.cause_tag,
        ResolutionCause::InsufficientNextCharge
    );
    assert_catalogued(&artifact_refusal);

    let refusal = link_bundle(
        &selected,
        &catalog,
        ResolvedPackageLimits {
            definitions: 1,
            ..ResolvedPackageLimits::default()
        },
    )
    .unwrap_err();
    assert_eq!(refusal.code, Code::ResourceExhausted);
    assert_eq!(
        refusal.cause,
        PackageError::ResourceLimit {
            kind: PackageLimitKind::Definitions,
            limit: 1,
            actual: selected.len(),
        }
    );
}

/// `ResolvedPackageLimits::bounded()` no longer clamps a caller-supplied
/// `definitions` ceiling down to [`ResolvedPackageLimits::default`] (ADR-011 §7.3;
/// NFR-001 "an implementation ceiling is not a domain bound"): a catalog
/// with more definitions than the default (`MAX_SELECTED_DEFINITIONS`, 4096)
/// admits under a caller-raised ceiling that the default itself refuses.
#[trace("TC-491", "FR-111-AC-6", "FSpec-FR-131-AC-2")]
#[test]
fn a_caller_raised_definitions_ceiling_admits_a_catalog_the_default_refuses() {
    let over_default = MAX_SELECTED_DEFINITIONS + 1;
    let definitions: Vec<Definition> = (0..over_default)
        .map(|i| {
            definition(
                &format!("acme.bulk.{i}"),
                DefinitionRole::MethodPlan,
                BTreeSet::new(),
                BTreeSet::new(),
                format!("definition body {i}").as_bytes(),
            )
        })
        .collect();

    assert!(
        matches!(
            DefinitionCatalog::with_limits(definitions.clone(), ResolvedPackageLimits::default()),
            Err(PackageError::ResourceLimit {
                kind: PackageLimitKind::Definitions,
                ..
            })
        ),
        "the default definitions ceiling must refuse a catalog past it"
    );

    let raised = ResolvedPackageLimits {
        definitions: over_default,
        ..ResolvedPackageLimits::default()
    };
    assert!(
        DefinitionCatalog::with_limits(definitions, raised).is_ok(),
        "a caller-raised definitions ceiling must admit what the default refuses"
    );
}

/// Reaching a *caller-raised* `definitions` ceiling (not just
/// the default) still refuses, naming the limit kind
/// ([`PackageLimitKind::Definitions`]) and the caller's own configured
/// bound.
#[trace("TC-491", "FR-111-AC-6", "FSpec-FR-131-AC-2")]
#[test]
fn reaching_a_caller_raised_definitions_ceiling_refuses_naming_the_kind_and_bound() {
    let raised = ResolvedPackageLimits {
        definitions: MAX_SELECTED_DEFINITIONS + 10,
        ..ResolvedPackageLimits::default()
    };
    let definitions: Vec<Definition> = (0..=raised.definitions)
        .map(|i| {
            definition(
                &format!("acme.bulk.{i}"),
                DefinitionRole::MethodPlan,
                BTreeSet::new(),
                BTreeSet::new(),
                format!("definition body {i}").as_bytes(),
            )
        })
        .collect();

    let refusal = DefinitionCatalog::with_limits(definitions, raised).unwrap_err();
    assert_eq!(
        refusal,
        PackageError::ResourceLimit {
            kind: PackageLimitKind::Definitions,
            limit: raised.definitions,
            actual: raised.definitions + 1,
        },
        "must name the raised ceiling actually in force, not the original default"
    );
    assert_eq!(
        refusal.to_string(),
        format!(
            "package resource limit exceeded: definitions (limit {}, reached {}); raise it with `--limit library.definitions=<n>`",
            raised.definitions,
            raised.definitions + 1
        )
    );
}

#[trace("TC-491", "FR-111-AC-6", "FSpec-FR-131-AC-1", "FSpec-FR-131-AC-2")]
#[test]
fn dependency_edge_limits_admit_exactly_and_refuse_one_below() {
    let leaf = definition(
        "acme.chain.leaf",
        DefinitionRole::MethodPlan,
        BTreeSet::new(),
        BTreeSet::new(),
        b"chain leaf",
    );
    let middle = definition(
        "acme.chain.middle",
        DefinitionRole::MethodPlan,
        BTreeSet::from([leaf.exact().clone()]),
        BTreeSet::new(),
        b"chain middle",
    );
    let mut definitions = complete_definitions();
    definitions[0] = definition(
        definitions[0].exact().identity(),
        DefinitionRole::Source,
        BTreeSet::from([middle.exact().clone()]),
        inventory(),
        b"source root with depth-two dependency chain",
    );
    definitions.extend([middle, leaf]);
    let exact = ResolvedPackageLimits {
        definitions: 11,
        dependency_edges: 2,
        ..ResolvedPackageLimits::default()
    };
    let linked = link_roots(&definitions, 9, exact).unwrap();
    assert_eq!(
        linked.limits(),
        exact,
        "a link records exactly the limits it was checked against"
    );
    assert_eq!(linked.definitions().len(), 11);
    for name in ["acme.chain.middle", "acme.chain.leaf"] {
        assert!(linked
            .definitions()
            .keys()
            .any(|exact| exact.identity() == name));
    }
    // The closure holds 11 definitions: one fewer refuses, at the definition
    // that would be the 11th (root 8).
    let over = link_roots(
        &definitions,
        9,
        ResolvedPackageLimits {
            definitions: 10,
            ..exact
        },
    )
    .unwrap_err();
    assert_eq!(over.code, Code::ResourceExhausted);
    assert_eq!(
        over.cause,
        PackageError::ResourceLimit {
            kind: PackageLimitKind::Definitions,
            limit: 10,
            actual: 11,
        }
    );
    assert_eq!(over.cause_tag, ResolutionCause::InsufficientNextCharge);
    assert_eq!(over.root, Some(8));
    let raised = ResolvedPackageLimits {
        definitions: ResolvedPackageLimits::default().definitions + 1,
        dependency_edges: ResolvedPackageLimits::default().dependency_edges + 1,
        artifact_bytes: ResolvedPackageLimits::default().artifact_bytes + 1,
        single_artifact_bytes: ResolvedPackageLimits::default().single_artifact_bytes + 1,
    };
    assert_eq!(
        link_roots(&definitions, 9, raised).unwrap().limits(),
        raised,
        "a caller-raised limit is recorded as given, never clamped to the default"
    );
    let edges = link_roots(
        &definitions,
        9,
        ResolvedPackageLimits {
            dependency_edges: 1,
            ..exact
        },
    )
    .unwrap_err();
    assert_eq!(
        edges.cause,
        PackageError::ResourceLimit {
            kind: PackageLimitKind::DependencyEdges,
            limit: 1,
            actual: 2,
        }
    );
    assert_eq!(edges.code, Code::ResourceExhausted);
    assert_eq!(edges.root, Some(0));
}

/// FR-111: a dependency chain of any length within the limits closes.
/// Only `dependency_edges` bounds the closure; the chain here is longer than
/// any fixed depth ceiling the default limits ever carried.
#[trace("TC-491", "FR-111-AC-6", "FSpec-FR-131-AC-2")]
#[test]
fn a_dependency_chain_of_any_length_closes_within_the_edge_limit() {
    const CHAIN: usize = 2_000;
    let mut definitions = complete_definitions();
    let mut next: Option<DefinitionRef> = None;
    let mut chain = Vec::with_capacity(CHAIN);
    for index in (0..CHAIN).rev() {
        let link = definition(
            &format!("acme.chain.link{index}"),
            DefinitionRole::MethodPlan,
            next.iter().cloned().collect(),
            BTreeSet::new(),
            format!("chain link {index}").as_bytes(),
        );
        next = Some(link.exact().clone());
        chain.push(link);
    }
    definitions[0] = definition(
        definitions[0].exact().identity(),
        DefinitionRole::Source,
        next.iter().cloned().collect(),
        inventory(),
        b"source root over a long dependency chain",
    );
    let total = definitions.len() + CHAIN;
    definitions.extend(chain);
    let limits = ResolvedPackageLimits {
        definitions: total,
        dependency_edges: CHAIN,
        ..ResolvedPackageLimits::default()
    };
    let linked = link_roots(&definitions, 9, limits).unwrap();
    assert_eq!(linked.definitions().len(), total);
    let refused = link_roots(
        &definitions,
        9,
        ResolvedPackageLimits {
            dependency_edges: CHAIN - 1,
            ..limits
        },
    )
    .unwrap_err();
    assert_eq!(refused.code, Code::ResourceExhausted);
    assert_eq!(
        refused.cause,
        PackageError::ResourceLimit {
            kind: PackageLimitKind::DependencyEdges,
            limit: CHAIN - 1,
            actual: CHAIN,
        }
    );
}

/// The setting, bound and count a library resource refusal names.
fn limit_outcome(error: &PackageError) -> (fsl_foundation::Setting, usize, usize) {
    match error {
        PackageError::ResourceLimit {
            kind,
            limit,
            actual,
        } => (kind.setting(), *limit, *actual),
        other => panic!("expected a resource limit, got {other:?}"),
    }
}

/// FR-255-AC-1 and AC-4 for `library.*`: each of the four limits, driven by
/// the catalog or the link past its bound, refuses naming its own setting,
/// and the same input is admitted once that bound is raised to the count it
/// reached.
#[trace("TC-720", "FR-255-AC-1")]
#[trace("TC-721", "FR-255-AC-4")]
#[test]
fn each_library_limit_refuses_naming_its_setting_and_admits_once_raised() {
    use fsl_foundation::Setting;

    let definitions = complete_definitions();
    let artifact_bytes: usize = definitions
        .iter()
        .map(|definition| definition.exact_bytes().len())
        .sum();
    let largest = definitions
        .iter()
        .map(|definition| definition.exact_bytes().len())
        .max()
        .unwrap();
    let exact = ResolvedPackageLimits {
        definitions: definitions.len(),
        artifact_bytes,
        single_artifact_bytes: largest,
        ..ResolvedPackageLimits::default()
    };
    assert!(DefinitionCatalog::with_limits(definitions.clone(), exact).is_ok());
    for (setting, lowered, bound, reached) in [
        (
            Setting::LibraryDefinitions,
            ResolvedPackageLimits {
                definitions: definitions.len() - 1,
                ..exact
            },
            definitions.len() - 1,
            definitions.len(),
        ),
        (
            Setting::LibraryArtifactBytes,
            ResolvedPackageLimits {
                artifact_bytes: artifact_bytes - 1,
                ..exact
            },
            artifact_bytes - 1,
            artifact_bytes,
        ),
        (
            Setting::LibrarySingleArtifactBytes,
            ResolvedPackageLimits {
                single_artifact_bytes: largest - 1,
                ..exact
            },
            largest - 1,
            largest,
        ),
    ] {
        let error = DefinitionCatalog::with_limits(definitions.clone(), lowered).unwrap_err();
        assert_eq!(limit_outcome(&error), (setting, bound, reached));
    }

    const CHAIN: usize = 3;
    let mut chained = complete_definitions();
    let mut next: Option<DefinitionRef> = None;
    let mut chain = Vec::with_capacity(CHAIN);
    for index in (0..CHAIN).rev() {
        let link = definition(
            &format!("acme.chain.link{index}"),
            DefinitionRole::MethodPlan,
            next.iter().cloned().collect(),
            BTreeSet::new(),
            format!("chain link {index}").as_bytes(),
        );
        next = Some(link.exact().clone());
        chain.push(link);
    }
    chained[0] = definition(
        chained[0].exact().identity(),
        DefinitionRole::Source,
        next.iter().cloned().collect(),
        inventory(),
        b"source root over a short dependency chain",
    );
    let total = chained.len() + CHAIN;
    chained.extend(chain);
    let limits = ResolvedPackageLimits {
        definitions: total,
        dependency_edges: CHAIN,
        ..ResolvedPackageLimits::default()
    };
    assert!(link_roots(&chained, 9, limits).is_ok());
    let refused = link_roots(
        &chained,
        9,
        ResolvedPackageLimits {
            dependency_edges: CHAIN - 1,
            ..limits
        },
    )
    .unwrap_err();
    assert_eq!(
        limit_outcome(&refused.cause),
        (Setting::LibraryDependencyEdges, CHAIN - 1, CHAIN)
    );
}

/// Every `ResolutionCause` paired with the layer-1 `CompleteCause` of the
/// same name. The macro builds an exhaustive `match` over the listed
/// variants with no `_` arm, so a variant left out of the list fails to
/// compile (E0004), and the list is the one the test iterates.
macro_rules! resolution_causes {
    ($($variant:ident),+ $(,)?) => {{
        fn covered(cause: ResolutionCause) {
            match cause {
                $(ResolutionCause::$variant => {})+
            }
        }
        vec![$({
            covered(ResolutionCause::$variant);
            (ResolutionCause::$variant, CompleteCause::$variant)
        }),+]
    }};
}

/// Layer 3's resolution cause tags are a subset of layer 1's complete cause
/// vocabulary: each spells the same catalog tag and is admitted for exactly
/// the same codes as the `fsl_cst::CompleteCause` of the same name.
#[trace("TC-491", "FR-111-AC-7", "FSpec-FR-131-AC-2")]
#[test]
fn resolution_causes_match_the_complete_cause_catalog() {
    let pairs = resolution_causes![
        UnsupportedSelection,
        InsufficientNextCharge,
        MissingSelection,
        ConflictingAuthority,
        DuplicateMember,
        InvalidValue,
        DefinitionCycle,
        FeatureSetMismatch,
        UnknownFeature,
        UnsupportedFeature,
    ];
    for (resolution, complete) in pairs {
        assert_eq!(resolution.as_str(), complete.as_str());
        for code in Code::all() {
            assert_eq!(
                resolution.is_cause_of(*code),
                complete.is_cause_of(*code),
                "{resolution:?} and {complete:?} disagree on {code:?}"
            );
        }
    }
}

/// A catalog holding one definition identity twice refuses at construction
/// (`invalid_package`/`duplicate-member`).
#[trace("TC-491", "FR-111-AC-7", "FSpec-FR-131-AC-2")]
#[test]
fn a_catalog_holding_one_definition_identity_twice_refuses() {
    let definitions = complete_definitions();
    let error =
        DefinitionCatalog::new(vec![definitions[0].clone(), definitions[0].clone()]).unwrap_err();
    assert_eq!(error, PackageError::DuplicateDefinition);
    let other_bytes = definition(
        definitions[0].exact().identity(),
        DefinitionRole::Source,
        BTreeSet::new(),
        BTreeSet::new(),
        b"the same identity with other bytes",
    );
    let error = DefinitionCatalog::new(vec![definitions[0].clone(), other_bytes]).unwrap_err();
    assert_eq!(error, PackageError::DuplicateDefinition);
}

/// The size of one definition is a caller limit
/// (`ResolvedPackageLimits::single_artifact_bytes`), not a fixed 1 MiB ceiling refused
/// as invalid bytes. An artifact one byte past the default is built, refused
/// at catalog admission naming the kind and the bound, and admitted once the
/// caller raises the limit to its size.
#[trace("TC-491", "FR-111-AC-6", "FSpec-FR-131-AC-2")]
#[test]
fn single_artifact_bytes_is_a_caller_limit_naming_its_bound() {
    let default = ResolvedPackageLimits::default();
    let oversized = vec![b'x'; default.single_artifact_bytes + 1];
    let large = Definition::from_exact_bytes(
        &READER_AUTHORITY,
        AUTHORITY,
        "acme.large",
        DefinitionRole::MethodPlan,
        BTreeSet::new(),
        BTreeSet::new(),
        &oversized,
    )
    .expect("size is a catalog limit, not an invalid-bytes refusal");
    let expected = PackageError::ResourceLimit {
        kind: PackageLimitKind::SingleArtifactBytes,
        limit: default.single_artifact_bytes,
        actual: default.single_artifact_bytes + 1,
    };
    assert_eq!(
        DefinitionCatalog::with_limits(vec![large.clone()], default).unwrap_err(),
        expected
    );
    assert_eq!(
        expected.to_string(),
        format!(
            "package resource limit exceeded: single_artifact_bytes (limit {}, reached {}); raise it with `--limit library.single_artifact_bytes=<n>`",
            default.single_artifact_bytes,
            default.single_artifact_bytes + 1
        )
    );

    let raised = ResolvedPackageLimits {
        single_artifact_bytes: oversized.len(),
        ..default
    };
    assert!(DefinitionCatalog::with_limits(vec![large], raised).is_ok());
}

/// A link checks `single_artifact_bytes` under its own limits,
/// whatever limits the catalog was built under.
#[trace("TC-491", "FR-111-AC-6", "FSpec-FR-131-AC-2")]
#[test]
fn a_link_enforces_its_own_single_artifact_bytes() {
    let default = ResolvedPackageLimits::default();
    let mut definitions = complete_definitions();
    definitions[0] = definition(
        definitions[0].exact().identity(),
        DefinitionRole::Source,
        BTreeSet::new(),
        inventory(),
        &vec![b'x'; default.single_artifact_bytes + 1],
    );
    let raised = ResolvedPackageLimits {
        single_artifact_bytes: default.single_artifact_bytes + 1,
        ..default
    };
    let catalog = DefinitionCatalog::with_limits(definitions.clone(), raised).unwrap();
    let selected = roots(&definitions);

    let refusal = link_bundle(&selected, &catalog, default).unwrap_err();
    assert_eq!(refusal.code, Code::ResourceExhausted);
    assert_eq!(
        refusal.cause,
        PackageError::ResourceLimit {
            kind: PackageLimitKind::SingleArtifactBytes,
            limit: default.single_artifact_bytes,
            actual: default.single_artifact_bytes + 1,
        }
    );
    assert_catalogued(&refusal);
    assert_eq!(
        link_bundle(&selected, &catalog, raised).unwrap().limits(),
        raised
    );
}
