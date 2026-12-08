// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::spine::{compose, DependencyInput};
use filament_checked::key::DeclarationKey;
use filament_exact::{
    BoundViolation, CardinalityBound, CollectionKind, Incomplete, Integer, Value,
};
use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
use filament_semantic_value::catalog::{
    CatalogCoded, UndefinedCoded, UndefinedReason, UndefinedRecord,
};
use filament_semantic_value::incomplete::IncompleteCoded;
use filament_semantic_value::location::ExpressionOwner as Origin;
use fsl_foundation::SourceIdentity;
use fsl_semantics::model::refusal::ModelRefusalCause;
use ix_trace_rs::trace;
use std::collections::BTreeMap;

#[test]
fn is_identifier_admits_ascii_identifiers_only() {
    assert!(is_identifier("seven"));
    assert!(is_identifier("_seven"));
    assert!(is_identifier("a1"));
    assert!(!is_identifier(""));
    assert!(!is_identifier("7x"));
    assert!(!is_identifier("a.b"));
}

#[trace("FR-1045-AC-5", "FR-100-AC-24")]
#[test]
fn resolver_incomplete_and_refusal_outcomes_keep_their_typed_payloads() {
    use filament_observation::{
        AdmissionOutcome, IncompleteReason, ProducerConfiguration, ProducerDigest, RefusalCause,
        RelationshipDeclaration, RelationshipEndpointDeclaration, RequiredRelationship,
        ResourceKind, Revision, SelectionField, StaticProducerBundle,
    };

    let mut candidate = StaticProducerBundle {
        bundle_identity: Some("ix://test/producer".to_owned()),
        bundle_revision: Some(Revision::new("test", "1")),
        interface_version: Some(filament_observation::PRODUCER_INTERFACE_VERSION.to_owned()),
        configuration: Some(ProducerConfiguration {
            configuration_identity: "ix://test/configuration".to_owned(),
            digest: ProducerDigest {
                label: "filament-canonical-json-1/1".to_owned(),
                value: format!("sha256:{}", "00".repeat(32)),
            },
        }),
        relationships: Some(vec![RelationshipDeclaration {
            relationship_identity: "producer:Order-ships-Shipment".to_owned(),
            source: RelationshipEndpointDeclaration {
                type_identity: "ix://test/Order".to_owned(),
            },
            target: RelationshipEndpointDeclaration {
                type_identity: "ix://test/Shipment".to_owned(),
            },
        }]),
        ..StaticProducerBundle::default()
    };
    candidate.digest = Some(
        candidate
            .canonical_digest_selection()
            .expect("test Producer candidate has a canonical digest"),
    );
    let producer = candidate.admit().expect("test Producer bundle admits");
    let authority = producer.key().clone();
    let source = filament_observation::QualifiedSubject::from_authority(
        authority.clone(),
        filament_observation::SubjectKind::new(b"ix://test/Order".to_vec())
            .expect("non-empty source kind"),
        filament_observation::SubjectIdentity::new(b"o1".to_vec())
            .expect("non-empty source identity"),
    );
    let target = filament_observation::QualifiedSubject::from_authority(
        authority,
        filament_observation::SubjectKind::new(b"ix://test/Shipment".to_vec())
            .expect("non-empty target kind"),
        filament_observation::SubjectIdentity::new(b"s1".to_vec())
            .expect("non-empty target identity"),
    );
    let required =
        RequiredRelationship::new(&producer, "producer:Order-ships-Shipment", source, target)
            .expect("required slot matches Producer endpoints");
    let incomplete = super::relationship_call_outcome(
        AdmissionOutcome::Incomplete {
            reasons: vec![
                IncompleteReason::MissingValuation {
                    record: filament_observation::Identity::new("record:missing"),
                },
                IncompleteReason::MissingRelationship {
                    required: Box::new(required.clone()),
                },
                IncompleteReason::IncompleteRelationshipExtent {
                    required: Box::new(required),
                },
                IncompleteReason::MissingMembership,
                IncompleteReason::MissingClosure,
            ],
        },
        &producer,
    )
    .expect("incomplete admission prevents call evaluation");
    let CallOutcome::RelationshipIncomplete(reasons) = incomplete else {
        panic!("typed incompleteness must remain incomplete");
    };
    assert_eq!(
        reasons[0],
        serde_json::json!({
            "code": "missing-valuation",
            "fields": {"record": "record:missing"}
        })
    );
    let expected_slot = format!(
        "{{\"declaration_identity\":\"producer:Order-ships-Shipment\",\"authority\":{{\"bundle_identity\":\"{}\",\"bundle_revision\":{{\"namespace\":\"{}\",\"value\":\"{}\"}},\"digest\":{{\"label\":\"{}\",\"value\":\"{}\"}}}},\"interface_version\":\"{}\",\"source\":{{\"authority\":{{\"bundle_identity\":\"{}\",\"bundle_revision\":{{\"namespace\":\"{}\",\"value\":\"{}\"}},\"digest\":{{\"label\":\"{}\",\"value\":\"{}\"}}}},\"subject_kind\":\"ix://test/Order\",\"authority_local_object_identity\":\"6f31\"}},\"target\":{{\"authority\":{{\"bundle_identity\":\"{}\",\"bundle_revision\":{{\"namespace\":\"{}\",\"value\":\"{}\"}},\"digest\":{{\"label\":\"{}\",\"value\":\"{}\"}}}},\"subject_kind\":\"ix://test/Shipment\",\"authority_local_object_identity\":\"7331\"}}}}",
        producer.key().bundle_identity,
        producer.key().bundle_revision.namespace,
        producer.key().bundle_revision.value,
        producer.key().digest.label,
        producer.key().digest.value,
        producer.interface_version(),
        producer.key().bundle_identity,
        producer.key().bundle_revision.namespace,
        producer.key().bundle_revision.value,
        producer.key().digest.label,
        producer.key().digest.value,
        producer.key().bundle_identity,
        producer.key().bundle_revision.namespace,
        producer.key().bundle_revision.value,
        producer.key().digest.label,
        producer.key().digest.value,
    );
    assert_eq!(
        reasons[1],
        serde_json::json!({
            "code": "missing-relationship",
            "fields": {"required": expected_slot.clone()}
        })
    );
    assert_eq!(
        reasons[2],
        serde_json::json!({
            "code": "incomplete-relationship-extent",
            "fields": {"required": expected_slot}
        })
    );
    assert_eq!(
        reasons[3],
        serde_json::json!({
            "code": "missing-membership", "fields": {}
        })
    );
    assert_eq!(
        reasons[4],
        serde_json::json!({
            "code": "missing-closure", "fields": {}
        })
    );

    for (limit, expected) in [
        (ResourceKind::Records, "max_records"),
        (ResourceKind::Members, "max_members"),
        (ResourceKind::Relationships, "max_relationships"),
        (
            ResourceKind::RequiredRelationships,
            "max_required_relationships",
        ),
    ] {
        let limited = super::relationship_call_outcome(
            AdmissionOutcome::Refused {
                cause: RefusalCause::ResourceLimit { limit },
            },
            &producer,
        )
        .expect("resource refusal maps to incomplete");
        assert!(matches!(
            limited,
            CallOutcome::RelationshipLimit(actual) if actual == expected
        ));
    }

    let refused = super::relationship_call_outcome(
        AdmissionOutcome::Refused {
            cause: RefusalCause::InvalidSelection(SelectionField::Closure),
        },
        &producer,
    )
    .expect("non-resource refusal remains refusal");
    let CallOutcome::Refused(CallRefusal::Record { code, fields, .. }) = refused else {
        panic!("resolver refusal must retain record form");
    };
    assert_eq!(code.code(), "invalid_runtime_input");
    assert_eq!(code.cause(), "invalid-selection");
    assert_eq!(fields.get("selection").map(String::as_str), Some("closure"));
}

const FIXTURE: &str = include_str!("../../../../tests/fixtures/spine-run.native");

fn source() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "spine-run-fixture")
}

fn call(function: &str, arguments: Vec<CallArgument>) -> Call {
    Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: function.to_owned(),
        arguments,
        accounting: default_accounting(1_000_000),
        supplied: Default::default(),
        backend: filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
    }
}

fn run_fixture(bytes: &str, call: &Call) -> Result<CallOutcome, Box<RunRefusal>> {
    run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "spine-run.native",
            bytes: bytes.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
        call,
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        &Cancel::new(),
    ))
}

const DIVISION_FIXTURE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function q using v(a: Int[-7, 7], b: Int[-3, 3]): Integer pure { if b != 0 then a div b else 0 }\n\
    function r using v(a: Int[-7, 7], b: Int[-3, 3]): Integer pure { if b != 0 then a rem b else 0 }\n";

fn division_call(function: &str, a: i64, b: i64) -> Call {
    call(
        function,
        [("a", a), ("b", b)]
            .into_iter()
            .map(|(parameter, value)| CallArgument {
                parameter: parameter.to_owned(),
                value: Value::Integer(Integer::from(value)),
            })
            .collect(),
    )
}

fn run_division_fixture(
    bytes: &str,
    call: &Call,
    law: Option<crate::AdmittedIntegerDivision>,
) -> Result<CallOutcome, Box<RunRefusal>> {
    crate::spine::run(crate::RunRequest {
        integer_division: law,
        ..crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "spine-run.native",
                bytes: bytes.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            call,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        )
    })
}

fn division_selection(role: crate::DefinitionRole) -> crate::AdmittedIntegerDivision {
    crate::admit_integer_division(&[role.reference()], None).expect("the owner admits its law")
}

fn assert_division_value(result: Result<CallOutcome, Box<RunRefusal>>, expected: i64) {
    let CallOutcome::Completed(CallValue::Integer(value)) = result.expect("division executes")
    else {
        panic!("division must complete with an integer");
    };
    assert_eq!(value, Integer::from(expected));
}

#[test]
#[trace("FR-767-AC-1")]
fn catalog_free_integer_division_runs_each_law_without_an_extension_catalog() {
    use crate::DefinitionRole;

    for (role, cases) in [
        (
            DefinitionRole::IntegerDivisionEuclidean,
            [(-7_i64, 3_i64, -3_i64, 2_i64), (7, -3, -2, 1)],
        ),
        (
            DefinitionRole::IntegerDivisionFloor,
            [(-7, 3, -3, 2), (7, -3, -3, -2)],
        ),
        (
            DefinitionRole::IntegerDivisionTruncating,
            [(-7, 3, -2, -1), (7, -3, -2, 1)],
        ),
    ] {
        let law = division_selection(role);
        for (a, b, quotient, remainder) in cases {
            for (function, expected) in [("q", quotient), ("r", remainder)] {
                assert_division_value(
                    run_division_fixture(
                        DIVISION_FIXTURE,
                        &division_call(function, a, b),
                        Some(law),
                    ),
                    expected,
                );
            }
        }
    }
}

#[test]
#[trace("FR-767-AC-4")]
fn catalog_free_integer_division_without_a_selection_uses_only_the_header_law() {
    let call = division_call("q", -7, 3);
    for result in [
        run_division_fixture(DIVISION_FIXTURE, &call, None),
        run_fixture(DIVISION_FIXTURE, &call),
    ] {
        let refusal = result.expect_err("no division law is selected by default");
        let RunRefusal::Compile(compile) = *refusal else {
            panic!("a missing law refuses before execution");
        };
        assert_eq!(compile.code(), Code::MissingDeclaration);
        assert_eq!(compile.cause(), Some("missing-selection"));
    }
    let headed = DIVISION_FIXTURE.replace(
        "profile v =",
        "profile d = \"filament.value.integer-division.floor/v1\";\nprofile v =",
    );
    assert_division_value(run_division_fixture(&headed, &call, None), -3);
    assert_division_value(run_fixture(&headed, &call), -3);
}

#[test]
#[trace("FR-767-AC-2", "FR-670-AC-5")]
fn catalog_free_integer_division_preserves_header_agreement_and_conflict() {
    use crate::DefinitionRole;

    let headed = DIVISION_FIXTURE.replace(
        "profile v =",
        "profile d = \"filament.value.integer-division.floor/v1\";\nprofile v =",
    );
    let call = division_call("q", -7, 3);
    assert_division_value(
        run_division_fixture(
            &headed,
            &call,
            Some(division_selection(DefinitionRole::IntegerDivisionFloor)),
        ),
        -3,
    );
    let refusal = run_division_fixture(
        &headed,
        &call,
        Some(division_selection(
            DefinitionRole::IntegerDivisionTruncating,
        )),
    )
    .expect_err("a supplied law cannot override the header");
    let RunRefusal::Compile(compile) = *refusal else {
        panic!("a conflicting law refuses before execution");
    };
    assert_eq!(compile.code(), Code::InvalidPackage);
    assert_eq!(compile.cause(), Some("conflicting-definition"));
    let CompileRefusal::Profile { refusals, .. } = *compile else {
        panic!("the original header profile refusal is retained");
    };
    let [refusal] = refusals.as_slice() else {
        panic!("one conflicting header selection");
    };
    assert_eq!(refusal.alias, "d");
    assert_eq!(
        refusal.selected,
        DefinitionRole::IntegerDivisionFloor.identity()
    );
    assert_eq!(
        refusal.root,
        DefinitionRole::IntegerDivisionTruncating.reference()
    );
    let header_literal = format!("\"{}\"", DefinitionRole::IntegerDivisionFloor.identity());
    assert_eq!(
        headed.get(refusal.identity_span.start..refusal.identity_span.end),
        Some(header_literal.as_str()),
        "the refusal retains the header's identity literal"
    );
}

pub(crate) struct LookupDriverFixture {
    pub(crate) source: String,
    pub(crate) packages: fsl_semantics::model::intake::ModelPackageInput,
    /// The model document `packages` was read from.
    pub(crate) document: Vec<u8>,
}

pub(in crate::spine) fn lookup_driver_fixture(functions: &str) -> LookupDriverFixture {
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .expect("the lookup driver model fixture is JSON");
    document["constructs"]
        .as_array_mut()
        .expect("the model fixture has constructs")
        .push(serde_json::json!({
            "kind": {"module": "acme/orders", "name": "population"},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none",
                "shape": "record",
                "members": {},
                "meaning": "filament.meaning.model.population/v1"
            }
        }));
    document["populations"] = serde_json::json!([{
        "identity": "ix://acme/orders/Fleet",
        "displayName": "Fleet",
        "kind": {"module": "acme/orders", "name": "population"},
        "members": ["ix://acme/orders/Gadget"],
        "extent": "closed",
        "origin": {"generated": {
            "generatorIdentity": "ix://acme/orders/Fleet",
            "generatorVersion": "1.0.0",
            "inputIdentities": ["ix://acme/orders/Fleet"]
        }}
    }]);
    let bytes = serde_json::to_vec(&document).expect("the lookup driver model serializes");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = \"acme/orders\";\n{functions}\n"
    );
    let packages = fsl_model_intake::package_input([bytes.as_slice()]).unwrap();
    LookupDriverFixture {
        source,
        packages,
        document: bytes,
    }
}

pub(in crate::spine) fn lookup_driver_context(
    fixture: &LookupDriverFixture,
) -> (
    fsl_semantics::model::object_environment::ObjectEnvironment,
    filament_exact::PopulationId,
    filament_exact::ObjectReference,
    filament_exact::ObjectReference,
) {
    use filament_semantic_value::object_closure::ObjectClosure;
    use fsl_semantics::model::dispatch::GeneralizationClosure;
    use fsl_semantics::model::population::{
        admit_binding, AdmissionMeter, AdmissionOutcome, PopulationAdmissionLimits,
        PopulationDocument, PopulationMember,
    };

    let cancel = Cancel::new();
    let source_identity = source();
    let parsed = crate::spine::parse(
        &crate::spine::ParseRequest {
            source: &source_identity,
            path: "tc-792-lookup.native",
            bytes: fixture.source.as_bytes(),
        },
        SpineLimits::default().source,
        &cancel,
    )
    .expect("the lookup driver source parses")
    .into_value();
    let models = crate::spine::select(
        &parsed,
        &fixture.packages,
        SpineLimits::default().model,
        &cancel,
    )
    .expect("the lookup driver model selects")
    .into_value();
    let checked = crate::spine::check(
        &parsed,
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &cancel,
        ),
    )
    .expect("the lookup driver source checks")
    .into_value();
    let view = &models.models()[0].view;
    let (type_key, type_identity) = view
        .type_identities()
        .iter()
        .find(|(key, _)| key.node.rsplit('/').next() == Some("Gadget"))
        .map(|(key, identity)| (key.clone(), identity.clone()))
        .expect("Gadget is declared");
    let population_key = view
        .domain_package()
        .records
        .iter()
        .find_map(|record| match record {
            fsl_semantics::model::domain_package::DomainPackageRecord::Population(population)
                if population.key.node.rsplit('/').next() == Some("Fleet") =>
            {
                Some(population.key.clone())
            }
            _ => None,
        })
        .expect("Fleet is declared");
    let document = PopulationDocument {
        model_identity: view.model_selection().identity.clone(),
        members: vec![PopulationMember {
            object: "g1".to_owned(),
            type_identity: type_key.clone(),
            field_values: Vec::new(),
        }],
    };
    let mut meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let AdmissionOutcome::Admitted(binding) = admit_binding(
        view,
        &document,
        &population_key,
        GeneralizationClosure::Closed,
        Some(1),
        &mut meter,
    ) else {
        panic!("the lookup driver population admits");
    };
    let universe = view
        .object_universe_of(&type_key)
        .expect("Gadget has a universe")
        .identity()
        .expect("a universe identity");
    let present = filament_exact::ObjectReference::new(
        universe.clone(),
        type_identity.clone(),
        filament_exact::ObjectId::new("g1").unwrap(),
    );
    let absent = filament_exact::ObjectReference::new(
        universe,
        type_identity,
        filament_exact::ObjectId::new("missing").unwrap(),
    );
    let world = ObjectClosure::new(
        checked.package().graph().scope().types(),
        [
            (
                present.clone(),
                vec![(
                    "code",
                    filament_exact::FieldValue::Present(Value::Integer(Integer::from(7_i64))),
                )],
            ),
            (
                absent.clone(),
                vec![(
                    "code",
                    filament_exact::FieldValue::Present(Value::Integer(Integer::from(8_i64))),
                )],
            ),
        ],
        &[],
    )
    .expect("the lookup driver object closure admits");
    let population_id = binding.population_id();
    let objects = fsl_semantics::model::object_environment::ObjectEnvironment::new(world)
        .with_population(binding)
        .expect("the lookup driver population binds");
    (objects, population_id, present, absent)
}

#[test]
#[trace("TC-792", "FR-100-AC-14", "FR-100-AC-16", "FR-100-AC-17")]
fn tc_792_source_compiled_lookup_driver_preserves_present_and_absent_paths() {
    let fixture = lookup_driver_fixture(
        "function query using v(p: Population<M::Gadget>[1], r: M::Gadget): M::Gadget pure { lookup<M::Gadget>(p, r) absent refused }",
    );
    let (objects, population, present, absent) = lookup_driver_context(&fixture);
    let invoke = |reference| {
        run(crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "tc-792-lookup.native",
                bytes: fixture.source.as_bytes(),
            },
            &fixture.packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Call {
                clocks: Default::default(),
                wire_arguments: Vec::new(),
                canonical_values: false,
                snapshot: None,
                function: "query".to_owned(),
                arguments: vec![
                    CallArgument {
                        parameter: "p".to_owned(),
                        value: Value::Population(population.clone()),
                    },
                    CallArgument {
                        parameter: "r".to_owned(),
                        value: Value::Reference(reference),
                    },
                ],
                accounting: default_accounting(1_000_000),
                supplied: Default::default(),
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
                live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
            },
            &objects,
            &Cancel::new(),
        ))
    };
    let present_outcome = invoke(present.clone()).expect("present lookup runs");
    assert!(matches!(
        present_outcome,
        CallOutcome::Completed(CallValue::Reference(reference)) if reference == present
    ));
    let absent_outcome = invoke(absent).expect("absent lookup returns a refusal outcome");
    assert!(matches!(
        absent_outcome,
        CallOutcome::Refused(CallRefusal::Record { code, .. })
            if code.code() == "invalid_runtime_input" && code.cause() == "absent-key"
    ));
}

#[trace("FSpec-FR-650-AC-4")]
#[test]
fn snapshot_population_admission_keeps_typed_incomplete_distinct_from_empty_and_complete() {
    use fsl_semantics::model::population::{
        AdmissionChargePoint, AdmissionIncomplete, AdmissionLimitKind, PopulationAdmissionLimits,
    };

    const MODEL: &str = include_str!("../../../../examples/config-version/model.semantic-ir.json");
    const PACKAGE: &str = "example/config-version";
    let program_source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {PACKAGE:?};\n\
         function accepted using v(p: Population<Config::ConfigVersion>[2]): Boolean pure {{ true }}\n"
    );
    let packages = fsl_model_intake::package_input([MODEL.as_bytes()])
        .expect("the config-version model admits");
    let population = format!("ix://{PACKAGE}/config_history");
    let snapshot = |members: &[(&str, i64)]| {
        let objects: Vec<_> = members
            .iter()
            .map(|(key, version)| {
                serde_json::json!({
                    "key": key,
                    "type": format!("ix://{PACKAGE}/ConfigVersion"),
                    "fields": {
                        "versionNumber": {"integer": version.to_string()},
                        "parent": {"absent": {}}
                    }
                })
            })
            .collect();
        let bytes = serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "t", "identity": "ix://t/call"},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {"identity": PACKAGE},
            "populations": [{"population": population, "complete": true, "objects": objects}]
        })
        .to_string();
        crate::spine::SuppliedObservation::from_document("snapshot", bytes.into_bytes())
            .expect("the test snapshot parses")
    };
    let invoke = |members: &[(&str, i64)], admission_limits| {
        run(crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "qsl-4096-population-call.native",
                bytes: program_source.as_bytes(),
            },
            &packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Call {
                clocks: Default::default(),
                wire_arguments: vec![WireArgument {
                    parameter: "p".to_owned(),
                    value: serde_json::json!({"population": population}),
                    selected_object: None,
                }],
                canonical_values: false,
                snapshot: Some(CallSnapshot {
                    observation: snapshot(members),
                    limits: fsl_semantics::model::observation::ObservationLimits::default(),
                    admission_limits,
                    relationship_selection: None,
                    relationship_extents: None,
                    relationship_navigation: None,
                }),
                function: "accepted".to_owned(),
                arguments: Vec::new(),
                accounting: default_accounting(1_000_000),
                supplied: Default::default(),
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
                live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
            },
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &Cancel::new(),
        ))
    };

    let refusal = invoke(
        &[("root", 1)],
        PopulationAdmissionLimits::default().with_population_members(0),
    )
    .expect_err("the named required population is incomplete at the caller's limit");
    assert_eq!(refusal.category(), Category::Incomplete);
    assert_eq!(refusal.code().as_str(), "resource_exhausted");
    let projected = crate::outcome::OutcomeDocument::from_run_refusal(
        crate::Operation::Execute,
        refusal.as_ref(),
    );
    let projected: serde_json::Value =
        serde_json::from_slice(&projected.to_bytes().expect("the refusal projects"))
            .expect("the refusal document is JSON");
    assert_eq!(projected["category"], "incomplete");
    assert_eq!(projected["result"]["kind"], "incomplete");
    assert_eq!(projected["result"]["limit"], "admission.population_members");
    assert_eq!(
        projected["diagnostics"][0]["details"],
        serde_json::json!({
            "position": 0,
            "limit_kind": "population_members",
            "limit": 0,
            "setting": "admission.population_members",
            "consumed": 0,
            "next_charge": 1,
            "charge_point": "binding.member"
        })
    );
    let expected = AdmissionIncomplete {
        limit_kind: AdmissionLimitKind::PopulationMembers,
        limit: 0,
        consumed: 0,
        next_charge: 1,
        charge_point: AdmissionChargePoint::BindingMember,
    };
    let RunRefusal::PopulationIncomplete {
        position: 0,
        incomplete,
    } = *refusal
    else {
        panic!("population admission must preserve its typed incomplete result");
    };
    assert_eq!(incomplete, expected);

    let empty = invoke(&[], PopulationAdmissionLimits::default())
        .expect("an empty complete population is admissible");
    assert!(matches!(
        empty,
        CallOutcome::Completed(CallValue::Boolean(true))
    ));

    let complete = invoke(
        &[("root", 1), ("next", 2)],
        PopulationAdmissionLimits::default(),
    )
    .expect("a population within the default caller limit is admissible");
    assert!(matches!(
        complete,
        CallOutcome::Completed(CallValue::Boolean(true))
    ));
}

#[test]
#[trace("TC-792", "FR-100-AC-14", "FR-100-AC-16")]
fn tc_792_source_driver_admits_unused_parameters_before_body_evaluation() {
    let fixture = lookup_driver_fixture(
        "function unused using v(p: Population<M::Gadget>[1], r: M::Gadget): Boolean pure { true }",
    );
    let (objects, population, _, present) = lookup_driver_context(&fixture);
    let foreign_universe = filament_exact::ObjectReference::new(
        crate::spine::fixture_ids::universe(0xa5),
        present.object_type().clone(),
        present.object().clone(),
    );
    let refusal = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "tc-792-lookup.native",
            bytes: fixture.source.as_bytes(),
        },
        &fixture.packages,
        &DependencyInput::default(),
        SpineLimits::default(),
        &Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: "unused".to_owned(),
            arguments: vec![
                CallArgument {
                    parameter: "p".to_owned(),
                    value: Value::Population(population),
                },
                CallArgument {
                    parameter: "r".to_owned(),
                    value: Value::Reference(foreign_universe),
                },
            ],
            accounting: default_accounting(1_000_000),
            supplied: Default::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
        },
        &objects,
        &Cancel::new(),
    ))
    .expect_err("unused reference parameters still undergo admission");
    assert!(matches!(
        *refusal,
        RunRefusal::Admission { position: 1, refusal }
            if matches!(refusal.cause, ModelRefusalCause::ForeignUniverse { .. })
    ));
}

#[test]
#[trace("TC-792", "FR-100-AC-14", "FR-100-AC-16")]
fn tc_792_source_driver_binding_precedence_precedes_value_admission() {
    let fixture = lookup_driver_fixture(
        "function query using v(p: Population<M::Gadget>[1], r: M::Gadget): M::Gadget pure { lookup<M::Gadget>(p, r) absent refused }",
    );
    let (objects, _, _, _) = lookup_driver_context(&fixture);
    let refusal = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "tc-792-lookup.native",
            bytes: fixture.source.as_bytes(),
        },
        &fixture.packages,
        &DependencyInput::default(),
        SpineLimits::default(),
        &Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: "query".to_owned(),
            arguments: vec![CallArgument {
                parameter: "p".to_owned(),
                value: Value::Boolean(true),
            }],
            accounting: default_accounting(1_000_000),
            supplied: Default::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
        },
        &objects,
        &Cancel::new(),
    ))
    .expect_err("unbound r precedes p's wrong value kind");
    assert!(matches!(
        *refusal,
        RunRefusal::UnboundParameter { parameter } if parameter == "r"
    ));
}

#[test]
#[trace("TC-792", "FR-100-AC-14", "FR-100-AC-16")]
fn tc_792_source_driver_cancellation_returns_no_lookup_result() {
    let fixture = lookup_driver_fixture(
        "function query using v(p: Population<M::Gadget>[1], r: M::Gadget): M::Gadget pure { lookup<M::Gadget>(p, r) absent refused }",
    );
    let (objects, population, _, _) = lookup_driver_context(&fixture);
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let refusal = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "tc-792-lookup.native",
            bytes: fixture.source.as_bytes(),
        },
        &fixture.packages,
        &DependencyInput::default(),
        SpineLimits::default(),
        &Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: "query".to_owned(),
            arguments: vec![
                CallArgument {
                    parameter: "p".to_owned(),
                    value: Value::Population(population),
                },
                CallArgument {
                    parameter: "r".to_owned(),
                    value: Value::Boolean(true),
                },
            ],
            accounting: default_accounting(1_000_000),
            supplied: Default::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
        },
        &objects,
        &cancel,
    ))
    .expect_err("a cancelled driver has no lookup result");
    assert!(matches!(*refusal, RunRefusal::Cancelled(_)));
}

fn arg(parameter: &str, value: i64) -> CallArgument {
    CallArgument {
        parameter: parameter.to_owned(),
        value: Value::Integer(Integer::from(value)),
    }
}

/// TC-792 / FR-100-AC-14..19 red contract: the reviewed spine boundary takes
/// shared typed values and the admitted object context, then preserves the
/// existing scalar/accounting/cancel inputs around that call.
#[test]
#[trace("TC-792", "FR-100-AC-16")]
fn tc_792_typed_call_contract_is_not_an_integer_only_facade() {
    let call = Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: "held".to_owned(),
        arguments: vec![CallArgument {
            parameter: "w".to_owned(),
            value: Value::Boolean(true),
        }],
        accounting: default_accounting(1_000_000),
        supplied: Default::default(),
        backend: filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
    };
    let result = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "spine-model.native",
            bytes: crate::spine::spine_model::unit().as_bytes(),
        },
        &fsl_model_intake::package_input([crate::spine::spine_model::DOCUMENT]).unwrap(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &call,
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        &Cancel::new(),
    ));
    assert!(matches!(
        result,
        Err(ref refusal) if matches!(**refusal, RunRefusal::WrongValueKind { position: 0 })
    ));
}

#[test]
fn typed_model_values_bind_without_integer_coercion() {
    let reference = filament_exact::ObjectReference::new(
        crate::spine::fixture_ids::universe(1),
        crate::spine::fixture_ids::effective(2),
        filament_exact::ObjectId::new("g1").unwrap(),
    );
    let population = crate::spine::fixture_ids::population(3);
    let bound = bind_arguments(
        &[
            (
                "reference".to_owned(),
                ValueType::Reference(reference.object_type().clone()),
            ),
            ("population".to_owned(), ValueType::Population(Some(1))),
        ],
        &[
            CallArgument {
                parameter: "population".to_owned(),
                value: Value::Population(population.clone()),
            },
            CallArgument {
                parameter: "reference".to_owned(),
                value: Value::Reference(reference.clone()),
            },
        ],
    )
    .unwrap();
    assert_eq!(bound.len(), 2);
    assert!(matches!(&bound[0], Value::Reference(value) if value == &reference));
    assert!(matches!(&bound[1], Value::Population(value) if value == &population));
}

#[test]
#[trace("TC-792", "FR-100-AC-14", "FR-100-AC-16")]
fn tc_792_driver_returns_the_admitted_reference_identity() {
    let unit = crate::spine::spine_model::unit();
    let bytes = unit.as_bytes();
    let packages = fsl_model_intake::package_input([crate::spine::spine_model::DOCUMENT]).unwrap();
    let cancel = Cancel::new();
    let identity = source();
    let parsed = crate::spine::parse(
        &crate::spine::ParseRequest {
            source: &identity,
            path: "spine-model.native",
            bytes,
        },
        SpineLimits::default().source,
        &cancel,
    )
    .unwrap()
    .into_value();
    let models = crate::spine::select(&parsed, &packages, SpineLimits::default().model, &cancel)
        .unwrap()
        .into_value();
    let checked = crate::spine::check(
        &parsed,
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &cancel,
        ),
    )
    .unwrap()
    .into_value();
    let model = &models.models()[0].view;
    let (type_key, object_type) = model
        .type_identities()
        .iter()
        .find_map(|(key, identity)| {
            key.node
                .rsplit('/')
                .next()
                .is_some_and(|name| name == "Gadget")
                .then_some((key, identity.clone()))
        })
        .expect("Gadget is in the model fixture");
    let reference = filament_exact::ObjectReference::new(
        model
            .object_universe_of(type_key)
            .unwrap()
            .identity()
            .expect("a universe identity"),
        object_type,
        filament_exact::ObjectId::new("g1").unwrap(),
    );
    let world = filament_semantic_value::object_closure::ObjectClosure::new(
        checked.package().graph().scope().types(),
        [(
            reference.clone(),
            vec![(
                "code",
                filament_exact::FieldValue::Present(Value::Integer(Integer::from(7_i64))),
            )],
        )],
        &[],
    )
    .unwrap();
    let objects = fsl_semantics::model::object_environment::ObjectEnvironment::new(world);
    let outcome = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "spine-model.native",
            bytes: bytes,
        },
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
        &call(
            "keep",
            vec![CallArgument {
                parameter: "g".to_owned(),
                value: Value::Reference(reference.clone()),
            }],
        ),
        &objects,
        &Cancel::new(),
    ))
    .unwrap();
    assert!(matches!(
        outcome,
        CallOutcome::Completed(CallValue::Reference(value)) if value == reference
    ));
}

fn synthetic_model(
    placeholder: &str,
) -> (
    fsl_semantics::model::normalize::EffectiveView,
    DeclarationKey,
    DeclarationKey,
) {
    use filament_checked::model::domain_package::DomainPackageRef;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::domain_package::{
        DomainPackage, DomainPackageRecord, Extent, ObjectTypeRecord, PopulationRecord,
    };
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};

    let object = DeclarationKey::fixture(format!("{placeholder}/A"));
    let population = DeclarationKey::fixture(format!("{placeholder}/P"));
    let domain = DomainPackage::new(
        // Selection is by identity alone, so two synthetic models are foreign
        // to each other only under distinct identities.
        DomainPackageRef {
            identity: format!("test/{placeholder}"),
        },
        vec![
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: object.clone(),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::Population(PopulationRecord {
                key: population.clone(),
                member_types: vec![object.clone()],
                extent: Extent::Closed,
                symmetric: false,
            }),
        ],
    );
    let NormalizeOutcome::Completed(view) = normalize(&domain, ModelNormalizationLimits::UNLIMITED)
    else {
        panic!("synthetic model normalizes");
    };
    (view, object, population)
}

fn synthetic_reference_hierarchy(
    placeholder: &str,
) -> (
    fsl_semantics::model::normalize::EffectiveView,
    DeclarationKey,
    DeclarationKey,
    DeclarationKey,
    DeclarationKey,
) {
    use filament_checked::model::domain_package::DomainPackageRef;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::domain_package::{
        DomainPackage, DomainPackageRecord, ObjectTypeRecord,
    };
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};

    let root = DeclarationKey::fixture(format!("{placeholder}/Root"));
    let target = DeclarationKey::fixture(format!("{placeholder}/T"));
    let subtype = DeclarationKey::fixture(format!("{placeholder}/S"));
    let unrelated = DeclarationKey::fixture(format!("{placeholder}/U"));
    let domain = DomainPackage::new(
        // Selection is by identity alone, so two synthetic models are foreign
        // to each other only under distinct identities.
        DomainPackageRef {
            identity: format!("test/{placeholder}"),
        },
        vec![
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: root.clone(),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: target.clone(),
                interface_features: None,
                abstract_type: false,
                supertypes: vec![root.clone()],
            }),
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: subtype.clone(),
                interface_features: None,
                abstract_type: false,
                supertypes: vec![target.clone()],
            }),
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: unrelated.clone(),
                interface_features: None,
                abstract_type: false,
                supertypes: vec![root.clone()],
            }),
        ],
    );
    let NormalizeOutcome::Completed(view) = normalize(&domain, ModelNormalizationLimits::UNLIMITED)
    else {
        panic!("synthetic reference hierarchy normalizes");
    };
    (view, target, subtype, unrelated, root)
}

#[test]
#[trace("TC-792", "FR-100-AC-16")]
fn tc_792_population_and_foreign_model_admission_keep_typed_causes() {
    use filament_semantic_value::declaration::TypeEnvironment;
    use fsl_semantics::model::dispatch::GeneralizationClosure;
    use fsl_semantics::model::intake::SelectedModel;
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use fsl_semantics::model::population::{
        admit_binding, AdmissionMeter, AdmissionOutcome, PopulationAdmissionLimits,
        PopulationDocument, PopulationMember,
    };

    let types = TypeEnvironment::new([], []).unwrap();
    let unknown = Value::Population(crate::spine::fixture_ids::population(9));
    let unregistered = admit_model_arguments(
        &[],
        &types,
        &[("population".to_owned(), ValueType::Population(Some(1)))],
        &[unknown],
        &ObjectEnvironment::default(),
    );
    assert!(matches!(
        unregistered,
        Err(ref refusal) if matches!(**refusal, RunRefusal::WrongValueKind { position: 0 })
    ));

    let (selected_view, _, _) = synthetic_model("selected");
    let (foreign_view, foreign_type, foreign_population) = synthetic_model("foreign");
    let document = PopulationDocument {
        model_identity: foreign_view.model_selection().identity.clone(),
        members: vec![PopulationMember {
            object: "a1".to_owned(),
            type_identity: foreign_type,
            field_values: Vec::new(),
        }],
    };
    let mut meter = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let AdmissionOutcome::Admitted(binding) = admit_binding(
        &foreign_view,
        &document,
        &foreign_population,
        GeneralizationClosure::Closed,
        Some(1),
        &mut meter,
    ) else {
        panic!("foreign population admits");
    };
    let population = Value::Population(binding.population_id());
    let objects = ObjectEnvironment::default()
        .with_population(binding)
        .unwrap();
    let maximum_mismatch = admit_model_arguments(
        &[],
        &types,
        &[("population".to_owned(), ValueType::Population(Some(2)))],
        std::slice::from_ref(&population),
        &objects,
    )
    .expect_err("a declared maximum mismatch refuses before evaluation");
    assert!(matches!(
        *maximum_mismatch,
        RunRefusal::WrongValueKind { position: 0 }
    ));
    let selected = SelectedModel {
        alias: "M".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
        view: selected_view,
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    };
    let refusal = admit_model_arguments(
        &[selected],
        &types,
        &[("population".to_owned(), ValueType::Population(Some(1)))],
        &[population],
        &objects,
    )
    .expect_err("a population from another selected model refuses");
    assert!(matches!(
        *refusal,
        RunRefusal::Admission { position: 0, refusal }
            if matches!(refusal.cause, ModelRefusalCause::ForeignModelSelection { .. })
    ));
}

#[test]
#[trace("TC-792", "FR-100-AC-16")]
fn tc_792_reference_foreign_model_precedes_universe_and_type_checks() {
    use filament_semantic_value::declaration::TypeEnvironment;
    use fsl_semantics::model::intake::SelectedModel;

    let (selected_view, selected_type, _) = synthetic_model("selected-reference");
    let (foreign_view, foreign_type, _) = synthetic_model("foreign-reference");
    let selected_model = SelectedModel {
        alias: "M".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
        view: selected_view.clone(),
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    };
    let foreign_model = SelectedModel {
        alias: "M2".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
        view: foreign_view.clone(),
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    };
    let declared = selected_view.type_identities()[&selected_type].clone();
    let supplied = foreign_view.type_identities()[&foreign_type].clone();
    let reference = Value::Reference(filament_exact::ObjectReference::new(
        foreign_view
            .object_universe_of(&foreign_type)
            .unwrap()
            .identity()
            .expect("a universe identity"),
        supplied,
        filament_exact::ObjectId::new("f1").unwrap(),
    ));
    let types = TypeEnvironment::new([], []).unwrap();
    let refusal = admit_model_arguments(
        &[selected_model, foreign_model],
        &types,
        &[("reference".to_owned(), ValueType::Reference(declared))],
        &[reference],
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
    )
    .expect_err("a reference from another selected model refuses");
    assert!(matches!(
        *refusal,
        RunRefusal::Admission { position: 0, refusal }
            if matches!(refusal.cause, ModelRefusalCause::ForeignModelSelection { .. })
    ));
}

#[test]
#[trace("TC-792", "FR-100-AC-16")]
fn tc_792_foreign_type_maximum_and_dangling_controls_keep_admission_causes() {
    use filament_semantic_value::declaration::{ObjectTypeDeclaration, TypeEnvironment};
    use fsl_semantics::model::intake::SelectedModel;

    let (selected_view, selected_type, _) = synthetic_model("selected-controls");
    let (foreign_view, foreign_type, _) = synthetic_model("foreign-controls");
    let models = vec![
        SelectedModel {
            alias: "M".to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
            view: selected_view.clone(),
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
        },
        SelectedModel {
            alias: "M2".to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
            view: foreign_view.clone(),
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
        },
    ];
    let foreign_reference = Value::Reference(filament_exact::ObjectReference::new(
        foreign_view
            .object_universe_of(&foreign_type)
            .unwrap()
            .identity()
            .expect("a universe identity"),
        foreign_view.type_identities()[&foreign_type].clone(),
        filament_exact::ObjectId::new("foreign").unwrap(),
    ));
    let unknown_type = crate::spine::fixture_ids::effective(7);
    let foreign_type_refusal = admit_model_arguments(
        &models,
        &TypeEnvironment::new([], []).unwrap(),
        &[("reference".to_owned(), ValueType::Reference(unknown_type))],
        &[foreign_reference],
        &ObjectEnvironment::default(),
    )
    .expect_err("an uncovered supplied type retains foreign-type admission");
    assert!(matches!(
        *foreign_type_refusal,
        RunRefusal::Admission { position: 0, refusal }
            if matches!(refusal.cause, ModelRefusalCause::ForeignType { .. })
    ));

    let selected_identity = selected_view.type_identities()[&selected_type].clone();
    let selected_reference = Value::Reference(filament_exact::ObjectReference::new(
        selected_view
            .object_universe_of(&selected_type)
            .unwrap()
            .identity()
            .expect("a universe identity"),
        selected_identity.clone(),
        filament_exact::ObjectId::new("dangling").unwrap(),
    ));
    let types = TypeEnvironment::new(
        [],
        [ObjectTypeDeclaration::new(
            selected_identity.clone(),
            "A",
            Vec::new(),
        )],
    )
    .unwrap();
    let dangling = admit_model_arguments(
        &models[..1],
        &types,
        &[(
            "reference".to_owned(),
            ValueType::Reference(selected_identity),
        )],
        &[selected_reference],
        &ObjectEnvironment::default(),
    )
    .expect_err("an admitted type with no object retains dangling-reference admission");
    assert!(matches!(
        *dangling,
        RunRefusal::DanglingReference { position: 0 }
    ));

    let malformed = filament_exact::ObjectId::new("");
    assert!(
        malformed.is_err(),
        "raw malformed object identity is refused"
    );
}

#[test]
#[trace("TC-792", "FR-100-AC-14", "FR-100-AC-16")]
fn tc_792_reference_exact_subtype_and_unrelated_vectors_use_model_conformance() {
    use filament_semantic_value::declaration::{ObjectTypeDeclaration, TypeEnvironment};
    use filament_semantic_value::object_closure::ObjectClosure;
    use fsl_semantics::model::intake::SelectedModel;
    use fsl_semantics::model::object_environment::ObjectEnvironment;

    let (view, target, subtype, unrelated, root) = synthetic_reference_hierarchy("tc-792-vectors");
    let target_id = view.type_identities()[&target].clone();
    let subtype_id = view.type_identities()[&subtype].clone();
    let unrelated_id = view.type_identities()[&unrelated].clone();
    let root_id = view.type_identities()[&root].clone();
    let types = TypeEnvironment::new(
        [],
        [
            ObjectTypeDeclaration::new(root_id.clone(), "Root", Vec::new()),
            ObjectTypeDeclaration::new(target_id.clone(), "T", Vec::new())
                .with_supertypes(vec![root_id.clone()]),
            ObjectTypeDeclaration::new(subtype_id.clone(), "S", Vec::new())
                .with_supertypes(vec![target_id.clone()]),
            ObjectTypeDeclaration::new(unrelated_id.clone(), "U", Vec::new())
                .with_supertypes(vec![root_id]),
        ],
    )
    .unwrap();
    let universe = view
        .object_universe_of(&target)
        .unwrap()
        .identity()
        .expect("a universe identity");
    let target_ref = filament_exact::ObjectReference::new(
        universe.clone(),
        target_id.clone(),
        filament_exact::ObjectId::new("t").unwrap(),
    );
    let subtype_ref = filament_exact::ObjectReference::new(
        universe.clone(),
        subtype_id,
        filament_exact::ObjectId::new("s").unwrap(),
    );
    let unrelated_ref = filament_exact::ObjectReference::new(
        universe,
        unrelated_id,
        filament_exact::ObjectId::new("u").unwrap(),
    );
    let world = ObjectEnvironment::new(
        ObjectClosure::new(
            &types,
            [
                (target_ref.clone(), Vec::new()),
                (subtype_ref.clone(), Vec::new()),
                (unrelated_ref.clone(), Vec::new()),
            ],
            &[],
        )
        .unwrap(),
    );
    let model = SelectedModel {
        alias: "M".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
        view,
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    };
    let parameter = [("key".to_owned(), ValueType::Reference(target_id))];
    for reference in [target_ref, subtype_ref] {
        admit_model_arguments(
            std::slice::from_ref(&model),
            &types,
            &parameter,
            &[Value::Reference(reference)],
            &world,
        )
        .expect("exact and proper subtype references admit");
    }
    let unrelated = admit_model_arguments(
        std::slice::from_ref(&model),
        &types,
        &parameter,
        &[Value::Reference(unrelated_ref)],
        &world,
    )
    .expect_err("an in-model unrelated type refuses");
    assert!(matches!(
        *unrelated,
        RunRefusal::WrongValueKind { position: 0 }
    ));
}

#[test]
#[trace("TC-792", "FR-100-AC-14", "FR-100-AC-16", "FR-100-AC-17")]
fn tc_792_lookup_present_absent_malformed_and_accounting_vectors_preserve_owners() {
    use filament_exact::{LimitKind, Meter};
    use filament_semantic_value::absence::AbsenceMode;
    use fsl_semantics::model::dispatch::GeneralizationClosure;
    use fsl_semantics::model::population::{
        admit_binding, lookup, AdmissionMeter, AdmissionOutcome, LookupKey, LookupOutcome,
        PopulationAdmissionLimits, PopulationDocument, PopulationMember,
    };

    let (view, object_type, population_key) = synthetic_model("tc-792-lookup");
    let document = PopulationDocument {
        model_identity: view.model_selection().identity.clone(),
        members: vec![PopulationMember {
            object: "present".to_owned(),
            type_identity: object_type.clone(),
            field_values: Vec::new(),
        }],
    };
    let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED);
    let AdmissionOutcome::Admitted(binding) = admit_binding(
        &view,
        &document,
        &population_key,
        GeneralizationClosure::Closed,
        Some(1),
        &mut admission,
    ) else {
        panic!("the lookup population admits");
    };
    let universe = binding.universe().clone();
    let type_identity = view.type_identities()[&object_type].clone();
    let key = |object: &[u8]| LookupKey {
        static_type: object_type.clone(),
        universe: universe.clone(),
        type_identity: type_identity.clone(),
        object: object.to_vec(),
    };
    let mut present_meter = Meter::new(default_accounting(1_000_000));
    let present = lookup(
        &binding,
        &object_type,
        &key(b"present"),
        AbsenceMode::Refused,
        &mut present_meter,
    );
    assert!(matches!(
        present,
        LookupOutcome::Completed(Some(reference))
            if reference.key().object == "present"
    ));
    assert!(present_meter.consumed(LimitKind::WorkUnits) > 0);

    let mut absent_meter = Meter::new(default_accounting(1_000_000));
    let absent = lookup(
        &binding,
        &object_type,
        &key(b"absent"),
        AbsenceMode::Refused,
        &mut absent_meter,
    );
    assert!(matches!(
        absent,
        LookupOutcome::Refused(refusal)
            if matches!(refusal.cause, ModelRefusalCause::AbsentKey { .. })
    ));

    let malformed = lookup(
        &binding,
        &object_type,
        &key(&[0xff, 0xfe]),
        AbsenceMode::Refused,
        &mut Meter::new(default_accounting(1_000_000)),
    );
    assert!(matches!(
        malformed,
        LookupOutcome::Refused(refusal)
            if matches!(refusal.cause, ModelRefusalCause::AbsentKey { ref key, .. } if key == &vec![0xff, 0xfe])
    ));

    let exhausted = lookup(
        &binding,
        &object_type,
        &key(b"present"),
        AbsenceMode::Refused,
        &mut Meter::new(default_accounting(0)),
    );
    assert!(matches!(exhausted, LookupOutcome::Incomplete(_)));
}

/// FR-100-AC-1/AC-7 (TC-450 step 1, TC-452 step 1): `seven()` completes
/// integer `7`.
#[trace("TC-452", "FR-100-AC-7")]
#[test]
fn tc_452_seven_completes_and_agrees_with_compile() {
    let outcome = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "spine-run.native",
            bytes: FIXTURE.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &call("seven", Vec::new()),
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        &Cancel::new(),
    ))
    .unwrap();
    match outcome {
        CallOutcome::Completed(CallValue::Integer(value)) => {
            assert_eq!(value.to_string(), "7");
        }
        other => panic!("expected a completed integer, got {other:?}"),
    }
}

/// FR-100-AC-3 (TC-450 step 6): a `1-draft` request supplying both
/// `libraries` and `models` runs, exit 0. `spine-run.native`'s `id` function
/// takes no library or model, so this exercises the two inputs being wired
/// through unused rather than the compiled program actually depending on
/// them; TC-450 step 6 at the CLI layer exercises the request shape this
/// unit test exercises the plumbing for.
#[trace("TC-450", "FR-100-AC-3")]
#[test]
fn tc_450_step_6_libraries_and_models_both_present_runs() {
    let outcome = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "spine-run.native",
            bytes: FIXTURE.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &call("seven", Vec::new()),
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        &Cancel::new(),
    ))
    .unwrap();
    assert!(matches!(outcome, CallOutcome::Completed(_)));
}

/// FR-100-AC-4/AC-7 (TC-451 step 1): `lt` binds `b` before `a` by name,
/// `flag`/`id` complete their declared kind.
#[trace("TC-451", "FR-100-AC-4")]
#[trace("TC-452", "FR-100-AC-7")]
#[test]
fn tc_451_step_1_arguments_bind_by_declared_name() {
    let lt = run_fixture(FIXTURE, &call("lt", vec![arg("b", 3), arg("a", 5)])).unwrap();
    assert!(matches!(
        lt,
        CallOutcome::Completed(CallValue::Boolean(false))
    ));
    let flag = run_fixture(FIXTURE, &call("flag", vec![arg("b", 1)])).unwrap();
    assert!(matches!(
        flag,
        CallOutcome::Completed(CallValue::Boolean(true))
    ));
    let id = run_fixture(FIXTURE, &call("id", vec![arg("x", 4)])).unwrap();
    match id {
        CallOutcome::Completed(CallValue::Integer(value)) => assert_eq!(value.to_string(), "4"),
        other => panic!("expected a completed integer, got {other:?}"),
    }
}

/// FR-100-AC-4 (TC-451 step 2): a value outside the parameter's kind or
/// declared domain refuses `WrongValueKind` at position 0, whether found
/// before the call (`flag`, `px`) or at S6a admission (`id`). `corner`
/// (declared result `Point`, a record) also refuses before the call at all,
/// so it never reaches this admission path -- a distinct oracle from a
/// bad-argument refusal (FR-100-AC-5, `tc_451_step_5`).
#[trace("TC-451", "FR-100-AC-4")]
#[test]
fn tc_451_step_2_wrong_value_kind_names_position() {
    for (function, argument) in [
        ("flag", arg("b", 2)),
        ("id", arg("x", 12)),
        ("px", arg("p", 1)),
    ] {
        let refusal = run_fixture(FIXTURE, &call(function, vec![argument])).unwrap_err();
        assert_eq!(refusal.stage(), Some("call"));
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
        assert!(
            matches!(*refusal, RunRefusal::WrongValueKind { position: 0 }),
            "{refusal:?}"
        );
    }
}

/// FR-100-AC-4 (TC-451 step 3): an argument naming no parameter, a
/// parameter bound twice, and a parameter left unbound each refuse
/// `invalid_runtime_input` at stage `call`, naming the parameter.
#[trace("TC-451", "FR-100-AC-4")]
#[test]
fn tc_451_step_3_argument_binding_names_the_parameter() {
    let unknown = run_fixture(FIXTURE, &call("id", vec![arg("y", 4)])).unwrap_err();
    assert!(matches!(*unknown, RunRefusal::UnknownParameter { ref parameter } if parameter == "y"));
    let duplicate = run_fixture(FIXTURE, &call("id", vec![arg("x", 1), arg("x", 2)])).unwrap_err();
    assert!(
        matches!(*duplicate, RunRefusal::DuplicateArgument { ref parameter } if parameter == "x")
    );
    let unbound = run_fixture(FIXTURE, &call("id", Vec::new())).unwrap_err();
    assert!(matches!(*unbound, RunRefusal::UnboundParameter { ref parameter } if parameter == "x"));
    for refusal in [unknown, duplicate, unbound] {
        assert_eq!(refusal.stage(), Some("call"));
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    }
}

/// FND-010: binding every parameter is checked before any value is
/// converted. `lt(a, b)` with `a` bound to a wrong-kind literal but `b`
/// altogether unbound refuses `UnboundParameter { parameter: "b" }`, not
/// `WrongValueKind` for `a` -- deleting the "bind everything first" split in
/// `bind_arguments` (converting eagerly per argument, as the arguments
/// arrive) turns this red, since it would instead report `a`'s wrong kind
/// first.
#[trace("FR-100-AC-4", "TC-451")]
#[test]
fn fnd_010_unbound_parameter_is_reported_before_an_earlier_wrong_kind() {
    let refusal =
        run_fixture(FIXTURE, &call("lt", vec![arg("a", 9223372036854775807)])).unwrap_err();
    assert!(
        matches!(*refusal, RunRefusal::UnboundParameter { ref parameter } if parameter == "b"),
        "{refusal:?}"
    );
}

/// FR-100-AC-5 (TC-451 step 5): each malformed or unresolved `function`
/// string refuses `missing_declaration` at stage `call`, and a record
/// result refuses `unsupported_construct`, before any call.
#[trace("TC-451", "FR-100-AC-5")]
#[test]
fn tc_451_step_5_function_shape_and_lookup() {
    for name in ["nope", "module.seven", "", "seven.", "7x"] {
        let refusal = run_fixture(FIXTURE, &call(name, Vec::new())).unwrap_err();
        assert_eq!(refusal.stage(), Some("call"));
        assert_eq!(refusal.code(), Code::MissingDeclaration);
        assert!(
            matches!(*refusal, RunRefusal::MissingDeclaration { ref function } if function == name),
            "{refusal:?}"
        );
    }
    // FR-650: `corner`'s record result has a run value form, so only its
    // integer argument is refused, as a value of another kind.
    let corner = run_fixture(FIXTURE, &call("corner", vec![arg("p", 0)])).unwrap_err();
    assert_eq!(corner.stage(), Some("call"));
    assert_eq!(corner.code(), Code::InvalidRuntimeInput);
    assert!(matches!(
        *corner,
        RunRefusal::WrongValueKind { position: 0 }
    ));
}

/// FR-100-AC-5 (TC-451 step 6): a syntax error refuses at stage `source`
/// (`invalid_syntax`), and integer `/` with no `Rational` expected type
/// refuses at stage `check` (`ill_typed`).
#[trace("TC-451", "FR-100-AC-5")]
#[test]
fn tc_451_step_6_compile_refusals_carry_their_own_stage() {
    const SYNTAX_ERROR: &str = "language \"ix:native\" edition \"1-draft\";\nfunction (";
    let refusal = run_fixture(SYNTAX_ERROR, &call("f", Vec::new())).unwrap_err();
    assert_eq!(refusal.stage(), Some("source"));
    assert_eq!(refusal.code(), Code::InvalidSyntax);

    const ILL_TYPED: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        type Digit = Int[0, 9];\n\
        function inv using v(x: Digit): Boolean pure { 1 / x > 0 }\n";
    let refusal = run_fixture(ILL_TYPED, &call("inv", vec![arg("x", 1)])).unwrap_err();
    assert_eq!(refusal.stage(), Some("check"));
    assert_eq!(refusal.code(), Code::IllTyped);
}

/// FR-100-AC-6 (TC-451 step 7): `work_units` 0 exhausts before the
/// charge, reported `incomplete` at `work_units`.
#[trace("TC-451", "FR-100-AC-6")]
#[test]
fn tc_451_step_7_zero_work_units_is_incomplete() {
    let outcome = run_fixture(FIXTURE, &call("seven", vec![])).unwrap();
    assert!(matches!(outcome, CallOutcome::Completed(_)));
    let starved = Call {
        accounting: default_accounting(0),
        ..call("seven", Vec::new())
    };
    let outcome = run_fixture(FIXTURE, &starved).unwrap();
    let CallOutcome::Incomplete(incomplete) = outcome else {
        panic!("expected an incomplete outcome, got {outcome:?}");
    };
    assert_eq!(incomplete.limits_field(), "work_units");
}

fn run_limited(limits: SpineLimits, call: &Call) -> Result<CallOutcome, Box<RunRefusal>> {
    run(crate::RunRequest::new(
        crate::CompileUnit {
            source: source(),
            package_name: "fixture".to_owned(),
            path: "spine-run.native",
            bytes: FIXTURE.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        limits,
        call,
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        &Cancel::new(),
    ))
}

fn run_fixture_call(call: &Call) -> CallOutcome {
    run_fixture(FIXTURE, call).expect("the fixture compiles")
}

/// FR-277-AC-3 (TC-758 step 6): `execute` with `work_units` one below what
/// the call needs returns `Incomplete` carrying the limit kind, the
/// configured value, the counter at the failed charge and the field name.
#[trace("TC-758", "FR-277-AC-3")]
#[test]
fn an_execute_accounting_limit_carries_its_kind_bound_counter_and_field() {
    let with_work = |work_units: u64| Call {
        accounting: default_accounting(work_units),
        ..call("seven", Vec::new())
    };
    let needed = (0..=1_000)
        .find(|work| {
            matches!(
                run_fixture_call(&with_work(*work)),
                CallOutcome::Completed(_)
            )
        })
        .expect("the call completes under a small work bound");
    assert!(needed > 0, "the call charges work");
    let CallOutcome::Incomplete(incomplete) = run_fixture_call(&with_work(needed - 1)) else {
        panic!("one work unit short must be incomplete");
    };
    assert_eq!(
        incomplete.record.limit_kind,
        filament_exact::LimitKind::WorkUnits
    );
    assert_eq!(incomplete.record.limit, needed - 1);
    assert_eq!(incomplete.limits_field(), "work_units");
    assert!(incomplete.record.consumed <= incomplete.record.limit);
    assert!(
        incomplete.counter() > Integer::from(incomplete.record.limit),
        "the counter at the failed charge is past the bound"
    );
    assert_eq!(
        incomplete.counter(),
        Integer::from(incomplete.record.consumed).add(&incomplete.record.next_charge)
    );
}

/// FR-285-AC-5 (TC-769 step 5): a stage limit reached by `run`'s compile
/// refuses `stage_limit_exceeded` in category incomplete, exit 22, naming
/// the limits field and configured bound: the source bytes at 1 and a
/// checking node limit.
#[trace("TC-769", "FR-285-AC-5")]
#[test]
fn a_stage_limit_refusal_of_run_is_incomplete_and_exits_22() {
    use crate::spine::CheckingLimits;
    use filament_semantic_value::catalog::Category;
    use fsl_foundation::diagnostic::LimitKind;
    use fsl_foundation::Setting;
    let mut source_limit = SpineLimits::default();
    source_limit.source.source_bytes = 1;
    let checking_limit = SpineLimits {
        checking: CheckingLimits::new(1),
        ..SpineLimits::default()
    };
    for (limits, field, kind) in [
        (source_limit, Setting::S1InputBytes, LimitKind::InputBytes),
        (checking_limit, Setting::S3Nodes, LimitKind::NodeCount),
    ] {
        let refusal = run_limited(limits, &call("seven", Vec::new()))
            .expect_err("a reached stage limit refuses");
        assert_eq!(refusal.code().as_str(), "stage_limit_exceeded");
        assert_eq!(refusal.category(), Category::Incomplete, "{field:?}");
        assert_eq!(refusal.category().exit_code(), 22, "{field:?}");
        let RunRefusal::Compile(compile) = *refusal else {
            panic!("expected a compile refusal for {field:?}");
        };
        let CompileRefusal::Limit(limit) = *compile else {
            panic!("expected a limit refusal for {field:?}");
        };
        assert_eq!(limit.setting(), field);
        assert_eq!(limit.kind(), kind);
        assert_eq!(limit.configured_bound(), 1);
    }
}

#[derive(Debug)]
struct StubUndefined(UndefinedReason);

impl UndefinedCoded for StubUndefined {
    fn undefined_record(&self) -> UndefinedRecord {
        UndefinedRecord {
            reason: self.0,
            fields: BTreeMap::new(),
        }
    }
}

/// A `fsl_semantics::model::refusal::ModelRefusalCause` as a family
/// `CatalogCoded`, exactly the shape `fsl-eval`'s own `ModelQueryRefusal`
/// wraps it in (that type is crate-private to `fsl-eval`, so this test
/// builds its own thin wrapper rather than reaching into it).
#[derive(Debug)]
struct ModelCause(ModelRefusalCause);

impl CatalogCoded for ModelCause {
    fn catalog_code(&self) -> CatalogCode {
        self.0.catalog_code()
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        self.0.catalog_fields()
    }
}

/// TC-452's fixture unit `F`: three LF-terminated lines with a
/// `function f` whose body's literal `5` (path `[1]`) is at byte 132 to
/// 133, line 3 column 54 to 55.
const FIXTURE_F: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(x: Int[0, 9]): Integer pure { x + 5 }\n";

fn fixture_f_location() -> Location {
    Location::at(
        Origin::Body {
            function: "f".to_owned(),
            index: 0,
        },
        &[1],
    )
}

fn evaluation(outcome: FamilyOutcome<Value>) -> filament_eval::Evaluation {
    filament_eval::Evaluation {
        outcome,
        location: Some(fixture_f_location()),
        losses: Vec::new(),
        frame_depth: 0,
        peak_live_occurrences: 0,
    }
}

#[derive(Debug)]
struct ProjectedIncomplete;

impl IncompleteCoded for ProjectedIncomplete {
    fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        filament_semantic_value::catalog::CatalogCode::new(
            "incomplete_population",
            "missing-required-artifact",
        )
    }

    fn project_incomplete_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        output.text("member", "sender")?;
        Ok(Some(()))
    }
}

/// FSpec FR-461: replay outcome conversion preserves funded semantic fields.
#[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
#[test]
fn convert_outcome_preserves_funded_incomplete_fields() {
    let compiled = compose(
        source(),
        "tc-452-f.native",
        FIXTURE_F.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap();
    let outcome = convert_outcome(
        evaluation(FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(
            Box::new(ProjectedIncomplete),
        ))),
        compiled.package.graph(),
        &[],
    )
    .expect("funded projection maps to a semantic family incomplete");
    let CallOutcome::FamilyIncomplete(mut snapshot) = outcome else {
        panic!("expected semantic family incomplete, got {outcome:?}");
    };
    assert!(matches!(
        snapshot.fields,
        fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
    ));
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    snapshot
        .project_fields(&mut |request| owner.admit_value_funding(request))
        .expect("the retained source projects through the supplied output owner");
    let fields = snapshot.projected_fields().unwrap().unwrap();
    assert_eq!(fields.iter().collect::<Vec<_>>(), [("member", "sender")]);
    assert!(owner.output_bytes() > 0);
}

/// FSpec FR-461: retained source projection preserves the output owner's typed denial.
#[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
#[test]
fn convert_outcome_returns_typed_projection_exhaustion() {
    let compiled = compose(
        source(),
        "tc-452-f.native",
        FIXTURE_F.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap();
    let outcome = convert_outcome(
        evaluation(FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(
            Box::new(ProjectedIncomplete),
        ))),
        compiled.package.graph(),
        &[],
    )
    .expect("projection exhaustion stays an incomplete result");
    let CallOutcome::FamilyIncomplete(mut snapshot) = outcome else {
        panic!("conversion retains the original family source");
    };
    assert!(matches!(
        snapshot.fields,
        fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
    ));
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 0,
        },
    );
    let mut original_denial = None;
    let projection = snapshot.project_fields(&mut |request| {
        owner.admit_value_funding(request).inspect_err(|failure| {
            original_denial = Some(*failure);
        })
    });
    let original_denial = original_denial.expect("the actual request owner denied projection");
    assert_eq!(
        projection,
        Err(
            fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Funding(
                filament_exact::ValueFundingError::Policy(original_denial)
            )
        )
    );
    let fsl_foundation::budget::OutputAdmissionFailure::OutputBytes {
        limit,
        consumed,
        requested,
    } = original_denial
    else {
        panic!("the output byte limit is the denied resource");
    };
    assert_eq!(limit, 0);
    assert_eq!(consumed, 0);
    assert!(requested > 0);
    assert_eq!(owner.output_bytes(), 0);
    assert!(matches!(
        snapshot.fields,
        fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
    ));
}

/// FR-100-AC-9 (TC-452 step 4): the outcome mapping converts every S6a
/// outcome category the mapping table names, over the literal fixture unit
/// `F`.
#[trace("TC-452", "FR-100-AC-9")]
#[test]
fn tc_452_step_4_outcome_mapping_covers_every_category() {
    let compiled = compose(
        source(),
        "tc-452-f.native",
        FIXTURE_F.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap();
    let graph = compiled.package.graph();
    let sources = vec![Source::read(
        source(),
        "tc-452-f.native",
        FIXTURE_F.as_bytes(),
        fsl_foundation::source::MAX_SOURCE_BYTES,
    )
    .unwrap()];

    let convert =
        |outcome: FamilyOutcome<Value>| convert_outcome(evaluation(outcome), graph, &sources);

    // Completed: each value kind.
    for (value, expected) in [
        (Value::Boolean(true), "true"),
        (Value::Boolean(false), "false"),
    ] {
        match convert(FamilyOutcome::Evaluated(Outcome::Completed(value))).unwrap() {
            CallOutcome::Completed(CallValue::Boolean(rendered)) => {
                assert_eq!(rendered.to_string(), expected);
            }
            other => panic!("{other:?}"),
        }
    }
    for (value, expected) in [(0i64, "0"), (-17, "-17")] {
        match convert(FamilyOutcome::Evaluated(Outcome::Completed(
            Value::Integer(Integer::from(value)),
        )))
        .unwrap()
        {
            CallOutcome::Completed(CallValue::Integer(rendered)) => {
                assert_eq!(rendered.to_string(), expected);
            }
            other => panic!("{other:?}"),
        }
    }
    let big = Integer::from(1i64).shifted_left(70);
    match convert(FamilyOutcome::Evaluated(Outcome::Completed(
        Value::Integer(big),
    )))
    .unwrap()
    {
        CallOutcome::Completed(CallValue::Integer(rendered)) => {
            assert_eq!(rendered.to_string(), "1180591620717411303424");
        }
        other => panic!("{other:?}"),
    }
    let reference = filament_exact::ObjectReference::new(
        crate::spine::fixture_ids::universe(4),
        crate::spine::fixture_ids::effective(5),
        filament_exact::ObjectId::new("g1").unwrap(),
    );
    match convert(FamilyOutcome::Evaluated(Outcome::Completed(
        Value::Reference(reference.clone()),
    )))
    .unwrap()
    {
        CallOutcome::Completed(CallValue::Reference(rendered)) => assert_eq!(rendered, reference),
        other => panic!("{other:?}"),
    }

    let location = fixture_f_location();
    let assert_location = |actual: &Option<Location>| {
        assert_eq!(actual.as_ref(), Some(&location));
    };

    // CardinalityOutOfBound: a record, with fields and locus.
    for (violation, count, cause) in [
        (BoundViolation::AboveMaximum, 4u64, "above-maximum"),
        (BoundViolation::BelowMinimum, 0u64, "below-minimum"),
    ] {
        let refusal = Refusal::CardinalityOutOfBound {
            violation,
            kind: CollectionKind::Set,
            bound: CardinalityBound::new(1, 3).unwrap(),
            count,
        };
        match convert(FamilyOutcome::Evaluated(Outcome::Refused(refusal))).unwrap() {
            CallOutcome::Refused(CallRefusal::Record {
                code,
                fields,
                locus,
                location: got_location,
            }) => {
                assert_eq!(code, CatalogCode::new("cardinality_out_of_bound", cause));
                assert_eq!(
                    fields,
                    BTreeMap::from([
                        ("collection", "set".to_owned()),
                        ("bound", "[1, 3]".to_owned()),
                        ("count", count.to_string()),
                    ])
                );
                let locus = locus.expect("a record locus");
                assert_eq!(locus.span.start.byte, 135);
                assert_eq!(locus.span.start.line, 3);
                assert_eq!(locus.span.start.column, 54);
                assert_eq!(locus.span.end.byte, 136);
                assert_eq!(locus.span.end.line, 3);
                assert_eq!(locus.span.end.column, 55);
                assert_location(&got_location);
            }
            other => panic!("{other:?}"),
        }
    }

    // The ten kernel value refusals (TC-452 step 4): each is a
    // record with the refusal's own code and cause, its exact catalog
    // fields (TC-452's payloads), a locus and the location.
    {
        use filament_exact::{
            DecimalType, DivisionMember, IeeeFlag, IeeeFlags, IeeeWidth, InexactTarget, Integer,
            IntegerInterval, RationalDomain, RoundingMode, TextProfile, TextType,
        };
        let int_0_9 = || IntegerInterval::spanning(Integer::zero(), Integer::from(9_i64));
        let decimal_0_100 = || {
            Box::new(
                DecimalType::new(
                    Integer::zero(),
                    Integer::from(100_i64),
                    0,
                    2,
                    RoundingMode::Exact,
                )
                .unwrap(),
            )
        };
        let rational_neg5_5 = || {
            Box::new(
                RationalDomain::new(
                    IntegerInterval::spanning(Integer::from(-5_i64), Integer::from(5_i64)),
                    IntegerInterval::spanning(Integer::one(), Integer::from(12_i64)),
                )
                .unwrap(),
            )
        };
        let kernel_value_refusals = [
            (
                Refusal::InexactDecimal {
                    target: InexactTarget::Decimal(decimal_0_100()),
                },
                "inexact_decimal",
                "nonzero-discarded-digit",
                BTreeMap::from([("expected", "Decimal[0, 100; 0, 2]".to_owned())]),
            ),
            (
                Refusal::DecimalOutOfDomain {
                    target: decimal_0_100(),
                },
                "decimal_out_of_domain",
                "outside-domain",
                BTreeMap::from([("expected", "Decimal[0, 100; 0, 2]".to_owned())]),
            ),
            (
                Refusal::DivisionOutOfDomain {
                    domain: Box::new(int_0_9()),
                    member: DivisionMember::Quotient,
                },
                "division_out_of_domain",
                "quotient-outside-domain",
                BTreeMap::from([("expected", "Int[0, 9]".to_owned())]),
            ),
            (
                Refusal::DivisionOutOfDomain {
                    domain: Box::new(int_0_9()),
                    member: DivisionMember::Remainder,
                },
                "division_out_of_domain",
                "remainder-outside-domain",
                BTreeMap::from([("expected", "Int[0, 9]".to_owned())]),
            ),
            (
                Refusal::ModuloOutOfDomain {
                    domain: Box::new(int_0_9()),
                },
                "modulo_out_of_domain",
                "outside-domain",
                BTreeMap::from([("expected", "Int[0, 9]".to_owned())]),
            ),
            (
                Refusal::TextLengthOutOfDomain {
                    target: TextType::new(1, 8, TextProfile::BinaryUtf8).unwrap(),
                },
                "text_length_out_of_domain",
                "outside-domain",
                BTreeMap::from([("expected", "Text[1, 8; binary-utf8]".to_owned())]),
            ),
            (
                Refusal::IntegerOutOfDomain {
                    target: Box::new(int_0_9()),
                },
                "integer_out_of_domain",
                "outside-domain",
                BTreeMap::from([("expected", "Int[0, 9]".to_owned())]),
            ),
            (
                Refusal::RationalOutOfDomain {
                    target: rational_neg5_5(),
                },
                "rational_out_of_domain",
                "outside-domain",
                BTreeMap::from([("expected", "Rational[-5, 5; 1, 12]".to_owned())]),
            ),
            (
                Refusal::IeeeNotExact {
                    target: IeeeWidth::Binary64,
                    would_be: [IeeeFlag::Overflow, IeeeFlag::Inexact]
                        .into_iter()
                        .collect::<IeeeFlags>(),
                },
                "ieee_not_exact",
                "rounding-required",
                BTreeMap::from([
                    ("expected", "binary64".to_owned()),
                    ("flags", "overflow,inexact".to_owned()),
                ]),
            ),
            (
                Refusal::IeeeNanPayloadNotRepresentable {
                    target: IeeeWidth::Binary32,
                    source: IeeeWidth::Binary64,
                },
                "ieee_nan_payload_not_representable",
                "payload-exceeds-target",
                BTreeMap::from([
                    ("expected", "binary32".to_owned()),
                    ("actual", "binary64".to_owned()),
                ]),
            ),
            (
                Refusal::IeeeRationalOutOfDomain {
                    target: rational_neg5_5(),
                },
                "ieee_rational_out_of_domain",
                "outside-domain",
                BTreeMap::from([("expected", "Rational[-5, 5; 1, 12]".to_owned())]),
            ),
        ];
        for (refusal, code, cause, expected_fields) in kernel_value_refusals {
            match convert(FamilyOutcome::Evaluated(Outcome::Refused(refusal.clone()))).unwrap() {
                CallOutcome::Refused(CallRefusal::Record {
                    code: got_code,
                    fields,
                    locus,
                    location: got_location,
                }) => {
                    assert_eq!(got_code, CatalogCode::new(code, cause), "{refusal:?}");
                    assert_eq!(fields, expected_fields, "{refusal:?}");
                    let locus = locus.expect("a record locus");
                    assert_eq!(locus.span.start.byte, 135);
                    assert_eq!(locus.span.end.byte, 136);
                    assert_location(&got_location);
                }
                other => panic!("{refusal:?}: {other:?}"),
            }
        }
    }

    // ForeignReference: a record, with `required`/`supplied` fields
    // and a locus -- no longer bare, now that the kernel variant carries both
    // universes.
    {
        let required = crate::spine::fixture_ids::universe(0x01);
        let supplied = crate::spine::fixture_ids::universe(0x02);
        let refusal = Refusal::ForeignReference { required, supplied };
        match convert(FamilyOutcome::Evaluated(Outcome::Refused(refusal))).unwrap() {
            CallOutcome::Refused(CallRefusal::Record {
                code,
                fields,
                locus,
                location: got_location,
            }) => {
                assert_eq!(
                    code,
                    CatalogCode::new("foreign_reference", "foreign-universe")
                );
                assert_eq!(
                    fields,
                    BTreeMap::from([
                        ("required", "fixture:[\"n1\",]:0".to_owned()),
                        ("supplied", "fixture:[\"n2\",]:0".to_owned()),
                    ])
                );
                let locus = locus.expect("a record locus");
                assert_eq!(locus.span.start.byte, 135);
                assert_eq!(locus.span.end.byte, 136);
                assert_location(&got_location);
            }
            other => panic!("{other:?}"),
        }
    }

    // `CheckedInvariant`: an internal failure, not a `refused` outcome.
    let err = convert(FamilyOutcome::Evaluated(Outcome::Refused(
        Refusal::CheckedInvariant {
            cause: filament_exact::CheckedInvariantCause::EqualityOperandSourceNotAdmitted,
        },
    )))
    .unwrap_err();
    assert!(matches!(
        *err,
        RunRefusal::Fault(ref fault)
            if fault.stage() == "S6a" && fault.invariant() == "checked-program-invariant"
    ));

    for cause in fsl_semantics::check::received_kernel_causes() {
        let err = convert(FamilyOutcome::Evaluated(Outcome::Refused(
            Refusal::CheckedInvariant { cause },
        )))
        .unwrap_err();
        assert!(matches!(*err, RunRefusal::Fault(ref fault)
            if fault.stage() == "S6a"
                && fault.invariant() == "checked-program-invariant"
                && fault.kernel_cause() == Some(cause)));
    }

    // Kernel undefined: each of the seven reasons.
    for (reason, spelling) in [
        (Undefined::DivisionByZero, "division-by-zero"),
        (Undefined::IeeeNotFinite, "ieee-not-finite"),
        (Undefined::EmptyReduction, "empty-reduction"),
        (Undefined::NoneValue, "none-value"),
        (Undefined::NoElement, "no-element"),
        (Undefined::SumOutOfDomain, "sum-out-of-domain"),
        (Undefined::MalformedNumber, "malformed-number"),
    ] {
        match convert(FamilyOutcome::Evaluated(Outcome::Undefined(reason))).unwrap() {
            CallOutcome::Undefined { reason, .. } => assert_eq!(reason, spelling),
            other => panic!("{other:?}"),
        }
    }

    // Incomplete at `work_units`.
    let incomplete = Incomplete {
        limit_kind: filament_exact::LimitKind::WorkUnits,
        limit: 0,
        consumed: 0,
        next_charge: Integer::from(1i64),
        charge_point: filament_exact::ChargePoint::IntegerArithmeticOperands,
    };
    match convert(FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete))).unwrap() {
        CallOutcome::Incomplete(incomplete) => {
            assert_eq!(incomplete.limits_field(), "work_units");
        }
        other => panic!("{other:?}"),
    }

    // `FamilyResult::Refused` with an FR-096 key-table row: `AbsentKey`.
    let absent_key = ModelCause(ModelRefusalCause::AbsentKey {
        binding: "people".to_owned(),
        key: b"p7".to_vec(),
    });
    match convert(FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(
        Box::new(absent_key),
    )))
    .unwrap()
    {
        CallOutcome::Refused(CallRefusal::Record { code, fields, .. }) => {
            assert_eq!(
                code,
                CatalogCode::new("invalid_runtime_input", "absent-key")
            );
            assert_eq!(
                fields,
                BTreeMap::from([("binding", "people".to_owned()), ("key", "p7".to_owned()),])
            );
        }
        other => panic!("{other:?}"),
    }

    // `FamilyResult::Refused` with a row: `ForeignUniverse`.
    let foreign_universe = ModelCause(ModelRefusalCause::ForeignUniverse {
        actual: crate::fixture_node(0x01),
        expected: crate::spine::fixture_ids::universe(0x02),
    });
    match convert(FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(
        Box::new(foreign_universe),
    )))
    .unwrap()
    {
        CallOutcome::Refused(CallRefusal::Record { code, fields, .. }) => {
            assert_eq!(
                code,
                CatalogCode::new("foreign_reference", "foreign-universe")
            );
            assert_eq!(
                fields,
                BTreeMap::from([
                    ("required", "fixture:[\"n2\",]:0".to_owned()),
                    ("supplied", "fixture:[\"1\",]:0".to_owned()),
                ])
            );
        }
        other => panic!("{other:?}"),
    }

    // `FamilyResult::Refused` with no row: `TypeMismatch`. A walk ceiling is
    // a denied meter charge with a record (FSpec FR-150-AC-11).
    let type_mismatch = ModelCause(ModelRefusalCause::TypeMismatch);
    match convert(FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(
        Box::new(type_mismatch),
    )))
    .unwrap()
    {
        CallOutcome::Refused(CallRefusal::Family { code, .. }) => {
            assert_eq!(code, CatalogCode::new("ill_typed", "type-mismatch"));
        }
        other => panic!("{other:?}"),
    }
    let ancestor_steps = ModelCause(ModelRefusalCause::ancestor_steps(
        DeclarationKey {
            package: "test/orders".to_owned(),
            node: "n".to_owned(),
        },
        5,
        fsl_foundation::Setting::ModelAncestorSteps,
    ));
    match convert(FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(
        Box::new(ancestor_steps),
    )))
    .unwrap()
    {
        // QSL-745 (b): a reached walk ceiling is a denied charge carrying the
        // charge record of FR-255 Behavior 1, so it is a record.
        CallOutcome::Refused(CallRefusal::Record { code, fields, .. }) => {
            assert_eq!(
                code,
                CatalogCode::new("resource_exhausted", "insufficient-next-charge")
            );
            assert_eq!(
                fields,
                BTreeMap::from([
                    ("setting", "model.ancestor_steps".to_owned()),
                    ("limit", "5".to_owned()),
                    ("actual", "6".to_owned()),
                    ("stage", "model-normalization".to_owned()),
                    (
                        "accounting_contract",
                        "ModelNormalizationLimitsV1".to_owned()
                    ),
                    ("limit_kind", "ancestor_steps".to_owned()),
                    ("consumed", "5".to_owned()),
                    ("next_charge", "1".to_owned()),
                    ("charge_point", "model.ancestor-edge".to_owned()),
                ])
            );
        }
        other => panic!("{other:?}"),
    }

    let family_steps = ModelCause(ModelRefusalCause::family_steps(
        DeclarationKey {
            package: "test/orders".to_owned(),
            node: "n".to_owned(),
        },
        3,
    ));
    match convert(FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(
        Box::new(family_steps),
    )))
    .unwrap()
    {
        CallOutcome::Refused(CallRefusal::Record { code, fields, .. }) => {
            assert_eq!(
                code,
                CatalogCode::new("resource_exhausted", "insufficient-next-charge")
            );
            assert_eq!(
                fields,
                BTreeMap::from([
                    ("setting", "model.family_steps".to_owned()),
                    ("limit", "3".to_owned()),
                    ("actual", "4".to_owned()),
                    ("stage", "model-normalization".to_owned()),
                    (
                        "accounting_contract",
                        "ModelNormalizationLimitsV1".to_owned()
                    ),
                    ("limit_kind", "family_steps".to_owned()),
                    ("consumed", "3".to_owned()),
                    ("next_charge", "1".to_owned()),
                    ("charge_point", "model.family-edge".to_owned()),
                ])
            );
        }
        other => panic!("{other:?}"),
    }

    // `FamilyResult::Undefined`: `precondition-false` and `absent-key`.
    for reason in [
        UndefinedReason::PreconditionFalse,
        UndefinedReason::AbsentKey,
        UndefinedReason::IncompleteClosure,
    ] {
        let undefined = FamilyResult::Undefined(Box::new(StubUndefined(reason)));
        match convert(FamilyOutcome::FamilyEvaluated(undefined)).unwrap() {
            CallOutcome::Undefined {
                reason: rendered, ..
            } => {
                assert_eq!(rendered, reason.as_str());
            }
            other => panic!("{other:?}"),
        }
    }
}

/// FR-100-AC-10 (TC-452 step 5, SR-749 FND-002): `sum<Pos>(x in q: x)` for
/// `Pos = Int[1, 9]`, checked under `CheckMode::Kernel` (TC-452 step 5's own
/// procedure -- a linked `sum` whose prefixes are not all proved members
/// refuses at checking, FSpec FR-145, so a real compiled program can never
/// reach this outcome; only a standalone expression checked this way can)
/// and evaluated for real, not a hand-built `Evaluation` unlike
/// [`tc_452_step_4_outcome_mapping_covers_every_category`], then converted
/// by the real `convert_outcome`.
///
/// An empty `q` leaves the seed `0` outside `Pos`, and `q` holding `9, 9`
/// leaves the running total `18` outside `Pos`: both are
/// `Outcome::Undefined(Undefined::SumOutOfDomain)`, located at the `sum`
/// node (`checked.root()`'s own location, never a summand's -- FR-100: "a
/// failing addition's running total at the sum node"), and the real
/// `convert_outcome` converts each to `CallOutcome::Undefined { reason:
/// "sum-out-of-domain" }`. `q` holding `4` completes with integer `4`
/// (TC-452 step 5's own third case).
///
/// Each undefined outcome's FR-285 exit code is 10 and the completion's 0.
/// Composes with `undefined_kernel_reasons_render_and_exit_10`
/// (`src/command/output.rs`), which proves every `CallOutcome::Undefined {
/// reason: "sum-out-of-domain" }` renders `{"kind": "undefined", "reason":
/// "sum-out-of-domain"}` and exits 10 -- the root crate names no
/// `fsl_eval` path (FR-100-AC-8, TC-452 step 2/3), so a real `Evaluation`
/// can only be produced here, never there.
#[trace("TC-786", "FR-100-AC-10")]
#[test]
fn tc_786_sum_over_pos_is_sum_out_of_domain_exit_10_or_completes_exit_0() {
    use filament_exact::{CardinalityBound, CollectionType, Integer, IntegerInterval, Meter};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    };
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_forms::Expression;
    use fsl_semantics::check::PackageDeclarations;

    let pos = ValueType::Int(IntegerInterval::spanning(
        Integer::one(),
        Integer::from(9_i64),
    ));
    let mut declarations = PackageDeclarations::new(
        fsl_semantics::check::fixture_source(),
        "fixture",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.aliases = vec![("Pos".to_owned(), pos.clone())];
    declarations.types = TypeEnvironment::new(
        [CompositeDeclaration::new(
            crate::fixture_node(1),
            "PosHolder",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "value",
                pos.clone(),
                filament_exact::Presence::Required,
            )]),
        )],
        [],
    )
    .expect("the Pos holder type is valid");
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let package = CheckedPackage::link(graph);

    let q_type = ValueType::collection(CollectionType::new(
        CollectionKind::Sequence,
        pos,
        Some(CardinalityBound::new(0, 2).unwrap()),
    ));
    let expression = Expression::sum(
        fsl_forms::DeclaredName {
            name: "Pos".to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
        },
        "x".to_owned(),
        Expression::name("q".to_owned()),
        Expression::name("x".to_owned()),
    );
    let checked = package
        .graph()
        .check_expression(
            vec![("q".to_owned(), q_type.clone())],
            &expression,
            None,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();
    let sum_node = checked.root().location().clone();

    let ValueType::Collection(q_collection_type) = &q_type else {
        unreachable!("q_type is always a collection");
    };
    let q = |elements: Vec<i64>| {
        let elements = elements
            .into_iter()
            .map(|value| Value::Integer(Integer::from(value)))
            .collect();
        filament_exact::form_collection(
            q_collection_type,
            elements,
            &mut Meter::new(default_accounting(u64::MAX)),
        )
        .unwrap()
        .completed()
        .expect("q admits its own declared bound")
    };
    let evaluate = |q_value: Value| {
        package
            .evaluate(
                &checked,
                vec![q_value],
                &ObjectEnvironment::default(),
                &mut Meter::new(default_accounting(u64::MAX)),
            )
            .unwrap()
    };

    for elements in [Vec::<i64>::new(), vec![9, 9]] {
        let evaluation = evaluate(q(elements.clone()));
        assert!(
            matches!(
                evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Undefined(Undefined::SumOutOfDomain))
            ),
            "{elements:?}: {:?}",
            evaluation.outcome
        );
        assert_eq!(
            evaluation.location.as_ref(),
            Some(&sum_node),
            "{elements:?}: located at the sum node"
        );
        let outcome = convert_outcome(evaluation, package.graph(), &[]).unwrap();
        assert_eq!(outcome.category().exit_code(), 10, "{elements:?}");
        match outcome {
            CallOutcome::Undefined { reason, .. } => assert_eq!(reason, "sum-out-of-domain"),
            other => panic!("{elements:?}: {other:?}"),
        }
    }

    let completed = convert_outcome(evaluate(q(vec![4])), package.graph(), &[]).unwrap();
    assert_eq!(completed.category().exit_code(), 0);
    match completed {
        CallOutcome::Completed(CallValue::Integer(value)) => assert_eq!(value.to_string(), "4"),
        other => panic!("{other:?}"),
    }
}

/// FR-100 "Internal failure at S6a" (SR-674 FND-013): `convert_call_failure`
/// maps `CallFailure::Input(WrongValueKind)` to its own typed refusal, every
/// other `InputRefusal` (already admitted before S6a, so never actually
/// reachable) to an internal fault naming that invariant, and
/// `CallFailure::Fault` straight through, unchanged.
#[test]
fn convert_call_failure_maps_wrong_value_kind_and_forwards_faults() {
    use filament_eval::CallFailure;
    use filament_semantic_value::call::InputRefusal;

    match *convert_call_failure(CallFailure::Input(InputRefusal::WrongValueKind {
        parameter: 2,
    })) {
        RunRefusal::WrongValueKind { position } => assert_eq!(position, 2),
        other => panic!("{other:?}"),
    }

    match *convert_call_failure(CallFailure::Input(InputRefusal::UnknownFunction(
        "ghost".to_owned(),
    ))) {
        RunRefusal::Fault(fault) => {
            assert_eq!(fault.stage(), "call");
            assert_eq!(
                fault.invariant(),
                "spine-run-supplies-admitted-name-and-arity"
            );
        }
        other => panic!("{other:?}"),
    }

    match *convert_call_failure(CallFailure::Fault(InternalFault::new(
        "S6a",
        "checked-program-invariant",
    ))) {
        RunRefusal::Fault(fault) => {
            assert_eq!(fault.stage(), "S6a");
            assert_eq!(fault.invariant(), "checked-program-invariant");
        }
        other => panic!("{other:?}"),
    }
}

/// QSL-1565 (FR-049-AC-2): fsl-eval's entry refusal of an ill-typed object
/// environment -- produced here by the real `admit_arguments` the spine's bind
/// step calls -- is the typed `RunRefusal::ObjectEnvironment` refusal at stage
/// `call`, `invalid_runtime_input`/`wrong-value-kind` naming the object and
/// attribute, never the internal fault every other call admission failure
/// still maps to.
#[test]
#[trace("TC-136", "FR-049-AC-2")]
fn an_object_environment_entry_refusal_is_a_typed_run_refusal() {
    use filament_eval::{
        CallAdmissionFailure, CallAdmissionLocus, CallAdmissionRecord, CallFailure,
    };
    use filament_exact::{FieldValue, ObjectId, ObjectReference, Presence, ValueType};
    use filament_semantic_value::declaration::{
        FieldDeclaration, ObjectTypeDeclaration, TypeEnvironment,
    };
    use filament_semantic_value::object_closure::ObjectClosure;
    use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};

    let object_type = crate::fixture_effective(7);
    let types = |value_type: ValueType| {
        TypeEnvironment::new(
            [],
            [ObjectTypeDeclaration::new(
                object_type.clone(),
                "E",
                vec![FieldDeclaration::new("a", value_type, Presence::Required)],
            )],
        )
        .expect("one object type admits")
    };
    let caller = types(ValueType::Integer);
    let objects = ObjectEnvironment::new(
        ObjectClosure::new(
            &caller,
            [(
                ObjectReference::new(
                    crate::fixture_universe(7),
                    object_type.clone(),
                    ObjectId::new("e").unwrap(),
                ),
                vec![(
                    "a",
                    FieldValue::Present(Value::Integer(Integer::from(1_i64))),
                )],
            )],
            &[],
        )
        .expect("the caller's closure admits"),
    );
    let mut run =
        SuppliedRun::new(SuppliedLimits::default(), filament_exact::Cancel::new()).unwrap();
    let failure =
        fsl_eval::value::admit_arguments(&[], &[], &objects, &types(ValueType::Boolean), &mut run)
            .expect_err("an ill-typed object environment refuses at entry");
    let refusal = convert_call_failure(failure);
    let RunRefusal::ObjectEnvironment(record) = refusal.as_ref() else {
        panic!("a typed object-environment refusal, not {refusal:?}");
    };
    assert_eq!(record.catalog.cause(), "wrong-value-kind");
    assert_eq!(record.fields.get("object").map(String::as_str), Some("e"));
    assert_eq!(record.fields.get("field").map(String::as_str), Some("a"));
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(refusal.stage(), Some("call"));
    assert_ne!(refusal.category(), Category::InternalFailure);

    // Any other call admission failure on this path is still a fault.
    let protocol = CallFailure::Admission(Box::new(CallAdmissionFailure::Refused(
        CallAdmissionRecord {
            record: filament_semantic_value::admission::AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", "unknown-member"),
                fields: BTreeMap::new(),
                path: Vec::new(),
                kernel: None,
            },
            locus: CallAdmissionLocus::Member {
                name: "binder".to_owned(),
                index: None,
            },
        },
    )));
    assert!(matches!(
        *convert_call_failure(protocol),
        RunRefusal::Fault(_)
    ));
}

/// SR-748 FND-001: `convert_refusal`'s `record == None && fallback == None`
/// branch (call.rs:513-518) is unreachable from `convert_outcome` today (see
/// its own doc comment), but is built directly here -- nothing else can
/// reach it -- to prove it returns a typed `InternalFault`, stage `call`,
/// invariant `kernel-refusal-with-no-record`, rather than panicking.
#[test]
fn convert_refusal_with_no_record_and_no_fallback_is_a_typed_fault() {
    match *convert_refusal(None, None, None, &[]).unwrap_err() {
        RunRefusal::Fault(fault) => {
            assert_eq!(fault.stage(), "call");
            assert_eq!(fault.invariant(), "kernel-refusal-with-no-record");
        }
        other => panic!("{other:?}"),
    }
}

/// FR-277-AC-1 (TC-758 step 1), driver view: each limits field is a
/// caller limit set on its own. Changing `s3.nodes` alone through the
/// re-exported `CheckingLimits` keeps the other s3 fields at their defaults,
/// and the run refuses at that bound naming `s3.nodes`.
#[trace("TC-758", "FR-277-AC-1")]
#[test]
fn changing_s3_nodes_alone_keeps_the_other_checking_limits() {
    use crate::spine::CheckingLimits;
    use fsl_foundation::Setting;
    let defaults = CheckingLimits::default();
    let limits = SpineLimits {
        checking: defaults.with_nodes(1),
        ..SpineLimits::default()
    };
    assert_eq!(limits.checking.nodes(), 1);
    assert_eq!(limits.checking.input_bytes(), defaults.input_bytes());
    assert_eq!(limits.checking.work_budget(), defaults.work_budget());
    let refusal = run_limited(limits, &call("seven", Vec::new())).expect_err("one node refuses");
    let RunRefusal::Compile(compile) = *refusal else {
        panic!("expected a compile refusal");
    };
    let CompileRefusal::Limit(limit) = *compile else {
        panic!("expected a limit refusal");
    };
    assert_eq!(limit.setting(), Setting::S3Nodes);
    assert_eq!(limit.configured_bound(), 1);
}

/// FR-277-AC-3 (TC-758 step 6): for a high-water counter the counter at the
/// failed charge is the denied size itself, not the consumed value plus it;
/// for a cumulative counter it is the sum.
#[trace("TC-758", "FR-277-AC-3")]
#[test]
fn counter_is_the_denied_size_for_a_high_water_limit_and_the_sum_for_a_cumulative_one() {
    let record = |limit_kind| Incomplete {
        limit_kind,
        limit: 8,
        consumed: 5,
        next_charge: Integer::from(9_u64),
        charge_point: filament_exact::ChargePoint::IntegerArithmeticOperands,
    };
    let incomplete = |limit_kind| CallIncomplete {
        record: record(limit_kind),
        location: None,
    };
    let high_water = incomplete(filament_exact::LimitKind::IntegerBits);
    assert_eq!(high_water.counter(), Integer::from(9_u64));
    assert_eq!(high_water.limits_field(), "integer_bits");
    let cumulative = incomplete(filament_exact::LimitKind::WorkUnits);
    assert_eq!(cumulative.counter(), Integer::from(14_u64));
}

/// A membership query that reserved no storage is the `resource_exhausted`
/// run refusal at its argument position, with its own cause, never
/// `WrongValueKind`.
#[test]
fn storage_failure_converts_to_the_resource_exhausted_run_refusal() {
    use filament_semantic_value::declaration::{EnvironmentFailure, StorageRequest, StorageUnit};
    let request = StorageRequest::new(6, StorageUnit::AdditionalElements);
    let refusal = convert_call_failure(filament_eval::CallFailure::Storage {
        parameter: 2,
        failure: EnvironmentFailure::Allocation(request),
    });
    assert_eq!(refusal.code(), Code::ResourceExhausted);
    assert_eq!(refusal.category(), Category::Incomplete);
    assert_eq!(refusal.stage(), Some("call"));
    let RunRefusal::Storage { position, failure } = *refusal else {
        panic!("a storage failure must stay a storage refusal");
    };
    assert_eq!(position, 2);
    assert_eq!(failure, EnvironmentFailure::Allocation(request));
}

const SUPPLIED_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function lesser using v(x: Integer, y: Integer): Boolean pure { x < y }\n";

/// FR-277-AC-4, FR-277-AC-5 (TC-830, TC-906): the final admission of a
/// `run` spends one cumulative A across its arguments, one FSV visit event
/// per integer argument. A-1 denies the second argument's visit unspent
/// before the call, as the phase-marked pre-call limit and not as an
/// evaluation `Incomplete`; A admits and the call completes.
#[trace("TC-830", "FR-277-AC-4", "FR-277-AC-5")]
#[test]
fn run_admission_spends_one_cumulative_budget_and_denies_before_the_call() {
    use filament_semantic_value::supplied_stop::{
        AttemptedCount, SuppliedEvent, SuppliedLimitKind, SuppliedLimits, SuppliedPhase,
    };
    let with = |admission: u64| Call {
        supplied: SuppliedLimits::default().with_admission_work_units(admission),
        backend: filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
        ..call("lesser", vec![arg("x", 1), arg("y", 2)])
    };
    let outcome = run_fixture(SUPPLIED_UNIT, &with(2)).expect("two visits admit");
    assert!(matches!(outcome, CallOutcome::Completed(_)));

    for (admission, parameter) in [(1_u64, 1_usize), (0, 0)] {
        let refusal = run_fixture(SUPPLIED_UNIT, &with(admission)).unwrap_err();
        let RunRefusal::Supplied(stop) = refusal.as_ref() else {
            panic!("a supplied-phase stop, got {refusal:?}");
        };
        assert_eq!(stop.context.phase, SuppliedPhase::Admission);
        assert_eq!(stop.context.parameter, Some(parameter));
        assert_eq!(stop.context.event, Some(SuppliedEvent::ValueVisit));
        assert_eq!(
            stop.context.consumed, admission,
            "the denied visit is unspent"
        );
        let limit = stop.limit().expect("a limit");
        assert_eq!(limit.limit_kind, SuppliedLimitKind::AdmissionWorkUnits);
        assert_eq!(limit.limit, admission);
        assert_eq!(limit.next_charge, 1);
        assert_eq!(limit.counter, AttemptedCount::Count(admission + 1));
        assert_eq!(refusal.category(), Category::Incomplete);
        assert_eq!(refusal.stage(), Some("call"));
        assert_eq!(refusal.cancel_cause(), None);
    }
}

/// FR-277-AC-5: a run whose handle is cancelled stops with the original
/// cause and is never read as a limit.
#[trace("TC-830", "FR-277-AC-5")]
#[test]
fn run_cancellation_keeps_its_original_cause() {
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let refusal = run(crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "spine-run.native",
                bytes: SUPPLIED_UNIT.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call("lesser", vec![arg("x", 1), arg("y", 2)]),
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &cancel,
        ))
        .unwrap_err();
        assert_eq!(refusal.cancel_cause(), Some(cause));
        assert_eq!(refusal.category(), Category::Incomplete);
    }
}

/// TC-1028: a canonical UUID and Timestamp value bind to a parameter of their
/// own native type; the other native kind, and a String, are wrong kinds.
#[trace("TC-1028")]
#[test]
fn argument_value_binds_native_uuid_and_timestamp_values() {
    let uuid = filament_exact::Uuid::from_canonical_text("00112233-4455-6677-8899-aabbccddeeff")
        .expect("canonical UUID");
    let stamp = filament_exact::Timestamp::from_canonical_text("5").expect("canonical Timestamp");
    assert!(matches!(
        argument_value(0, Value::Uuid(uuid), &ValueType::Uuid),
        Ok(Value::Uuid(bound)) if bound == uuid
    ));
    assert!(matches!(
        argument_value(0, Value::Timestamp(stamp), &ValueType::Timestamp),
        Ok(Value::Timestamp(bound)) if bound == stamp
    ));
    for (value, value_type) in [
        (Value::Timestamp(stamp), ValueType::Uuid),
        (Value::Uuid(uuid), ValueType::Timestamp),
        (Value::String("5".to_owned()), ValueType::Timestamp),
    ] {
        assert!(matches!(
            argument_value(2, value, &value_type).map_err(|refusal| *refusal),
            Err(RunRefusal::WrongValueKind { position: 2 })
        ));
    }
}

/// FR-367-AC-4: a mistyped argument refuses `WrongValueKind` at its
/// position. A map type admits no value (filament-exact FR-386) and a bounded
/// quantity has no native binding here (filament-exact FR-387), so an argument
/// for either is mistyped and neither panics.
#[trace("TC-1053", "FR-367-AC-4")]
#[test]
fn argument_value_refuses_map_and_bounded_quantity_parameters() {
    let map = ValueType::Map(std::sync::Arc::new(
        filament_exact::MapType::new(ValueType::String, ValueType::Boolean, None)
            .expect("a leaf key"),
    ));
    let bounded = ValueType::BoundedQuantity(std::sync::Arc::new(
        filament_exact::BoundedQuantityType::new(
            filament_exact::UnitId::compound(vec![(
                crate::fixture_node(5),
                filament_exact::Integer::from(1_i64),
            )]),
            None,
            None,
        )
        .expect("an unbounded bounded quantity type"),
    ));
    for value_type in [map, bounded] {
        assert!(matches!(
            argument_value(1, Value::Boolean(true), &value_type).map_err(|refusal| *refusal),
            Err(RunRefusal::WrongValueKind { position: 1 })
        ));
    }
}

/// FR-286-AC-7 (TC-792): the present lookup through the public run entry
/// serializes through `OutcomeDocument::from_run` as one `execute` document
/// whose `result` carries the returned Reference's universe, type and object
/// identity, and a function returning its second admitted Reference
/// serializes that one, not its first argument.
#[test]
#[trace("TC-792", "FR-286-AC-7")]
fn tc_792_reference_completions_serialize_the_returned_reference() {
    use crate::outcome::OutcomeDocument;

    let fixture = lookup_driver_fixture(
        "function query using v(p: Population<M::Gadget>[1], r: M::Gadget): M::Gadget pure { lookup<M::Gadget>(p, r) absent refused }\n\
         function second using v(a: M::Gadget, b: M::Gadget): M::Gadget pure { b }",
    );
    let (objects, population, present, other) = lookup_driver_context(&fixture);
    let invoke = |function: &str, arguments: Vec<CallArgument>| {
        run(crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "tc-792-lookup.native",
                bytes: fixture.source.as_bytes(),
            },
            &fixture.packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Call::new(
                function.to_owned(),
                arguments,
                default_accounting(1_000_000),
                Default::default(),
            ),
            &objects,
            &Cancel::new(),
        ))
    };
    let argument = |parameter: &str, value| CallArgument {
        parameter: parameter.to_owned(),
        value,
    };
    let document_of = |result: &mut Result<CallOutcome, Box<RunRefusal>>,
                       expected: &filament_exact::ObjectReference| {
        let document: serde_json::Value = serde_json::from_slice(
            &OutcomeDocument::from_run(result, None)
                .expect("non-semantic run outcome serializes")
                .to_bytes()
                .expect("encodes"),
        )
        .expect("is JSON");
        assert_eq!(document["format"], "filament-outcome/1");
        assert_eq!(document["operation"], "execute");
        assert_eq!(document["category"], "success");
        assert_eq!(document["artifacts"], serde_json::json!([]));
        assert_eq!(
            document["result"],
            serde_json::json!({"kind": "completed", "value": crate::spine::run_value::reference_form(expected)})
        );
    };

    let mut looked_up = invoke(
        "query",
        vec![
            argument("p", Value::Population(population)),
            argument("r", Value::Reference(present.clone())),
        ],
    );
    assert!(matches!(
        &looked_up,
        Ok(CallOutcome::Completed(CallValue::Reference(got))) if *got == present
    ));
    document_of(&mut looked_up, &present);

    assert_ne!(present, other);
    let mut returned = invoke(
        "second",
        vec![
            argument("a", Value::Reference(present)),
            argument("b", Value::Reference(other.clone())),
        ],
    );
    assert!(matches!(
        &returned,
        Ok(CallOutcome::Completed(CallValue::Reference(got))) if *got == other
    ));
    document_of(&mut returned, &other);
}

/// The lookup driver model with a unit alias `Delay` of `ms` bounded `max` `3`
/// and, over it, a record `Span { d: Delay }`, a record `Many` with an optional
/// field, a set and a map, a tuple `Pair` and a variant `Choice`.
pub(crate) fn bounded_record_fixture(functions: &str) -> LookupDriverFixture {
    let sourced = |line: u64| {
        serde_json::json!({"source": {"sourceIdentity": "ix://acme/orders/spec",
            "path": "spec.fspec", "startLine": line, "startColumn": 3}})
    };
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .expect("the model fixture is JSON");
    let origin = |identity: &str| {
        serde_json::json!({"generated": {"generatorIdentity": identity,
            "generatorVersion": "1.0.0", "inputIdentities": [identity]}})
    };
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(serde_json::json!({
            "kind": {"module": "acme/orders", "name": "value_record"},
            "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": "filament.meaning.model.record-value-type/v1"}
        }));
    let delay = "ix://acme/orders/Delay";
    let maximum = "ix://acme/orders/Delay/max";
    let span = "ix://acme/orders/Span";
    let field = "ix://acme/orders/Span/d";
    let types = document["types"].as_array_mut().expect("types");
    types.push(serde_json::json!({
        "identity": delay, "displayName": "Delay", "kind": "alias",
        "target": "ix://filament/unit/ms",
        "roles": [], "origin": origin(delay), "extensions": [], "unknownPolicy": "reject",
        "constraints": [{"identity": maximum, "keyword": "max", "operands": {"value": "3"},
            "appliesTo": delay, "diagnosticCode": "bound.max", "origin": origin(maximum)}],

    }));
    types.push(serde_json::json!({
        "identity": span, "displayName": "Span",
        "kind": {"module": "acme/orders", "name": "value_record"},
        "roles": [], "origin": origin(span), "extensions": [], "unknownPolicy": "reject",
        "constraints": [], "supertypes": [], "operations": [],
        "fields": [{"identity": field, "name": "d", "typeRef": delay, "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
            "origin": origin(field)}]
    }));
    let node = |identity: &str, kind: serde_json::Value, extra: serde_json::Value| {
        let mut node = serde_json::json!({
            "identity": identity, "displayName": identity.rsplit('/').next(), "kind": kind,
            "roles": [], "origin": origin(identity), "constraints": [], "extensions": [],
            "unknownPolicy": "reject",
        });
        for (key, value) in extra.as_object().expect("members") {
            node[key] = value.clone();
        }
        node
    };
    let member = |identity: &str, name: &str, type_ref: &str, presence: &str, upper: u64| {
        serde_json::json!({"identity": identity, "name": name, "typeRef": type_ref,
            "presence": presence, "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": upper.min(1), "upper": upper, "ordered": false,
                "unique": upper > 1},
            "origin": origin(identity)})
    };
    let many = "ix://acme/orders/Many";
    let delays = "ix://acme/orders/Delays";
    let pair = "ix://acme/orders/Pair";
    let choice = "ix://acme/orders/Choice";
    let mut set = member("ix://acme/orders/Many/s", "s", delay, "required", 3);
    set["multiplicity"]["lower"] = serde_json::json!(0);
    types.push(node(
        delays,
        serde_json::json!("map"),
        serde_json::json!({"keys": "ix://filament/native/Text", "values": delay,
            "bound": {"lower": 0}}),
    ));
    types.push(node(
        many,
        serde_json::json!({"module": "acme/orders", "name": "value_record"}),
        serde_json::json!({"supertypes": [], "operations": [], "fields": [
            member("ix://acme/orders/Many/o", "o", delay, "optional", 1),
            set,
            member("ix://acme/orders/Many/m", "m", delays, "required", 1),
        ]}),
    ));
    let maybe_delay = "ix://acme/orders/MaybeDelay";
    types.push(node(
        maybe_delay,
        serde_json::json!("option"),
        serde_json::json!({"inner": delay}),
    ));
    types.push(node(
        "ix://acme/orders/Maybe",
        serde_json::json!({"module": "acme/orders", "name": "value_record"}),
        serde_json::json!({"supertypes": [], "operations": [], "fields": [
            member("ix://acme/orders/Maybe/p", "p", maybe_delay, "required", 1),
        ]}),
    ));
    types.push(node(
        pair,
        serde_json::json!({"module": "acme/orders", "name": "tuple_type"}),
        serde_json::json!({"positions": [
            {"identity": "ix://acme/orders/Pair/p0", "typeRef": "ix://filament/native/Integer",
             "origin": origin(pair)},
            {"identity": "ix://acme/orders/Pair/p1", "typeRef": delay, "origin": origin(pair)},
        ]}),
    ));
    types.push(node(
        choice,
        serde_json::json!({"module": "acme/orders", "name": "variant_type"}),
        serde_json::json!({"variants": [
            {"identity": "ix://acme/orders/variant/Choice-Held", "name": "Held",
             "payloadType": span, "origin": sourced(1)},
            {"identity": "ix://acme/orders/variant/Choice-Empty", "name": "Empty",
             "origin": sourced(2)},
        ]}),
    ));
    for (name, shape, members, meaning) in [
        ("tuple_type", "tuple", "positions", "tuple-value-type"),
        ("variant_type", "enumeration", "variants", "variant-type"),
    ] {
        document["constructs"]
            .as_array_mut()
            .expect("constructs")
            .push(serde_json::json!({
                "kind": {"module": "acme/orders", "name": name},
                "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": shape,
                    "members": {members: "required"},
                    "meaning": format!("filament.meaning.model.{meaning}/v1")}
            }));
    }
    let bytes = serde_json::to_vec(&document).expect("the model serializes");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = \"acme/orders\";\n\
         dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n{functions}\n"
    );
    let packages = fsl_model_intake::package_input([bytes.as_slice()]).unwrap();
    LookupDriverFixture {
        source,
        packages,
        document: bytes,
    }
}

/// FSpec FR-154 "Unit bounds": a record value type's field is a member of
/// the package, so an argument whose record holds a quantity beyond the
/// field's bound refuses at that field; the bound itself admits.
#[test]
#[trace("TC-1702", "FR-650-AC-24")]
fn a_record_argument_beyond_a_unit_bound_refuses_at_its_field() {
    let fixture =
        bounded_record_fixture("function span using v(r: M::Span): Boolean pure { true }");
    let invoke = |magnitude: &str| {
        let mut request = call("span", Vec::new());
        request.wire_arguments = vec![crate::spine::call::WireArgument {
            parameter: "r".to_owned(),
            value: serde_json::json!({"record": {"type": "ix://acme/orders/Span", "fields": {
                "d": {"kind": "quantity", "unit": "ms",
                    "magnitude": {"kind": "rational", "numerator": magnitude, "denominator": "1"}}
            }}}),
            selected_object: None,
        }];
        run(crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "bounded.native",
                bytes: fixture.source.as_bytes(),
            },
            &fixture.packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &request,
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &Cancel::new(),
        ))
    };

    assert!(matches!(
        invoke("3").expect("3 ms admits"),
        CallOutcome::Completed(CallValue::Boolean(true))
    ));
    let refusal = invoke("4").expect_err("4 ms exceeds the max of 3 ms");
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    let RunRefusal::Argument {
        position: 0,
        defect,
    } = refusal.as_ref()
    else {
        panic!("an argument refusal at position 0: {refusal:?}");
    };
    assert_eq!(defect.cause, "invalid-value");
    assert_eq!(
        refusal.details().map(serde_json::Value::Object),
        Some(serde_json::json!({
            "position": 0,
            "path": "/record/fields/d",
            "constraint": "ix://acme/orders/Delay/max",
            "keyword": "max",
            "bound": "3",
        }))
    );
}

/// FSpec FR-154 "Unit bounds": an optional field, each element of a set,
/// each value of a map, a tuple position and a record a variant's payload holds
/// are bounded, and the refusal's path names the position in the supplied value,
/// whatever order the admitted set or map holds it in.
#[test]
#[trace("TC-1702", "FR-650-AC-24")]
fn a_unit_bound_reaches_every_slot_of_a_composite_argument() {
    let fixture = bounded_record_fixture(
        "function many using v(r: M::Many): Boolean pure { true }\n\
         function pair using v(r: M::Pair): Boolean pure { true }\n\
         function chosen using v(r: M::Choice): Boolean pure { true }",
    );
    let quantity = |magnitude: &str| {
        serde_json::json!({"kind": "quantity", "unit": "ms",
            "magnitude": {"kind": "rational", "numerator": magnitude, "denominator": "1"}})
    };
    let invoke = |function: &str, value: serde_json::Value| {
        let mut request = call(function, Vec::new());
        request.wire_arguments = vec![crate::spine::call::WireArgument {
            parameter: "r".to_owned(),
            value,
            selected_object: None,
        }];
        run(crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "bounded.native",
                bytes: fixture.source.as_bytes(),
            },
            &fixture.packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &request,
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &Cancel::new(),
        ))
    };
    let many = |optional: &str, set: [&str; 2], mapped: [(&str, &str); 2]| {
        let entry = |(key, value): (&str, &str)| serde_json::json!({"key": {"kind": "string", "text": key}, "value": quantity(value)});
        serde_json::json!({"record": {"type": "ix://acme/orders/Many", "fields": {
            "o": {"present": quantity(optional)},
            "s": {"set": set.map(quantity)},
            "m": {"map": mapped.map(entry)},
        }}})
    };
    let pair = |held: &str| {
        serde_json::json!({"tuple": {"type": "ix://acme/orders/Pair",
            "components": [{"integer": "9"}, quantity(held)]}})
    };
    let choice = |held: &str| {
        serde_json::json!({"variant": {"type": "ix://acme/orders/Choice", "case": "Held",
            "components": [{"record": {"type": "ix://acme/orders/Span",
                "fields": {"d": quantity(held)}}}]}})
    };
    let within = [("a", "1"), ("b", "3")];

    for (function, value) in [
        ("many", many("3", ["3", "1"], within)),
        ("pair", pair("3")),
        ("chosen", choice("3")),
    ] {
        invoke(function, value).unwrap_or_else(|refusal| panic!("3 ms admits: {refusal:?}"));
    }
    for (function, value, path) in [
        (
            "many",
            many("4", ["3", "1"], within),
            "/record/fields/o/present",
        ),
        (
            "many",
            many("3", ["4", "1"], within),
            "/record/fields/s/set/0",
        ),
        (
            "many",
            many("3", ["1", "4"], within),
            "/record/fields/s/set/1",
        ),
        (
            "many",
            many("3", ["3", "1"], [("b", "4"), ("a", "1")]),
            "/record/fields/m/map/0/value",
        ),
        (
            "many",
            many("3", ["3", "1"], [("b", "1"), ("a", "4")]),
            "/record/fields/m/map/1/value",
        ),
        ("pair", pair("4"), "/tuple/components/1"),
        (
            "chosen",
            choice("4"),
            "/variant/components/0/record/fields/d",
        ),
    ] {
        let refusal = invoke(function, value).expect_err("4 ms exceeds the max of 3 ms");
        let RunRefusal::Argument {
            position: 0,
            defect,
        } = refusal.as_ref()
        else {
            panic!("an argument refusal at position 0: {refusal:?}");
        };
        assert_eq!(
            (refusal.code(), defect.cause, defect.path.as_str()),
            (Code::InvalidRuntimeInput, "invalid-value", path)
        );
    }
}

/// FSpec FR-154 "Unit bounds": for a caller that writes canonical forms, the
/// refusal's path names the position in the canonical value: a record field by
/// its position, an element of a set and a value of a map by where the caller
/// wrote it.
#[test]
#[trace("TC-1702", "FR-650-AC-25")]
fn a_unit_bound_path_is_spelled_in_the_canonical_form_the_caller_wrote() {
    let fixture = bounded_record_fixture(
        "function give using v(): Quantity<ms> pure { 3 ms }\n\
         function many using v(r: M::Many): Boolean pure { true }\n\
         function pair using v(r: M::Pair): Boolean pure { true }\n\
         function chosen using v(r: M::Choice): Boolean pure { true }",
    );
    let invoke = |function: &str, value: Option<serde_json::Value>| {
        let mut request = call(function, Vec::new());
        request.canonical_values = true;
        request.wire_arguments = value
            .into_iter()
            .map(|value| crate::spine::call::WireArgument {
                parameter: "r".to_owned(),
                value,
                selected_object: None,
            })
            .collect();
        run(crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "bounded.native",
                bytes: fixture.source.as_bytes(),
            },
            &fixture.packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &request,
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &Cancel::new(),
        ))
    };
    let CallOutcome::Completed(CallValue::Written(given)) =
        invoke("give", None).expect("give completes")
    else {
        panic!("a written quantity");
    };
    let unit = given["unit"].clone();
    let quantity = |magnitude: &str| {
        serde_json::json!({"type": "rational", "numerator": magnitude, "denominator": "1",
            "unit": unit})
    };
    let name = |declared: &str| {
        serde_json::json!({"node": format!("ix://acme/orders/{declared}"),
            "package": "acme/orders"})
        .to_string()
    };
    let many = |optional: &str, set: [&str; 2], mapped: [(&str, &str); 2]| {
        let entry = |(key, value): (&str, &str)| serde_json::json!({"key": {"type": "string", "value": key}, "value": quantity(value)});
        serde_json::json!({"type": "record", "name": name("Many"), "fields": [
            {"name": "m", "value": {"type": "map", "entries": mapped.map(entry)}},
            {"name": "o", "value": quantity(optional)},
            {"name": "s", "value": {"type": "set", "elements": set.map(quantity)}},
        ]})
    };
    let pair = |held: &str| {
        serde_json::json!({"type": "tuple", "name": name("Pair"),
            "components": [{"type": "integer", "value": "9"}, quantity(held)]})
    };
    let choice = |held: &str| {
        serde_json::json!({"type": "union", "name": name("Choice"), "member": "Held",
            "components": [{"type": "record", "name": name("Span"),
                "fields": [{"name": "d", "value": quantity(held)}]}]})
    };
    let within = [("a", "1"), ("b", "3")];
    for (function, value) in [
        ("many", many("3", ["3", "1"], within)),
        ("pair", pair("3")),
        ("chosen", choice("3")),
    ] {
        invoke(function, Some(value)).unwrap_or_else(|refusal| panic!("3 ms admits: {refusal:?}"));
    }
    for (function, value, path) in [
        ("many", many("4", ["3", "1"], within), "/fields/1/value"),
        (
            "many",
            many("3", ["4", "1"], within),
            "/fields/2/value/elements/0",
        ),
        (
            "many",
            many("3", ["1", "4"], within),
            "/fields/2/value/elements/1",
        ),
        (
            "many",
            many("3", ["3", "1"], [("b", "4"), ("a", "1")]),
            "/fields/0/value/entries/0/value",
        ),
        ("pair", pair("4"), "/components/1"),
        ("chosen", choice("4"), "/components/0/fields/0/value"),
    ] {
        let refusal = invoke(function, Some(value)).expect_err("4 ms exceeds the max of 3 ms");
        let RunRefusal::Argument {
            position: 0,
            defect,
        } = refusal.as_ref()
        else {
            panic!("an argument refusal at position 0: {refusal:?}");
        };
        assert_eq!(
            (refusal.code(), defect.cause, defect.path.as_str()),
            (Code::InvalidRuntimeInput, "invalid-value", path)
        );
    }
}

/// FSpec FR-154 "Unit bounds": a constant a function body writes into a
/// bounded record field or tuple position refuses where it is written; the
/// bound itself, a constant that folds within it and a value that is not
/// constant check.
#[test]
#[trace("TC-1702", "FR-056-AC-74")]
fn a_constant_beyond_a_unit_bound_is_refused_where_a_body_writes_it() {
    let fixture_of = |function: &str| {
        bounded_record_fixture(&format!(
            "{function}\nfunction probe using v(): Boolean pure {{ true }}"
        ))
    };
    let check = |function: &str| {
        let fixture = fixture_of(function);
        run(crate::RunRequest::new(
            crate::CompileUnit {
                source: source(),
                package_name: "fixture".to_owned(),
                path: "bounded.native",
                bytes: fixture.source.as_bytes(),
            },
            &fixture.packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &call("probe", Vec::new()),
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &Cancel::new(),
        ))
    };
    let span = |written: &str| {
        format!("function f using v(): M::Span pure {{ M::Span {{ d: {written} }} }}")
    };
    let pair =
        |written: &str| format!("function f using v(): M::Pair pure {{ M::Pair(9, {written}) }}");
    let branch = |written: &str| {
        format!(
            "function f using v(c: Boolean): M::Span pure {{ \
             M::Span {{ d: if c then 1 ms else {written} }} }}"
        )
    };
    let set = |written: &str| {
        format!(
            "function f using v(x: M::Many): M::Many pure {{ \
             M::Many {{ s: set[1 ms, {written}], m: x.m }} }}"
        )
    };
    let some = |written: &str| {
        format!("function f using v(): M::Maybe pure {{ M::Maybe {{ p: Some({written}) }} }}")
    };
    let arm = |written: &str| {
        format!(
            "function f using v(c: M::Choice): M::Span pure {{ \
             M::Span {{ d: case c {{ Held(s): s.d; Empty: {written}; }} }} }}"
        )
    };
    let inside = |written: &str| {
        format!(
            "function f using v(c: Boolean): M::Span pure {{ \
             if c then M::Span {{ d: 1 ms }} else M::Span {{ d: {written} }} }}"
        )
    };

    for accepted in [
        span("3 ms"),
        span("4 ms - 2 ms"),
        pair("3 ms"),
        branch("3 ms"),
        set("3 ms"),
        some("3 ms"),
        arm("3 ms"),
        inside("3 ms"),
        "function f using v(x: M::Span): M::Span pure { M::Span { d: x.d } }".to_owned(),
        "function f using v(x: M::Span): M::Span pure { M::Span { d: x.d + 4 ms } }".to_owned(),
    ] {
        let outcome = check(&accepted);
        assert!(
            matches!(outcome, Ok(CallOutcome::Completed(_))),
            "{accepted}: {outcome:?}"
        );
    }
    // (function, the bounded member by hand from the fixture's records, the
    // text of the outermost constant, where FR-056-AC-74 puts the refusal).
    let refused_at = [
        (span("4 ms"), "Span/d", "4 ms"),
        (span("2 ms + 2 ms"), "Span/d", "2 ms + 2 ms"),
        (span("2 ms * 2"), "Span/d", "2 ms * 2"),
        (pair("4 ms"), "Pair/p1", "4 ms"),
        (branch("4 ms"), "Span/d", "4 ms"),
        (set("4 ms"), "Many/s", "4 ms"),
        (some("4 ms"), "Maybe/p", "4 ms"),
        (arm("4 ms"), "Span/d", "4 ms"),
        (inside("4 ms"), "Span/d", "4 ms"),
    ];
    for (refused, member, constant) in refused_at {
        let refusal = check(&refused).expect_err(&refused);
        let RunRefusal::Compile(compile) = *refusal else {
            panic!("{refused}: a constant beyond the bound refuses at checking: {refusal:?}");
        };
        assert_eq!(compile.code(), Code::IllTyped, "{refused}");
        assert_eq!(compile.cause(), Some("type-mismatch"), "{refused}");
        let named = format!("{compile:?}");
        for expected in [
            "UnitBound",
            "ix://acme/orders/Delay/max",
            "keyword: \"max\"",
            "bound: \"3\"",
        ] {
            assert!(named.contains(expected), "{refused}: {expected}: {named}");
        }
        // The member the bound is on: the slot written, not the function.
        let CompileRefusal::Check { refusals } = &*compile else {
            panic!("{refused}: a check refusal: {compile:?}");
        };
        let region = refusals.first_region();
        assert_eq!(refusals.len(), 1, "{refused}: one refusal: {refusals:?}");
        let fsl_semantics::check::CheckCause::UnitBound {
            member: bounded, ..
        } = &*refusals[0].cause
        else {
            panic!("{refused}: a unit-bound cause: {refusals:?}");
        };
        assert_eq!(
            bounded.node,
            format!("ix://acme/orders/{member}"),
            "{refused}: member"
        );
        // The site: the source text of the outermost constant expression.
        let region = region.as_ref().expect(&refused);
        let text = fixture_of(&refused).source;
        assert_eq!(
            &text.as_bytes()[region.start() as usize..region.end() as usize],
            constant.as_bytes(),
            "{refused}: the refusal lands at the constant"
        );
    }
}
