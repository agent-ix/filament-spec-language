// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference codec over packages the spine composes.

use crate::reference_codec::tests::Budget;
use crate::reference_codec::{ReferenceCodecError, ReferenceFailure};
use filament_exact::Cancel;
use fsl_eval::simulation::model::ModelKeyError;
use ix_trace_rs::trace;

/// Trace: FSpec-FR-181
#[trace("TC-471", "FR-120-AC-39")]
#[test]
#[trace("FR-940-AC-62")]
#[trace("FSpec-FR-181-AC-21")]
fn reference_catalog_genuine_config_version_source_and_admitted_roundtrip() {
    use crate::reference_codec::{reference_fixture, ReferenceCodec};
    use filament_checked::key::DeclarationKey;
    use filament_contract_model::NativeJoinBudget;
    use fsl_eval::model_subject::ModelInstance;
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PackageModelInput,
        PopulationUniverse,
    };
    use fsl_package::{
        BarePackage, BareSupply, EmitLimits, ReadEqualityRows, ReadIdentityRows, ReferenceCatalog,
        V2ReadLimits,
    };
    use fsl_semantics::library::LibraryName;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::dispatch::GeneralizationClosure;
    use fsl_semantics::model::intake::admit_unit;
    use fsl_semantics::model::normalize::EffectiveView;
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use fsl_semantics::model::observation::{
        admit_current_snapshot_with_views, admitted_population_document,
        declared_type_universe_for, DocumentRef, ObservationLimits,
    };
    use fsl_semantics::model::population::{
        admit_binding, AdmissionMeter, AdmissionOutcome, PopulationAdmissionLimits,
    };
    use serde_json::{json, Value};
    use std::collections::BTreeMap;

    let mut document: Value = serde_json::from_str(reference_fixture::DOMAIN_PACKAGE).unwrap();
    // Keep creation finite while exercising the genuine operation/frame
    // path: an absent universe member becomes an admitted later object.
    let mut bounded = false;
    for declaration in document["types"].as_array_mut().unwrap() {
        if declaration["identity"]
            .as_str()
            .is_some_and(|id| id.ends_with("/VersionNumber"))
        {
            for constraint in declaration["constraints"].as_array_mut().unwrap() {
                if constraint["keyword"] == "max" {
                    constraint["operands"]["value"] = json!("2");
                    bounded = true;
                }
            }
        }
        if let Some(operations) = declaration
            .get_mut("operations")
            .and_then(Value::as_array_mut)
        {
            for operation in operations {
                operation["frame"]["creates"] = json!([format!(
                    "ix://{}/ConfigVersion",
                    reference_fixture::PACKAGE_IDENTITY
                )]);
            }
        }
    }
    assert!(
        bounded,
        "the real fixture's existing upper-bound owner is changed"
    );
    let population = document["populations"][0]["identity"]
        .as_str()
        .unwrap()
        .to_owned();
    let other_population = format!("{population}-second");
    let mut second = document["populations"][0].clone();
    second["identity"] = json!(other_population);
    second["displayName"] = json!(other_population);
    second["origin"]["generated"]["generatorIdentity"] = json!(other_population);
    second["origin"]["generated"]["inputIdentities"] = json!([other_population]);
    document["populations"].as_array_mut().unwrap().push(second);
    let bytes = serde_json::to_vec(&document).unwrap();
    let packages = fsl_model_intake::package_input([bytes.as_slice()])
        .expect("real ConfigVersion model admission");
    let source = fsl_foundation::SourceIdentity::new("test", "reference-catalog-config-version");
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
        reference_fixture::PACKAGE_IDENTITY
    );
    let limits = crate::spine::SpineLimits::default();
    let cancel = Cancel::new();
    let parsed = crate::spine::parse(
        &crate::spine::ParseRequest {
            source: &source,
            path: "reference.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("real source parsing")
    .into_value();
    let models = admit_unit(&parsed.unit().selections().models, &packages, limits.model)
        .expect("real model-stage identities and retained rows");
    let compiled = crate::spine::compose(
        source,
        "reference.native",
        text.as_bytes(),
        &packages,
        &crate::spine::DependencyInput::default(),
        limits,
    )
    .expect("real source checking and S4 link");
    let checked = &compiled.package;
    let type_key = DeclarationKey {
        package: reference_fixture::PACKAGE_IDENTITY.to_owned(),
        node: format!("ix://{}/ConfigVersion", reference_fixture::PACKAGE_IDENTITY),
    };
    let selected = DocumentRef {
        authority: "test".to_owned(),
        identity: "reference-initial".to_owned(),
    };
    let object_key = "雪🙂ab";
    let objects = json!([
        {"key": "a", "type": type_key.node, "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}},
        {"key": object_key, "type": type_key.node, "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}}
    ]);
    let snapshot = json!({"format": "filament.state.snapshot/v1", "identity": {"authority": selected.authority, "identity": selected.identity}, "observation": "current", "anchor": {"kind": "initialization", "name": "start"}, "model": {"identity": reference_fixture::PACKAGE_IDENTITY}, "populations": [
        {"population": population, "complete": true, "objects": objects},
        {"population": other_population, "complete": true, "objects": []}
    ]});
    let provisions = BTreeMap::from([(selected.clone(), serde_json::to_vec(&snapshot).unwrap())]);
    let universes = || {
        vec![
            PopulationUniverse {
                population: DeclarationKey {
                    package: type_key.package.clone(),
                    node: population.clone(),
                },
                keys: vec!["a".to_owned(), object_key.to_owned(), "created".to_owned()],
            },
            PopulationUniverse {
                population: DeclarationKey {
                    package: type_key.package.clone(),
                    node: other_population.clone(),
                },
                // This runtime's second population is empty. Its genuine
                // alternate snapshot below still supplies the adverse
                // population binding, without adding irrelevant creation
                // combinations to the finite transition universe.
                keys: Vec::new(),
            },
        ]
    };
    fn request<'a>(
        input: ModelCheckInput<'a>,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
        initial: DocumentRef,
        universes: Vec<PopulationUniverse>,
    ) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input,
            packages,
            normalization: ModelNormalizationLimits::default(),
            snapshots,
            initial: vec![initial],
            universes,
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 10000,
            },
            meter: crate::spine::default_accounting(1_000_000),
            emit: EmitLimits::new(16_777_216),
        }
    }
    let system = ModelSystem::new(request(
        ModelCheckInput::source(checked),
        &packages,
        &provisions,
        selected.clone(),
        universes(),
    ))
    .expect("actual source model system");
    let emission = fsl_package::emit(
        checked,
        &fsl_package::EmitRequest::original(EmitLimits::new(16_777_216)),
    )
    .expect("genuine source emission");
    let read = fsl_package::read_evaluation_emission(
        checked,
        &emission,
        LibraryName::new(checked.checked().package_name().to_owned()).unwrap(),
        &packages,
        V2ReadLimits::bounded(16_777_216),
        EmitLimits::new(16_777_216),
        fsl_package::SourceWitnessSupplier::new(&emission),
    );
    let read = read.expect("source emission and strict package admission");
    let mut joins = NativeJoinBudget::new(10_000_000, 10_000_000);
    let source_catalog = ReferenceCatalog::from_source(&read, system.reference_model(), &mut joins)
        .expect("source-authenticated catalog");
    let codec =
        ReferenceCodec::new(&source_catalog, &system).expect("actual runtime owner binding");
    let native = system
        .object_reference(&type_key, object_key)
        .expect("genuine native object reference");
    let mut budget = Budget::new(16_000_000, 16_000_000);
    let wire = codec
        .encode_reference(&native, &mut budget, &cancel, 64)
        .unwrap();
    assert!(matches!(
        codec.restore_reference(&wire, &mut budget, &cancel, 64),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::MissingObservation,
            pointer,
        }) if pointer == "/identity"
    ));
    let observation = system
        .observe(
            system
                .initial_states()
                .expect("the fixture native initial domain constructs")[0]
                .state(),
        )
        .unwrap();
    let codec = codec.with_observation(&observation).unwrap();
    use fsl_eval::simulation::TransitionSystem;
    let check_created = |identity_codec: &ReferenceCodec<'_, '_, '_>, runtime: &ModelSystem<'_>| {
        let native = runtime
            .object_reference(&type_key, "created")
            .expect("declared universe permits the future key");
        let mut budget = Budget::new(16_000_000, 16_000_000);
        let wire = identity_codec
            .encode_reference(&native, &mut budget, &cancel, 64)
            .unwrap();
        let initial = runtime
            .try_initial()
            .expect("the fixture native initial domain constructs");
        let before = runtime.observe(initial[0].state()).unwrap();
        let before_codec = ReferenceCodec::new(identity_codec.catalog, runtime)
            .unwrap()
            .with_observation(&before)
            .unwrap();
        assert!(matches!(
            before_codec.restore_reference(&wire, &mut budget, &cancel, 64),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::UnknownObject,
                ..
            })
        ));
        let after = runtime
            .successors(&initial[0])
            .expect("finite genuine creation frame expands")
            .successors
            .into_iter()
            .map(|(_, state)| state)
            .find(|state| {
                state.state().populations[&DeclarationKey {
                    package: type_key.package.clone(),
                    node: population.clone(),
                }]
                    .contains_key("created")
            })
            .expect("the actual operation creates the key in a later state");
        let after = runtime.observe(after.state()).unwrap();
        let after_codec = ReferenceCodec::new(identity_codec.catalog, runtime)
            .unwrap()
            .with_observation(&after)
            .unwrap();
        assert_eq!(
            after_codec
                .restore_reference(&wire, &mut budget, &cancel, 64)
                .unwrap(),
            native
        );
        assert!(
            matches!(
                before_codec.restore_reference(&wire, &mut budget, &cancel, 64),
                Err(ReferenceCodecError::Refused {
                    reason: ReferenceFailure::UnknownObject,
                    ..
                })
            ),
            "later membership does not leak into the earlier observation"
        );
    };
    check_created(&codec, &system);

    let absent = system
        .object_reference(&type_key, "absent-from-snapshot")
        .unwrap();
    let absent_wire = codec
        .encode_reference(&absent, &mut budget, &cancel, 64)
        .unwrap();
    assert!(matches!(
        codec.restore_reference(&absent_wire, &mut budget, &cancel, 64),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::UnknownObject,
            pointer,
        }) if pointer == "/identity"
    ));
    assert_eq!(wire["identity"], "e99baaf09f99826162");
    assert_eq!(
        wire["object_type"],
        json!({"owner_effective_type": null, "original": {
            "package": reference_fixture::PACKAGE_IDENTITY,
            "node": "ix://example/config-version/ConfigVersion"
        }})
    );
    assert_eq!(
        codec
            .restore_reference(&wire, &mut budget, &cancel, 64)
            .unwrap(),
        native
    );
    let universe = declared_type_universe_for(
        checked.checker_record().model_inputs(),
        &packages,
        limits.model,
        &type_key,
    )
    .unwrap()
    .unwrap()
    .1;
    assert_eq!(native.universe(), &universe);
    let initial = system
        .reference_model()
        .admit_initial(&provisions, &selected, ObservationLimits::default())
        .unwrap()
        .0;
    let before = system.state_key_of(&initial).unwrap().0;
    let native_json: Value = serde_json::from_str(
        &fsl_eval::simulation::model::reference_canonical_text(&native).unwrap(),
    )
    .unwrap();
    let nested = json!({"type": "option", "value": {"type": "tuple", "name": "Carrier", "components": [native_json]}});
    let encoded = codec
        .encode_value(&nested, &mut budget, &cancel, 64)
        .unwrap();
    assert_eq!(
        codec
            .restore_value(&encoded, &mut budget, &cancel, 64)
            .unwrap(),
        nested
    );
    let operation_node = document["types"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|ty| ty["operations"].as_array().into_iter().flatten())
        .find(|operation| operation["name"] == "attemptUpdate")
        .unwrap()["identity"]
        .as_str()
        .unwrap()
        .to_owned();
    let operation = fsl_eval::simulation::model::operation_identity_text(&DeclarationKey {
        package: type_key.package.clone(),
        node: operation_node,
    })
    .unwrap();
    let transition = filament_semantic_value::model_transition::ModelTransition::new(
        operation,
        Some(fsl_eval::simulation::model::reference_canonical_text(&native).unwrap()),
        vec![canonical_text_for_test(&nested)],
        filament_canonical::Limits::new(100000),
    )
    .unwrap();
    let encoded = codec
        .encode_transition(&transition, &mut budget, &cancel, 64)
        .unwrap();
    // FR-120-AC-40: the codec writes the operation node URI.
    assert_eq!(
        encoded["operation"],
        "ix://example/config-version/ConfigVersion/attemptUpdate"
    );
    assert_eq!(
        codec
            .restore_transition(
                &encoded,
                &mut budget,
                &cancel,
                64,
                filament_canonical::Limits::new(100000)
            )
            .unwrap(),
        transition
    );
    // FR-120-AC-40: the codec writes the name identity `"tick"` as the
    // bare name and reads it back as that identity.
    let named = filament_semantic_value::model_transition::ModelTransition::new(
        r#""tick""#.to_owned(),
        None,
        Vec::new(),
        filament_canonical::Limits::new(100000),
    )
    .unwrap();
    let named_wire = codec
        .encode_transition(&named, &mut budget, &cancel, 64)
        .unwrap();
    assert_eq!(named_wire["operation"], "tick");
    assert_eq!(
        codec
            .restore_transition(
                &named_wire,
                &mut budget,
                &cancel,
                64,
                filament_canonical::Limits::new(100000)
            )
            .unwrap(),
        named
    );
    // FR-120-AC-39: a literal spelling is a name, and no other member than
    // a string is read, an object among them.
    let mut restore_written = |operation: Value| {
        let mut written = encoded.clone();
        written["operation"] = operation;
        codec.restore_transition(
            &written,
            &mut budget,
            &cancel,
            64,
            filament_canonical::Limits::new(100000),
        )
    };
    for name in ["tick", "true", "false", "null", "1", "[1]"] {
        assert_eq!(
            restore_written(json!(name)).unwrap().operation(),
            format!("\"{name}\"")
        );
    }
    // FR-120-AC-40: the codec of a model owns its package, so a URI no
    // operation of the package has is refused.
    assert!(matches!(
        restore_written(json!("ix://a/b/C/d")),
        Err(crate::reference_codec::ReferenceCodecError::Refused {
            reason: crate::reference_codec::ReferenceFailure::MalformedWire,
            ..
        })
    ));
    for other in [
        json!({"name": "tick"}),
        json!(""),
        json!(r#""""#),
        json!(true),
        json!(1),
        json!([1]),
        json!(null),
    ] {
        assert!(matches!(
            restore_written(other),
            Err(crate::reference_codec::ReferenceCodecError::Refused {
                reason: crate::reference_codec::ReferenceFailure::MalformedWire,
                ..
            })
        ));
    }
    // FR-120-AC-39: the restore reads the whole closed transition.
    for (member, replacement) in [
        ("receiver", None),
        ("arguments", None),
        ("receiver", Some(json!(1))),
        ("receiver", Some(json!("c1"))),
    ] {
        let mut written = encoded.clone();
        let members = written.as_object_mut().expect("an object");
        match &replacement {
            Some(replacement) => members.insert(member.to_owned(), replacement.clone()),
            None => members.remove(member),
        };
        let refused = codec.restore_transition(
            &written,
            &mut budget,
            &cancel,
            64,
            filament_canonical::Limits::new(100000),
        );
        assert!(
            matches!(
                refused,
                Err(crate::reference_codec::ReferenceCodecError::Refused {
                    reason: crate::reference_codec::ReferenceFailure::MalformedWire,
                    ..
                })
            ),
            "{member} {replacement:?}"
        );
    }
    assert_eq!(system.state_key_of(&initial).unwrap().0, before);
    let (environment, _, views) = admit_current_snapshot_with_views(
        checked.checker_record().model_inputs(),
        checked.checked().scope().types(),
        &packages,
        limits.model,
        &provisions,
        &selected,
        ObservationLimits::default(),
    )
    .expect("genuine admitted population bindings");
    let selection = ModelInstance {
        population: DeclarationKey {
            package: type_key.package.clone(),
            node: population.clone(),
        },
        key: object_key.to_owned(),
    };
    let bind = |environment: &ObjectEnvironment, views: &[EffectiveView], population: &str| {
        let key = DeclarationKey {
            package: type_key.package.clone(),
            node: population.to_owned(),
        };
        let view = views
            .iter()
            .find(|view| view.population(&key).is_some())
            .expect("the admitted snapshot retains its population view");
        let document = admitted_population_document(
            view,
            checked.checked().scope().types(),
            environment,
            &fsl_semantics::model::key::PopulationKey::decode(population.to_owned()),
            &["a", object_key],
        )
        .expect("population facts come from the admitted snapshot");
        let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::default());
        match admit_binding(
            view,
            &document,
            &key,
            GeneralizationClosure::Closed,
            None,
            &mut admission,
        ) {
            AdmissionOutcome::Admitted(binding) => binding,
            other => panic!("the actual snapshot population binds: {other:?}"),
        }
    };
    let binding = bind(&environment, &views, &population);
    let alternate_ref = DocumentRef {
        authority: selected.authority.clone(),
        identity: "reference-alternate".to_owned(),
    };
    let mut alternate = snapshot.clone();
    alternate["identity"]["identity"] = json!(alternate_ref.identity);
    alternate["populations"][0]["objects"] = json!([]);
    alternate["populations"][1]["objects"] = objects;
    let alternate_provisions = BTreeMap::from([(
        alternate_ref.clone(),
        serde_json::to_vec(&alternate).unwrap(),
    )]);
    let (alternate_environment, _, alternate_views) = admit_current_snapshot_with_views(
        checked.checker_record().model_inputs(),
        checked.checked().scope().types(),
        &packages,
        limits.model,
        &alternate_provisions,
        &alternate_ref,
        ObservationLimits::default(),
    )
    .expect("other population's genuine snapshot admission");
    let other_binding = bind(&alternate_environment, &alternate_views, &other_population);
    assert_eq!(binding.universe(), other_binding.universe());
    // A genuine binding from another admitted snapshot is not evidence
    // that this consuming observation contains the same object there.
    let other_selection = ModelInstance {
        population: DeclarationKey {
            package: type_key.package.clone(),
            node: other_population.clone(),
        },
        key: object_key.to_owned(),
    };
    assert!(matches!(
        codec.restore_over_binding(
            &wire,
            Some(&other_selection),
            &other_binding,
            &mut budget,
            &cancel,
            64
        ),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::WrongPopulation,
            ..
        })
    ));
    assert_eq!(
        codec
            .restore_over_binding(&wire, Some(&selection), &binding, &mut budget, &cancel, 64)
            .unwrap(),
        selection
    );
    assert!(matches!(
        codec.restore_over_binding(&wire, None, &binding, &mut budget, &cancel, 64),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::MissingPopulation,
            ..
        })
    ));
    assert!(matches!(
        codec.restore_over_binding(
            &wire,
            Some(&selection),
            &other_binding,
            &mut budget,
            &cancel,
            64
        ),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::WrongPopulation,
            ..
        })
    ));
    let identities = fsl_package::identity_rows(&emission, read.admitted(), &mut joins)
        .expect("actual emitted identity witness");
    let equality = fsl_package::equality_witness(&emission, read.admitted(), &mut joins)
        .expect("actual emitted equality witness");
    let identity_bytes = identities.to_bytes(read.admitted()).unwrap();
    let equality_bytes = equality.to_bytes(read.admitted()).unwrap();
    let identities = ReadIdentityRows::read(&identity_bytes, read.admitted(), &mut joins)
        .expect("the genuine identity bytes authenticate against their admitted owner");
    let equality = ReadEqualityRows::read(&equality_bytes, read.admitted())
        .expect("the genuine equality bytes authenticate against their admitted owner");
    let bare = BarePackage::new(read.admitted())
        .with_canonical_bytes(read.canonical_bytes())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut joins,
        )
        .expect("the actual emitted supply joins on the same finite native budget");
    let package_input = PackageModelInput::of(&bare, &packages, limits.model)
        .expect("real admitted package model input");
    let package_system = ModelSystem::new(request(
        package_input.input(),
        &packages,
        &provisions,
        selected.clone(),
        universes(),
    ))
    .expect("actual admitted-route system");
    let admitted_catalog = ReferenceCatalog::from_admitted(
        read.admitted(),
        &models,
        package_system.reference_model(),
        &mut joins,
    )
    .expect("model-stage authenticated admitted catalog");
    let package_observation = package_system
        .observe(
            package_system
                .initial_states()
                .expect("the fixture native initial domain constructs")[0]
                .state(),
        )
        .unwrap();
    assert!(matches!(
        ReferenceCodec::new(&source_catalog, &system)
            .unwrap()
            .with_observation(&package_observation),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::ForeignObservation,
            ..
        })
    ));
    let admitted_codec = ReferenceCodec::new(&admitted_catalog, &package_system)
        .unwrap()
        .with_observation(&package_observation)
        .unwrap();
    check_created(&admitted_codec, &package_system);
    assert_eq!(
        admitted_codec
            .encode_reference(&native, &mut budget, &cancel, 64)
            .unwrap(),
        wire
    );
    assert_eq!(
        admitted_codec
            .restore_reference(&wire, &mut budget, &cancel, 64)
            .unwrap(),
        native
    );
    assert!(matches!(
        admitted_codec.restore_reference(&absent_wire, &mut budget, &cancel, 64),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::UnknownObject,
            pointer,
        }) if pointer == "/identity"
    ));
    assert!(matches!(
        ReferenceCodec::new(&admitted_catalog, &system),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::ForeignCatalog,
            ..
        })
    ));
}

fn canonical_text_for_test(value: &serde_json::Value) -> String {
    String::from_utf8(
        filament_canonical::to_vec(value, filament_canonical::Limits::new(100000)).unwrap(),
    )
    .unwrap()
}

pub(crate) fn with_carrier_codec(
    check: impl FnOnce(&crate::reference_codec::ReferenceCodec<'_, '_, '_>),
) {
    use fsl_model_intake::package_input;
    use fsl_semantics::model::observation::{
        admit_current_snapshot, DocumentRef, ObservationLimits,
    };
    use serde_json::json;

    let packages = fsl_model_intake::package_input([
        crate::reference_codec::reference_fixture::DOMAIN_PACKAGE.as_bytes(),
    ])
    .expect("fixture model package");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
        crate::reference_codec::reference_fixture::PACKAGE_IDENTITY
    );
    let limits = crate::spine::SpineLimits::default();
    let compiled = crate::spine::compose(
        fsl_foundation::SourceIdentity::new("test", "carrier-resources"),
        "carrier-resources.native",
        source.as_bytes(),
        &packages,
        &crate::spine::DependencyInput::default(),
        limits,
    )
    .expect("checked native model and function");
    let selected = DocumentRef {
        authority: "test".to_owned(),
        identity: "carrier-current".to_owned(),
    };
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": selected.authority, "identity": selected.identity},
        "observation": "current", "anchor": {"kind": "handler", "name": "read"},
        "model": {"identity": crate::reference_codec::reference_fixture::PACKAGE_IDENTITY},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "carrier",
                "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}}]}]
    });
    let provisions = std::collections::BTreeMap::from([(
        selected.clone(),
        serde_json::to_vec(&snapshot).unwrap(),
    )]);
    let checked = &compiled.package;
    let models = compiled.models.selected_models();
    let (objects, _) = admit_current_snapshot(
        checked.checker_record().model_inputs(),
        checked.checked().scope().types(),
        &packages,
        limits.model,
        &provisions,
        &selected,
        ObservationLimits::default(),
    )
    .expect("authentic call object environment");
    let mut joins = Budget::new(1_000_000, 1_000_000);
    let catalog = fsl_package::ReferenceCatalog::from_checked_call(checked, models, &mut joins)
        .expect("authentic checked-call catalog");
    let codec = crate::reference_codec::ReferenceCodec::for_checked_call(
        &catalog, checked, models, &objects,
    )
    .expect("catalog and environment agree");
    check(&codec);
}

#[trace("FSpec-FR-181-AC-21", "FR-741-AC-7", "FR-286-AC-41")]
#[test]
fn every_reference_purpose_preserves_the_effective_declaration_and_exact_identity() {
    use crate::reference_codec::ReferencePurpose;
    use serde_json::json;

    let provider: serde_json::Value = serde_json::from_slice(
        filament_specification::published_file("proposals/backend-provider-v1/schema.json")
            .expect("published backend-provider schema"),
    )
    .unwrap();
    let package: serde_json::Value = serde_json::from_slice(
        filament_specification::published_file("proposals/checked-package-v2/schema.json")
            .expect("published checked-package schema"),
    )
    .unwrap();
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document("urn:filament:backend-provider:v1".to_owned(), provider)
        .with_document("urn:filament:checked-package:v2".to_owned(), package)
        .compile(&json!({"$ref": "urn:filament:backend-provider:v1#/$defs/TypedValue"}))
        .unwrap();
    with_carrier_codec(|codec| {
        let native = json!({"type": "reference", "identity": "carrier",
            "universe": {"package": crate::reference_codec::reference_fixture::PACKAGE_IDENTITY,
                "path": ["model", "object_type", "ix://example/config-version/ConfigVersion"],
                "ordinal": 0},
            "object_type": {"owner_effective_type": null, "original": {
                "package": crate::reference_codec::reference_fixture::PACKAGE_IDENTITY,
                "node": "ix://example/config-version/ConfigVersion"}}});
        for (name, purpose, hex_input, native_output) in [
            ("encode", ReferencePurpose::Encode, false, false),
            (
                "encode native wire",
                ReferencePurpose::EncodeWire,
                true,
                false,
            ),
            ("restore", ReferencePurpose::Restore, true, true),
            (
                "inspect backend",
                ReferencePurpose::InspectBackend,
                true,
                false,
            ),
        ] {
            for (text, hex) in [
                ("carrier", "63617272696572"),
                ("雪🙂ab", "e99baaf09f99826162"),
                ("6162", "36313632"),
            ] {
                let mut input = native.clone();
                input["identity"] = json!(if hex_input { hex } else { text });
                let mut expected = native.clone();
                expected["identity"] = json!(if native_output { text } else { hex });
                let cancel = Cancel::new();
                let mut budget = Budget::new(16_000_000, 16_000_000);
                let mut scope = codec.scope(
                    &mut budget,
                    &cancel,
                    64,
                    filament_canonical::Limits::new(1_000_000),
                );
                let actual = codec
                    .reference_for(&input, purpose, &mut scope.scope)
                    .unwrap();
                assert_eq!(actual, expected, "{name}: {text}");
                if !native_output {
                    assert!(schema.is_valid(&actual), "{name}: {actual}");
                }
            }
        }
        let crate::reference_codec::ReferenceRuntime::Call(objects) = &codec.runtime else {
            panic!("genuine checked-call environment");
        };
        let mut wire = native;
        wire["identity"] = json!("63617272696572");
        let mut budget = Budget::new(16_000_000, 16_000_000);
        let restored = codec
            .restore_reference(&wire, &mut budget, &Cancel::new(), 64)
            .unwrap();
        assert_eq!(
            &restored,
            &objects.references()[0],
            "native owner identity is preserved"
        );
    });
}

#[trace("FSpec-FR-181-AC-21", "FR-741-AC-7", "FR-286-AC-41")]
#[test]
fn every_reference_purpose_refuses_wrong_effective_identity_universe_and_resources() {
    use crate::reference_codec::ReferencePurpose;
    use filament_exact::CancelCause;
    use serde_json::json;

    with_carrier_codec(|codec| {
        let effective = json!({"owner_effective_type": null, "original": {
            "package": crate::reference_codec::reference_fixture::PACKAGE_IDENTITY,
            "node": "ix://example/config-version/ConfigVersion"}});
        let universe = json!({"package": crate::reference_codec::reference_fixture::PACKAGE_IDENTITY,
            "path": ["model", "object_type", "ix://example/config-version/ConfigVersion"],
            "ordinal": 0});
        for (name, purpose, identity) in [
            ("encode", ReferencePurpose::Encode, "carrier"),
            (
                "encode native wire",
                ReferencePurpose::EncodeWire,
                "63617272696572",
            ),
            ("restore", ReferencePurpose::Restore, "63617272696572"),
            (
                "inspect backend",
                ReferencePurpose::InspectBackend,
                "63617272696572",
            ),
        ] {
            let valid = json!({"type": "reference", "identity": identity,
                "universe": universe, "object_type": effective});
            let mut unknown = effective.clone();
            unknown["original"]["node"] = json!("ix://example/config-version/Unknown");
            let mut foreign_package = effective.clone();
            foreign_package["original"]["package"] = json!("foreign");
            let mut foreign_owner = effective.clone();
            foreign_owner["owner_effective_type"] = effective.clone();
            for (case, replacement, reason) in [
                (
                    "obsolete node",
                    universe.clone(),
                    ReferenceFailure::MalformedWire,
                ),
                (
                    "missing original",
                    json!({"owner_effective_type": null}),
                    ReferenceFailure::MalformedWire,
                ),
                (
                    "unknown member",
                    json!({"original": effective["original"], "owner_effective_type": null, "extra": null}),
                    ReferenceFailure::MalformedWire,
                ),
                (
                    "unknown original member",
                    json!({"original": {"package": "example/config-version", "node": "ix://example/config-version/ConfigVersion", "extra": null}, "owner_effective_type": null}),
                    ReferenceFailure::MalformedWire,
                ),
                (
                    "empty node",
                    json!({"original": {"package": "example/config-version", "node": ""}, "owner_effective_type": null}),
                    ReferenceFailure::MalformedWire,
                ),
                (
                    "malformed owner",
                    json!({"original": effective["original"], "owner_effective_type": 1}),
                    ReferenceFailure::MalformedWire,
                ),
                (
                    "unknown declaration",
                    unknown,
                    ReferenceFailure::UnknownDeclaration,
                ),
                (
                    "foreign package",
                    foreign_package,
                    ReferenceFailure::UnknownDeclaration,
                ),
                (
                    "foreign effective owner",
                    foreign_owner,
                    ReferenceFailure::UnknownDeclaration,
                ),
            ] {
                let mut input = valid.clone();
                input["object_type"] = replacement;
                let cancel = Cancel::new();
                let mut budget = Budget::new(16_000_000, 16_000_000);
                let mut scope = codec.scope(
                    &mut budget,
                    &cancel,
                    64,
                    filament_canonical::Limits::new(1_000_000),
                );
                let error = codec
                    .reference_for(&input, purpose, &mut scope.scope)
                    .unwrap_err();
                assert_eq!(
                    error,
                    ReferenceCodecError::Refused {
                        reason,
                        pointer: "/object_type".to_owned()
                    },
                    "{name}: {case}"
                );
            }
            for (member, replacement, reason) in [
                (
                    "universe",
                    json!({"package": "foreign", "path": ["other"], "ordinal": 0}),
                    ReferenceFailure::IncompatibleUniverse,
                ),
                (
                    "universe",
                    effective.clone(),
                    ReferenceFailure::MalformedWire,
                ),
                ("identity", json!(""), ReferenceFailure::InvalidIdentity),
                ("identity", json!(1), ReferenceFailure::MalformedWire),
            ] {
                let mut input = valid.clone();
                input[member] = replacement;
                let cancel = Cancel::new();
                let mut budget = Budget::new(16_000_000, 16_000_000);
                let mut scope = codec.scope(
                    &mut budget,
                    &cancel,
                    64,
                    filament_canonical::Limits::new(1_000_000),
                );
                assert_eq!(
                    codec
                        .reference_for(&input, purpose, &mut scope.scope)
                        .unwrap_err(),
                    ReferenceCodecError::Refused {
                        reason,
                        pointer: format!("/{member}")
                    },
                    "{name}: {member}"
                );
            }
            for (storage, work) in [(0, 16_000_000), (16_000_000, 0)] {
                let cancel = Cancel::new();
                let mut budget = Budget::new(storage, work);
                let mut scope = codec.scope(
                    &mut budget,
                    &cancel,
                    64,
                    filament_canonical::Limits::new(1_000_000),
                );
                assert!(
                    matches!(
                        codec.reference_for(&valid, purpose, &mut scope.scope),
                        Err(ReferenceCodecError::Key {
                            source: ModelKeyError::Denied,
                            ..
                        })
                    ),
                    "{name}"
                );
            }
            let cancel = Cancel::new();
            cancel.cancel(CancelCause::Deadline);
            let mut budget = Budget::new(16_000_000, 16_000_000);
            let mut scope = codec.scope(
                &mut budget,
                &cancel,
                64,
                filament_canonical::Limits::new(1_000_000),
            );
            assert!(
                matches!(
                    codec.reference_for(&valid, purpose, &mut scope.scope),
                    Err(ReferenceCodecError::Key {
                        source: ModelKeyError::Cancelled(CancelCause::Deadline),
                        ..
                    })
                ),
                "{name}"
            );
        }
    });
}

#[trace("FR-940-AC-61", "FR-940-AC-62", "FR-628-AC-4", "FSpec-FR-181-AC-21")]
#[test]
fn source_object_catalogs_borrow_genuine_rows_on_checked_and_admitted_routes() {
    use crate::reference_codec::ReferenceCodec;
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PackageModelInput,
        PopulationUniverse,
    };
    use fsl_package::{
        BarePackage, BareSupply, EmitLimits, ReadEqualityRows, ReadIdentityRows, ReferenceCatalog,
        ReferenceCatalogError, V2ReadLimits,
    };
    use fsl_semantics::model::accounting::{
        ModelNormalizationLimits, NormalizationChargePoint, NormalizationLimitKind,
    };
    use fsl_semantics::model::domain_package::DomainPackageRecord;
    use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, ObservationLimits};
    use serde_json::json;

    let packages = fsl_model_intake::package_input(std::iter::empty::<&[u8]>()).unwrap();
    let text = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nobject Base { population bases; }\nobject Derived extends Base {}\nfunction keep using v(x: Derived): Derived pure { x }\n";
    let compile = |text: &str| {
        crate::spine::compose_in_mode(
            fsl_foundation::SourceIdentity::new("test", "source-catalog"),
            "source.native",
            text.as_bytes(),
            &packages,
            &crate::spine::DependencyInput::default(),
            crate::spine::SpineLimits::default(),
            crate::spine::ComposeModes {
                check_mode: Some(filament_semantic_value::checking::CheckMode::Linked),
                function_modes: &std::collections::BTreeMap::new(),
            },
        )
        .unwrap()
    };
    let compiled = compile(text);
    let checked = &compiled.package;
    let source = &checked.checker_record().source_packages()[0];
    let population = source
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::Population(population) => Some(population.key.clone()),
            _ => None,
        })
        .unwrap();
    let derived = source
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::ObjectType(object) if object.key.node.ends_with("/Derived") => {
                Some(object.key.clone())
            }
            _ => None,
        })
        .unwrap();
    let selected = DocumentRef {
        authority: "test".into(),
        identity: "source-current".into(),
    };
    let snapshot = json!({"format": "filament.state.snapshot/v1",
        "identity": {"authority": selected.authority, "identity": selected.identity},
        "observation": "current",
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "bases", "complete": true,
            "objects": [{"key": "c", "type": "Derived", "fields": {}}]}]});
    let provisions = std::collections::BTreeMap::from([(
        selected.clone(),
        serde_json::to_vec(&snapshot).unwrap(),
    )]);
    fn request<'a>(
        input: ModelCheckInput<'a>,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        snapshots: &'a DocumentProvision,
        initial: Vec<DocumentRef>,
        universes: Vec<PopulationUniverse>,
    ) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input,
            packages,
            normalization: ModelNormalizationLimits::default(),
            snapshots,
            initial,
            universes,
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 10000,
            },
            meter: crate::spine::default_accounting(1_000_000),
            emit: EmitLimits::new(16_777_216),
        }
    }
    let system = ModelSystem::new(request(
        ModelCheckInput::source(checked),
        &packages,
        &provisions,
        vec![selected],
        vec![PopulationUniverse {
            population,
            keys: vec!["c".into()],
        }],
    ))
    .unwrap();
    let owner = system
        .reference_normalized_models()
        .iter()
        .find(|owner| owner.view().model_selection().identity == source.model_selection.identity)
        .unwrap();
    let before = owner.consumed(NormalizationLimitKind::WorkUnits);
    let mut joins = fsl_package::NativeJoinBudget::new(10_000_000, 10_000_000);
    let catalog =
        ReferenceCatalog::from_checked_model(checked, system.reference_model(), &mut joins)
            .unwrap();
    assert!(owner.consumed(NormalizationLimitKind::WorkUnits) > before);
    let declaration = catalog
        .declarations()
        .iter()
        .find(|declaration| declaration.key() == &derived)
        .unwrap();
    let original = owner
        .exact_declaration_rows()
        .iter()
        .find(|row| row.original_identity.as_ref() == derived.node)
        .unwrap();
    assert!(
        std::ptr::eq(declaration.node(), &original.structural_node),
        "borrow the original producer row"
    );
    assert!(std::ptr::eq(
        declaration.normalization_owner().unwrap(),
        owner
    ));
    let native = system.object_reference(&derived, "c").unwrap();
    let cancel = Cancel::new();
    let observation = system
        .observe(
            system
                .initial_states()
                .expect("the initial states construct")[0]
                .state(),
        )
        .unwrap();
    let codec = ReferenceCodec::new(&catalog, &system)
        .unwrap()
        .with_observation(&observation)
        .unwrap();
    let mut budget = Budget::new(16_000_000, 16_000_000);
    let wire = codec
        .encode_reference(&native, &mut budget, &cancel, 64)
        .unwrap();
    assert_eq!(
        wire["object_type"],
        json!({"original": {"package": derived.package, "node": derived.node}, "owner_effective_type": null})
    );
    assert_eq!(
        codec
            .restore_reference(&wire, &mut budget, &cancel, 64)
            .unwrap(),
        native
    );

    let foreign = compile(&text.replace("Derived", "Other"));
    let foreign_catalog = ReferenceCatalog::from_checked_model(
        &foreign.package,
        system.reference_model(),
        &mut joins,
    )
    .unwrap();
    assert!(
        foreign_catalog
            .declarations()
            .iter()
            .all(|declaration| declaration.key() != &derived),
        "an unrelated checked source grants no Derived declaration"
    );
    assert!(matches!(
        ReferenceCodec::new(&foreign_catalog, &system),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::ForeignCatalog,
            ..
        })
    ));
    let mut denied = fsl_package::NativeJoinBudget::new(10_000_000, 0);
    assert!(matches!(
        ReferenceCatalog::from_checked_model(checked, system.reference_model(), &mut denied),
        Err(ReferenceCatalogError::Denied(_))
    ));

    let emission = fsl_package::emit(
        checked,
        &fsl_package::EmitRequest::original(EmitLimits::new(16_777_216)),
    )
    .unwrap();
    let read = fsl_package::read_evaluation_emission(
        checked,
        &emission,
        fsl_semantics::library::LibraryName::new(checked.checked().package_name().to_owned())
            .unwrap(),
        &packages,
        V2ReadLimits::bounded(16_777_216),
        EmitLimits::new(16_777_216),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .unwrap();
    let identities = fsl_package::identity_rows(&emission, read.admitted(), &mut joins).unwrap();
    let equality = fsl_package::equality_witness(&emission, read.admitted(), &mut joins).unwrap();
    let identity_bytes = identities.to_bytes(read.admitted()).unwrap();
    let equality_bytes = equality.to_bytes(read.admitted()).unwrap();
    let identities = ReadIdentityRows::read(&identity_bytes, read.admitted(), &mut joins).unwrap();
    let equality = ReadEqualityRows::read(&equality_bytes, read.admitted()).unwrap();
    let bare = BarePackage::new(read.admitted())
        .with_canonical_bytes(read.canonical_bytes())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut joins,
        )
        .unwrap();
    let input =
        PackageModelInput::of_source_objects(&bare, &packages, ModelNormalizationLimits::default())
            .unwrap();
    // Source identity rows rebuild types, not populations. This genuine
    // admitted runtime can encode a native declaration reference; it has
    // no observation granting restoration of an object.
    let admitted_provisions = DocumentProvision::new();
    let admitted = ModelSystem::new(request(
        input.input(),
        &packages,
        &admitted_provisions,
        Vec::new(),
        Vec::new(),
    ))
    .unwrap();
    let admitted_catalog =
        ReferenceCatalog::from_bare_model(&bare, admitted.reference_model(), &mut joins).unwrap();
    let admitted_owner = admitted
        .reference_normalized_models()
        .iter()
        .find(|owner| owner.view().model_selection().identity == source.model_selection.identity)
        .unwrap();
    let declaration = admitted_catalog
        .declarations()
        .iter()
        .find(|declaration| declaration.key() == &derived)
        .unwrap();
    assert!(std::ptr::eq(
        declaration.normalization_owner().unwrap(),
        admitted_owner
    ));
    let original = admitted_owner
        .exact_declaration_rows()
        .iter()
        .find(|row| row.original_identity.as_ref() == derived.node)
        .unwrap();
    assert!(std::ptr::eq(declaration.node(), &original.structural_node));
    assert_eq!(admitted.object_reference(&derived, "c").unwrap(), native);
    let admitted_codec = ReferenceCodec::new(&admitted_catalog, &admitted).unwrap();
    assert_eq!(
        admitted_codec
            .encode_reference(&native, &mut budget, &cancel, 64)
            .unwrap(),
        wire
    );
    assert!(matches!(
        admitted_codec.restore_reference(&wire, &mut budget, &cancel, 64),
        Err(ReferenceCodecError::Refused {
            reason: ReferenceFailure::MissingObservation,
            ..
        })
    ));
    let mut denied = fsl_package::NativeJoinBudget::new(10_000_000, 0);
    assert!(matches!(
        ReferenceCatalog::from_bare_model(&bare, admitted.reference_model(), &mut denied),
        Err(ReferenceCatalogError::Projection(error))
            if error.code == filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedStorage
    ));
    let limit = owner.view().effective_limits().work_units;
    let remaining = limit - owner.consumed(NormalizationLimitKind::WorkUnits);
    owner
        .charge_reference_work(NormalizationChargePoint::ReferenceCatalog, remaining)
        .unwrap();
    assert!(matches!(
        ReferenceCatalog::from_checked_model(checked, system.reference_model(), &mut joins),
        Err(ReferenceCatalogError::Normalization(_))
    ));
    assert_eq!(
        owner.consumed(NormalizationLimitKind::WorkUnits),
        limit,
        "denial never resets or replaces the original meter"
    );
}

/// Every reference form a direct call restores against a complete
/// population: a held object and a well-formed identity the population
/// does not hold both restore, so the call's own admission refuses the
/// latter as `DanglingReference { position }` in declared parameter order;
/// a malformed identity is refused by the reader as an invalid runtime
/// input naming the identity member.
#[trace("FR-100-AC-17")]
#[trace("FR-940-AC-62")]
#[trace("FSpec-FR-181-AC-21")]
#[test]
fn call_restoration_leaves_membership_to_call_admission() {
    use fsl_foundation::diagnostic::Code;
    use serde_json::json;

    let node = json!({
        "package": crate::reference_codec::reference_fixture::PACKAGE_IDENTITY,
        "path": ["model", "object_type", "ix://example/config-version/ConfigVersion"],
        "ordinal": 0,
    });
    let wire = |identity: &str| {
        json!({"type": "reference", "universe": node,
            "object_type": {"owner_effective_type": null, "original": {
                "package": crate::reference_codec::reference_fixture::PACKAGE_IDENTITY,
                "node": "ix://example/config-version/ConfigVersion"}},
            "identity": identity})
    };
    with_carrier_codec(|codec| {
        let cancel = Cancel::new();
        for (form, identity, expected) in [
            ("present", "63617272696572", Ok("carrier")),
            ("well-formed absent", "67686f7374", Ok("ghost")),
            (
                "malformed",
                "zz",
                Err((Code::InvalidRuntimeInput, "invalid-value")),
            ),
        ] {
            let mut budget = Budget::new(16_000_000, 16_000_000);
            let restored = codec.restore_reference(&wire(identity), &mut budget, &cancel, 64);
            match (restored, expected) {
                (Ok(reference), Ok(object)) => {
                    assert_eq!(reference.object().as_str(), object, "{form}");
                }
                (Err(error), Err((code, cause))) => {
                    assert_eq!(
                        crate::reference_codec::refusal::reference_error_code(&error),
                        code,
                        "{form}"
                    );
                    assert_eq!(
                        crate::reference_codec::refusal::reference_error_cause(&error),
                        Some(cause),
                        "{form}"
                    );
                    assert_eq!(
                        crate::reference_codec::refusal::reference_error_pointer(&error),
                        "/identity",
                        "{form}"
                    );
                }
                (actual, _) => panic!("{form}: unexpected restoration {actual:?}"),
            }
        }
    });
}
