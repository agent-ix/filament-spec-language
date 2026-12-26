// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_exact::{Cancel, Integer, StorageBudget, StorageClass, Value};
use fsl_foundation::SourceIdentity;
use fsl_replay_spine::spine::{DependencyInput, SpineLimits};

pub(crate) fn source() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "spine-run-fixture")
}

/// One unit of the `fixture` package under this module's source identity.
pub(crate) fn fixture_unit<'a>(
    path: &'a str,
    bytes: &'a str,
) -> fsl_replay_spine::spine::compile::CompileUnit<'a> {
    fsl_replay_spine::spine::compile::CompileUnit {
        source: source(),
        package_name: "fixture".to_owned(),
        path,
        bytes: bytes.as_bytes(),
    }
}

include!("fixture_input.rs");

pub(crate) fn lookup_driver_fixture(functions: &str) -> LookupDriverFixture {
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
    let bounds = fsl_replay_spine::route::test_bounds();
    let storage = StorageBudget::new(StorageClass::Builder, 1_000_000);
    let packages = fsl_model_intake::package_input([bytes.as_slice()], &bounds, &storage).unwrap();
    LookupDriverFixture {
        source,
        packages,
        _document: bytes,
    }
}

pub(crate) fn lookup_driver_context(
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
        admit_binding_bounded, BoundedAdmissionOutcome, PopulationAdmissionLimits,
        PopulationDocument, PopulationMember,
    };

    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::test_bounds();
    let storage = StorageBudget::new(StorageClass::Builder, 1_000_000);
    let source_identity = source();
    let parsed = fsl_replay_spine::spine::parse(
        &fsl_replay_spine::spine::ParseRequest {
            source: &source_identity,
            path: "tc-792-lookup.native",
            bytes: fixture.source.as_bytes(),
        },
        SpineLimits::default().source,
        &cancel,
    )
    .expect("the lookup driver source parses")
    .into_value();
    let models = fsl_replay_spine::spine::select(
        &parsed,
        &fixture.packages,
        SpineLimits::default().model,
        &bounds,
        &storage,
    )
    .expect("the lookup driver model selects")
    .into_value();
    let checked = fsl_replay_spine::spine::check::<fsl_package::UseEmissionBudget>(
        &parsed,
        fsl_replay_spine::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &bounds,
            &storage,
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
    let BoundedAdmissionOutcome::Admitted(binding) = admit_binding_bounded(
        view,
        &document,
        &population_key,
        GeneralizationClosure::Closed,
        Some(1),
        &PopulationAdmissionLimits::UNLIMITED,
        &bounds,
        &storage,
    )
    .expect("the fixture population admission stays within bounds") else {
        panic!("the lookup driver population admits");
    };
    let universe = view
        .object_universe_of(&type_key)
        .expect("Gadget has a universe")
        .identity(&bounds, &storage)
        .expect("a universe identity");
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let reference = |object: &str| {
        let object = filament_exact::ObjectId::construct(
            object.to_owned(),
            exec.bounds(),
            exec.storage().budget(),
        )
        .expect("a fixture object identity is nonempty");
        filament_exact::ObjectReference::construct(
            universe.clone(),
            type_identity.clone(),
            object,
            exec.bounds(),
            exec.storage().budget(),
        )
        .expect("a fixture object reference is well formed")
    };
    let present = reference("g1");
    let absent = reference("missing");
    let world = ObjectClosure::new(
        checked.package().checked().scope().types(),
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
        &bounds,
        &storage,
    )
    .expect("the lookup driver object closure admits");
    let population_id = binding.population_id();
    let objects = fsl_semantics::model::object_environment::ObjectEnvironment::new(world)
        .with_population(binding)
        .expect("the lookup driver population binds");
    (objects, population_id, present, absent)
}
