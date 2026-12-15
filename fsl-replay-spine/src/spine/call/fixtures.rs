// SPDX-License-Identifier: AGPL-3.0-or-later
use fsl_replay_spine::spine::{DependencyInput, SpineLimits};
use fsl_foundation::SourceIdentity;
use filament_exact::{Cancel, Integer, Value};

pub(crate) fn source() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "spine-run-fixture")
}

/// One unit of the `fixture` package under this module's source identity.
pub(crate) fn fixture_unit<'a>(path: &'a str, bytes: &'a str) -> fsl_replay_spine::spine::compile::CompileUnit<'a> {
    fsl_replay_spine::spine::compile::CompileUnit {
        source: source(),
        package_name: "fixture".to_owned(),
        path,
        bytes: bytes.as_bytes(),
    }
}

pub(crate) struct LookupDriverFixture {
    pub(crate) source: String,
    pub(crate) packages: fsl_semantics::model::intake::ModelPackageInput,
    /// The model document `packages` was read from.
    pub(crate) _document: Vec<u8>,
}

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
    let packages = fsl_model_intake::package_input([bytes.as_slice()]).unwrap();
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
        admit_binding, AdmissionMeter, AdmissionOutcome, PopulationAdmissionLimits,
        PopulationDocument, PopulationMember,
    };

    let cancel = Cancel::new();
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
        &cancel,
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
    )
    .expect("the lookup driver object closure admits");
    let population_id = binding.population_id();
    let objects = fsl_semantics::model::object_environment::ObjectEnvironment::new(world)
        .with_population(binding)
        .expect("the lookup driver population binds");
    (objects, population_id, present, absent)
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
        _document: bytes,
    }
}
