// SPDX-License-Identifier: AGPL-3.0-or-later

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
    let bounds = fsl_replay_spine::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
    );
    let packages = fsl_model_intake::package_input([bytes.as_slice()], &bounds, &storage).unwrap();
    LookupDriverFixture {
        source,
        packages,
        _document: bytes,
    }
}
